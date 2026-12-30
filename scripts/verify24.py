"""Rebuild n=24 in a separate directory with Lean 4.36 and the Python standard library."""
import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import replay24 as replay

root=Path(__file__).resolve().parents[1]
start=time.monotonic()
parser=argparse.ArgumentParser()
parser.add_argument('--restore',action='store_true',help='Expand Lean certificates and check source digests only')
parser.add_argument('--jobs',type=int,default=int(os.getenv('JOBS',2)))
parser.add_argument('--work',type=Path,default=root/'.lake/n24')
args=parser.parse_args()
if args.jobs<1:parser.error('jobs must be positive')
work=args.work.resolve()
work.mkdir(parents=True,exist_ok=True)
src=work/'src'
out=work/'build'
gen=work/'decoder'
for d in [src,out,gen]:d.mkdir(exist_ok=True)
env=dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0')
env.pop('LEAN_PATH',None)
def invoke(*cmd,cwd=work,env=env):
    subprocess.run(cmd,cwd=cwd,env=env,check=True)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

for line in (root/'N24/SHA256SUMS').read_text().splitlines():
    expected,rel=line.split('  ',1)
    if sha(root/rel)!=expected:raise ValueError(rel)
invoke('lean','--version')
spec='DiskCovering.Spec'
files={p.stem:p for p in (root/'N24').glob('*.lean')}
for f in files.values():shutil.copyfile(f,src/f.name)
(src/'DiskCovering').mkdir(exist_ok=True)
shutil.copyfile(root/'DiskCovering/Spec.lean',src/'DiskCovering/Spec.lean')
def source(k):return src/(k.replace('.','/')+'.lean')
expected=(root/'N24/proof.sha256').read_text().strip()
def digest():
    h=hashlib.sha256()
    for f in sorted(src.glob('*.lean'),key=lambda p:p.stem):
        h.update(f.stem.encode()+b'\0'+hashlib.sha256(f.read_bytes()).digest())
    return h.hexdigest()
def restore():
    replay.zones(root,src)
    for f in (root/'N24/Decoder').glob('*.lean'):shutil.copyfile(f,gen/f.name)
    genenv=dict(env,LEAN_PATH=str(gen))
    def compile_lean(name):
        invoke('lean','-j2','-o',name+'.olean','-c',name+'.c',name+'.lean',cwd=gen,env=genenv)
        invoke('leanc','-O3','-ffp-contract=off','-c',name+'.c','-o',name+'.o',cwd=gen,env=genenv)
    for k in ['Walk','Column','Projection']:compile_lean(k)
    for b in (14,15,16):
        for kind in ['Projection','Tree']:
            if kind=='Tree':replay.tree(src,gen,b)
            name=f'{kind}Input{b}'
            compile_lean(name)
            invoke('leanc','-o',name,name+'.o','Walk.o','Column.o','Projection.o',cwd=gen,env=genenv)
            invoke(gen/name)
if digest()!=expected:restore()
if digest()!=expected:raise ValueError('Recovered source digest mismatch')
print('Proof source digest OK',expected,flush=True)
files={f.stem:f for f in src.glob('*.lean')}
files[spec]=source(spec)
deps={}
for k,f in files.items():
    text=f.read_text()
    if re.search(r'\b(native_decide|sorry|admit)\b|^axiom ',text,re.M):raise ValueError(f)
    imports=[m for line in text.splitlines() if line.startswith(('import ','public import '))
             for m in line.split('import ')[1].split('--')[0].split()]
    deps[k]={m for m in imports if m.split('.')[0] not in {'Mathlib','Lean','Std','Init'}}
required=set()
queue=['Statement']
while queue:
    k=queue.pop()
    if k in required:continue
    required.add(k)
    queue.extend(deps[k])
if required!=files.keys():raise ValueError('unreachable modules')
ts=graphlib.TopologicalSorter(deps)
ts.prepare()
print('Closed dependency graph',len(files),'modules',sum(p.stat().st_size for p in files.values()),'bytes',flush=True)
if args.restore:raise SystemExit(0)

math=Path(os.getenv('MATHLIB',root/'.lake/packages/mathlib')).resolve()
lib=math/'.lake/build/lib/lean'
if not (lib/'Mathlib').is_dir():raise RuntimeError('Set MATHLIB to a built mathlib 4.36.0 checkout.')
paths=[out,lib,*sorted(math.glob('.lake/packages/*/.lake/build/lib/lean'))]
if math==(root/'.lake/packages/mathlib').resolve():paths+=sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))
env['LEAN_PATH']=os.pathsep.join(map(str,paths))
(out/'DiskCovering').mkdir(exist_ok=True)
def obj(k):return out/(k.replace('.','/')+'.olean')
tags={}
def build(k):
    tag=hashlib.sha256((sha(files[k])+''.join(tags[r] for r in sorted(deps[k]))).encode()).hexdigest()
    key=out/(k+'.key')
    if k not in ('Statement','Micro24') and obj(k).is_file() and key.exists() and key.read_text()==tag:
        return k,tag
    log=out/(k+'.log')
    tmp=obj(k).with_suffix('.tmp.olean')
    with log.open('w') as fp:
        r=subprocess.run(['lean','-j2','-R',src,'-o',tmp,files[k]],cwd=src,env=env,stdout=fp,stderr=subprocess.STDOUT)
    if r.returncode or re.search(r'sorryAx|declaration uses|error:',log.read_text()):
        raise RuntimeError(f'Error in {k}, see {log}')
    tmp.replace(obj(k))
    key.write_text(tag)
    return k,tag
ready=[]
active=set()
with futures.ThreadPoolExecutor(args.jobs) as pool:
    while ts.is_active():
        ready.extend(ts.get_ready())
        while ready and len(active)<args.jobs:
            active.add(pool.submit(build,ready.pop()))
        finished,active=futures.wait(active,return_when=futures.FIRST_COMPLETED)
        for f in finished:
            k,tag=f.result()
            tags[k]=tag
            ts.done(k)
            print(len(tags),k,flush=True)
prefix=subprocess.check_output(['lean','--print-prefix'],env=env,cwd=out,text=True).strip()
for k in ('Micro24','Statement'):invoke(Path(prefix)/'bin/leanchecker','-v',k,cwd=out)
audit=root/'audits/N24.lean'
reports=subprocess.check_output(['lean',audit],cwd=out,env=env,text=True)
print(reports,flush=True)
names=re.findall(r'^#print axioms (\S+)',audit.read_text(),re.M)
if len(set(names))!=14 or sorted(reports.splitlines())!=sorted(
    f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names):
    raise ValueError('Unexpected axiom reports')
summary=subprocess.check_output(['lean',root/'audits/KernelAudit24.lean'],cwd=out,env=env,text=True)
print(summary,flush=True)
if 'Kernel DAG audit passed' not in summary:raise ValueError('DAG audit missing')
print('OK',sum(obj(k).stat().st_size for k in files),'olean bytes',round(time.monotonic()-start,2),'s')
