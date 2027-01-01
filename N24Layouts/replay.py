"""Usage from the repository root: python3 -B N24Layouts/replay.py . --jobs 4. N24 stays unchanged."""
import os, sys, re, subprocess, hashlib, argparse
from pathlib import Path
here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument("repo", type=Path)
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--partial",action="store_true",help="Only build extensions with available original dependencies")
args=ap.parse_args()
repo=args.repo.resolve()
work=repo/".lake/n24"
src=work/"src"
build=work/"build"
ext=here/"build"
ext.mkdir(exist_ok=True)
env=dict(os.environ,PYTHONUTF8="1",ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
def original(*flags):
    return subprocess.run([sys.executable,"-B","scripts/verify24.py",*flags],cwd=repo,env=env)
if not args.partial:
    if original("--restore").returncode:
        if os.name!="nt": raise SystemExit("restore failed")
        # Only normalize generated files, then demand the original aggregate hash.
        h=hashlib.sha256()
        for f in sorted(src.glob("*.lean"),key=lambda p:p.stem):
            data=f.read_bytes()
            if not (repo/"N24"/f.name).exists() and b"\r\n" in data:
                data=data.replace(b"\r\n",b"\n")
                f.write_bytes(data)
            h.update(f.stem.encode()+b"\0"+hashlib.sha256(data).digest())
        if h.hexdigest()!=(repo/"N24/proof.sha256").read_text().strip(): raise SystemExit("restore failed")
        original("--restore").check_returncode()
    original("--jobs",str(args.jobs)).check_returncode()
math=Path(env.get("MATHLIB",repo/".lake/packages/mathlib")).resolve()
paths=[ext,build,math/".lake/build/lib/lean",*math.glob(".lake/packages/*/.lake/build/lib/lean"),*(repo/".lake/packages").glob("*/.lake/build/lib/lean")]
env["LEAN_PATH"]=os.pathsep.join(map(str,paths))
order="Equality Frame Gap Pentagon Boxes Numeric Core Reference Replacement FixedStart Weak Endpoint End14 End15 End16 GlobalFrame Global24".split()
done=set()
for k in order:
    f=here/(k+".lean")
    txt=f.read_text(encoding="utf8")
    if re.search(r"\b(native_decide|sorry|admit|sorryAx)\b|^axiom ",txt,re.M):raise SystemExit(str(f))
    need=re.findall(r"^import (\S+)",txt,re.M)
    missing=[m for m in need if not m.startswith("Mathlib.") and (m not in done if m in order else not (build/(m+".olean")).is_file())]
    if missing and args.partial:
        print("SKIP",k,missing,flush=True)
        continue
    print("BUILD",k,flush=True)
    subprocess.run(["lean","-j2","-o",ext/(k+".olean"),f.name],cwd=here,env=env,check=True)
    done.add(k)
if "Global24" not in done:
    raise SystemExit("Partial run only")
check=ext/"Axioms.lean"
check.write_text("import Global24\n#print axioms Cover24.optimalLayouts24\n",encoding="utf8")
r=subprocess.check_output(["lean",check.name],env=env,cwd=ext,text=True,encoding="utf8")
print(r)
if r.strip()!="'Cover24.optimalLayouts24' depends on axioms: [propext, Classical.choice, Quot.sound]":
    raise SystemExit("Unexpected axiom report")

