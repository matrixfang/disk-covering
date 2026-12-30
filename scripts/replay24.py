"""Lossless source expansion. All resulting memberships and case splits are checked by Lean."""
import json
import math
import re
import struct

def zones(root,src):
    def rod(m):
        i,j,x,y=map(int,m.groups())
        c=math.isqrt(122651**2*(x*x+y*y))+1
        return f'.rod {i} {j} ({500000*x}) ({500000*y}) {c}'
    for f in (root/'N24/Decoder').glob('ZoneBatch*.lean'):
        body=json.loads(f.read_text().split(':= ',1)[1])
        text=re.sub(r'zone24% (\d+) (\d+) (-?\d+) (-?\d+)',rod,body)
        (src/f.name).write_text(text)

def table(src,b):
    def load(name,pattern):
        return json.loads(re.search(pattern,(src/(name+'.lean')).read_text())[1])
    def write(name,text):
        (src/(name+'.lean')).write_text(text)
    names=[]
    for prefix in [f'Core{b}Part',f'Cut24B{b}_']:
        names+=sorted((p.stem for p in src.glob(prefix+'*.lean')),key=lambda s:int(s[len(prefix):]))
    groups=[load(name,r'def patterns : List Pattern := (.*)') for name in names]
    head=f"""namespace DiskCover.TwentyFour.Tree{b}
open Project24B{b} Plantri
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
"""
    end=f'end DiskCover.TwentyFour.Tree{b}\n'
    blocks=list(range(0,len(groups),16))
    for k in blocks:
        data=f'import Project24B{b}\n'+head
        ns=range(k,min(k+16,len(groups)))
        proof=f'import Data{b}At{k}\n'+''.join(f'import {names[g]}\n' for g in ns)+head
        proof+=f'theorem valid{k} : ∀ G ∈ batch{k}, ∀ F ∈ G, Excluded F := by\n  unfold batch{k}\n'
        for g in ns:
            data+=f'noncomputable def pack{g} : List Pattern := '+json.dumps(groups[g],separators=(',',':'))+'\n'
            name=names[g]
            check=f'excludeAll {name}.verified' if name.startswith('Core') else name+'.checked'
            proof+='  rw [List.forall_mem_cons]\n  refine ⟨'+check+',?_⟩\n'
        data+=f'noncomputable def batch{k} : List (List Pattern) := ['+','.join(f'pack{g}' for g in ns)+']\n'
        write(f'Data{b}At{k}',data+end)
        write(f'Proof{b}At{k}',proof+'  simp\n'+end)
    tab=''.join(f'import Data{b}At{k}\n' for k in blocks)+('import ZoneBase\n' if b==15 else '')+head
    tab+='noncomputable def terminal : Option (List (Face 24)) := none\n'
    tab+='noncomputable def ordinary : List (List Pattern) := '+' ++ '.join(f'batch{k}' for k in blocks)+'\n'
    tab+='noncomputable def groups : List (List Pattern) := '+('[Tight24.faces] :: ' if b==15 else '')+'ordinary\n'
    write(f'N24Table{b}',tab+end)
    book=f'import N24Table{b}\n'+''.join(f'import Proof{b}At{k}\n' for k in blocks)+head
    book+='theorem book : ∀ G ∈ ordinary, ∀ F ∈ G, Excluded F := by\n  intro G m\n  simp only [ordinary,List.mem_append] at m\n'
    book+='  rcases m with '+'('*(len(blocks)-1)+'m'+'|m)'*(len(blocks)-1)+'\n'
    book+=''.join(f'  · exact valid{k} G m\n' for k in blocks)
    write(f'N24Book{b}',book+'#print axioms book\n'+end)
    if b==15: groups.insert(0,[load('ZoneBase',r'def faces : Pattern := (.*)')])
    return groups

def witness(b,faces,pattern,rotation):
    # A label belongs to every face indicated by its row mask. No injectivity required.
    masks=[0]*24
    for r,(a,c,d) in enumerate(faces):
        masks[a]|=1<<r
        masks[c]|=1<<r
        masks[d]|=1<<r
    full=(1<<len(faces))-1
    direction=1-2*(rotation%2)
    image=[(rotation//2+direction*x)%b for x in range(b)]+[-1]*(24-b)
    def solve():
        choices={}
        indices=[]
        for triple in pattern:
            rows=full
            for x in triple:
                if image[x]>=0:rows&=masks[image[x]]
            if not rows:return
            indices.append((rows&-rows).bit_length()-1)
            for x in triple:
                if image[x]<0:
                    if x not in choices:choices[x]=(1<<24)-1
                    choices[x]&=sum(1<<v for v,m in enumerate(masks) if m&rows)
        if not choices:
            return bytes([max(x,0) for x in image[b:]]+indices)
        x=min(choices,key=lambda k:bin(choices[k]).count("1"))
        m=choices[x]
        while m:
            image[x]=(m&-m).bit_length()-1
            found=solve()
            if found:return found
            m&=m-1
        image[x]=-1
    result=solve()
    if not result:raise ValueError('No witness for a pattern hit')
    return result

def tree(src,gen,b):
    groups=table(src,b)
    patterns=[p for group in groups for p in group]
    lookup=b''.join(struct.pack('<HBB',g,i,len(p)) for g,group in enumerate(groups) for i,p in enumerate(group))
    file=gen/f'TreeInput{b}.lean'
    short,records=[bytes.fromhex(x) for x in re.findall(r':= "([0-9a-f]+)"',file.read_text())]
    shape=bytearray()
    hits=bytearray()
    out=[0]*24
    incoming=[0]*24
    legal=[(1<<24)-1]*24
    for x in range(b):
        y=(x+1)%b
        out[y]=1<<x
        incoming[x]=1<<y
        for k in range(b):
            if min((k-x)%b,(x-k)%b)>b-12:
                legal[x]&=~(1<<k)
    def visit(fs,m):
        pos=len(shape)//12*8
        i,j=short[pos:pos+2]
        sub=int.from_bytes(short[pos+2:pos+5],'little')
        pat=int.from_bytes(short[pos+5:pos+8],'little')
        mask=((1<<min(24,m+1))-1)&legal[i]&legal[j]&~((1<<i)|(1<<j)|out[j]|incoming[i])
        if (sub|pat)&~mask or sub&pat:raise ValueError('inconsistent children')
        shape.extend(bytes((i,j,m))+mask.to_bytes(3,'little')+short[pos+2:pos+8])
        nonlocal offset
        children=sub|pat
        while children:
            k=(children&-children).bit_length()-1
            children&=children-1
            child=[(i,j,k)]+fs
            if (pat>>k)&1:
                ix,jj=struct.unpack_from('<HB',records,offset)
                hits.extend(records[offset:offset+3])
                hits.extend(witness(b,child,patterns[ix],jj))
                offset+=3
            else:
                for x,y in [(i,j),(j,k),(k,i)]:
                    out[x]|=1<<y
                    incoming[y]|=1<<x
                visit(child,max(m,k+1))
                for x,y in [(i,j),(j,k),(k,i)]:
                    out[x]&=~(1<<y)
                    incoming[y]&=~(1<<x)
    offset=0
    visit([],b)
    if len(shape)*2!=len(short)*3 or offset!=len(records):raise ValueError('unused input')
    file.write_text('import Walk\n'+''.join(f'def {k} : String := "{a.hex()}"\n' for k,a in
                    [('shape',shape),('hits',hits),('lookup',lookup)])+
                    f'def main : IO Unit := Decode24.run {b} shape hits lookup "src"\n')
    print('Reconstructed',b,len(patterns),'patterns',offset//3,'hits',flush=True)
