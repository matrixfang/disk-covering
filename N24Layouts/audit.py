from pathlib import Path
import ast,hashlib,itertools,re,sys
N=Path(sys.argv[1])/'N24'
if not __debug__: raise RuntimeError("Enable assertions")
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for row in (N/'SHA256SUMS').read_text().splitlines():
    d,p=row.split('  ',1)
    assert sha(N.parent/p)==d
print("N24 manifest OK")
read=lambda n:(N/(n+'.lean')).read_text(encoding="utf8")
F=ast.literal_eval(read("ZoneBase").split("Pattern := ")[1].splitlines()[0])
f=lambda i:14-i if i<15 else i if i in (15,23) else 38-i
assert sorted(sorted(map(f,t)) for t in F)==sorted(sorted(t) for t in F)
print("Reversal",len(F),"faces")
a=[int(re.search(fr'theorem bound{i} .*? - \((-?\d+)\)/',read("Coords24"))[1]) for i in range(46)]
xy=list(zip(a[::2],a[1::2]))
C=xy[8:15]+xy[:8]+xy[15:19]+[(4474914,0)]+xy[19:]
d=lambda i,j:sum((x-y)**2 for x,y in zip(C[i],C[j]))
assert min(d(i,j) for i,j in itertools.combinations(range(24),2))>10**12
lim=24100000000000
close=[i for i in range(24) if i!=19 and d(i,19)<=lim]
pairs=[(i,j) for i,j in itertools.combinations(range(24),2) if 19 not in (i,j)]
good=[(i,j) for i,j in pairs if i in close and j in close and d(i,j)<=lim]
print(len(pairs),"pairs",close,good)
cyc=[23,18,14,0,20]
assert sorted(cyc)==close and sorted(tuple(sorted(t)) for t in zip(cyc,cyc[1:]+cyc[:1]))==good
assert 122651*1000000==245302*500000
assert 60173*1000000 < 245302**2
print("cutoff OK")

