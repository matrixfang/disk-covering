/- Numerical predictions are expanded into ordinary rows. All projection checks
   run in the kernel on integer data. No decoder module is imported by a theorem. -/
import Column
import Walk
namespace Project24
open Decode24 (Face list get2 get3 fromHex)

abbrev Faces := Array Face
abbrev Mat := Array Int
structure Graph where
  b : Nat
  n : Nat
  v : Nat
  l : Array Nat
  r : Array Nat
  todo : Array Nat
  parent : Array Nat
  adj : Array (Array (Nat × Int))
  factor : Encode24.Factor

def graph (b : Nat) (fs : Faces) : Graph := Id.run do
  let v := b+24+fs.size
  let mut l := #[]
  let mut r := #[]
  for i in [:b] do
    l := (l.push i).push i
    r := (r.push (b+i)).push (b+(i+b-1)%b)
  for face in fs, i in [:fs.size] do
    for j in face do
      l := l.push (b+24+i)
      r := r.push (b+j)
  let n := l.size
  let mut adj : Array (Array (Nat × Int)) := Array.replicate v #[]
  for x in l, y in r, i in [:n] do
    adj := adj.set! x (adj[x]!.push (i,1))
    adj := adj.set! y (adj[y]!.push (i,-1))
  let mut parent := Array.replicate v n
  let mut todo := Array.range b
  for i in [:v] do
    if i >= todo.size then break
    for (k,_) in adj[todo[i]!]! do
      let j := l[k]!+r[k]!-todo[i]!
      if j >= b && parent[j]! == n then
        parent := parent.set! j k
        todo := todo.push j
  let factor := Encode24.factor v (l ++ Array.range b) (r ++ Array.replicate b v)
  return ⟨b,n,v,l,r,todo,parent,adj,factor⟩

structure Domain where
  b : Nat
  m : Mat
  arcs : Mat

def step (b : Nat) (m : Mat) (x y : Nat) (w : Int) : Mat := Id.run do
  let mut a := m
  for i in [:b] do
    let p := m[i*b+x]!+w
    for j in [:b] do
      let t := p + m[y*b+j]!
      if t < m[i*b+j]! then a := a.set! (i*b+j) t
  return a

def Domain.tighten (d : Domain) (x y : Nat) (w : Int) : Domain :=
  if w < d.m[x*d.b+y]! then
    ⟨d.b,step d.b d.m x y w,d.arcs.set! (x*d.b+y) w⟩
  else d

def domain (b : Nat) (fs : Faces) : Domain := Id.run do
  let mut a := Array.replicate 24 0
  for f in fs do
    let mask := Decode24.bit f[0]! ||| Decode24.bit f[1]! ||| Decode24.bit f[2]!
    for i in f do a := a.set! i (a[i]! ||| mask)
  let mut arcs : Mat := Array.replicate (b*b) 100000000
  let mut m := arcs
  for i in [:b] do
    let prev := ((i+1)%b)*b+i
    let w : Int := if i+1 == b then 10000000 else 0
    m := (m.set! (i*b+i) 0).set! prev w
    arcs := ((arcs.set! (i*b+i) 0).set! prev w).set! (i*b+(i+1)%b) (790000-w)
    for k in [1:7] do
      let j := (i+k-1)%b
      let idx := i*b+(i+k)%b
      let wrap : Int := if i+k >= b then 10000000 else 0
      let cost : Int := if k <= 4 && a[i]!.testBit j then 1635000 else 2635000
      let common := (a[i]! &&& a[j]!) != 0
      if k > 1 && common then arcs := arcs.set! idx (cost-wrap)
      let base : Int := k*790000
      m := m.set! idx ((if common then min base cost else base)-wrap)
  for i in [:b] do m := step b m i i 0
  return ⟨b,m,arcs⟩

def D : Int := 10^29

def cosine (n : Int) (half : Bool := false) : Int := Id.run do
  let z := n*314159265358979323846
  let h : Int := if half then 67108864 else 33554432
  let mut c := D-D*z*z/(2*(h*10^27)^2)
  for _ in [:26] do c := 2*c*c/D-D
  return c

def endpoint (n x y : Int) :=
  (x*cosine n+y*cosine (2500000-n)-(x.natAbs+y.natAbs : Int)*(5*10^17))/D

-- Round c / 10^29 to binary64 using integer arithmetic.
def trig (n : Int) : Float := Id.run do
  let c := cosine n true
  let a := c.natAbs
  if a == 0 then return 0
  let d := D.natAbs
  let mut k := d.log2-a.log2
  if a <<< k < d then k := k+1
  let t := a <<< (k+52)
  let q := t/d
  let r := t%d
  let v := if 2*r > d || (2*r == d && q%2 == 1) then q+1 else q
  let sign := if c < 0 then 1 <<< 63 else 0
  return Float.ofBits (sign + ((1022-k) <<< 52) + v : Nat).toUInt64

def rounded (x : Float) : Int :=
  let y := x.abs
  let u := y.toUInt64
  let rem := y-u.toFloat
  let v : Int := if rem > 0.5 || (rem == 0.5 && u%2 == 1) then u.toNat+1 else u.toNat
  if x < 0 then -v else v

def predict (g : Graph) (d : Domain) (j code : Nat) : Array Int := Id.run do
  let b := g.b
  let mut angles := FloatArray.empty
  for i in [:b] do
    let a := d.m[j*b+i]!
    let h := d.m[i*b+j]!
    for t in [a-h,5000000-(a-h),a+h,5000000-(a+h)] do
      angles := angles.push (trig t)
  let w := Encode24.decode g.factor angles g.n g.b (code/64*40)
  let scale := (#[100,1000,10000,1000000] : Array Float)[code%4]!
  let mut norm := 0.0
  for i in [:g.n] do
    let x := w[2*i]!
    let y := w[2*i+1]!
    norm := max norm (x*x+y*y)
  let root := norm.sqrt
  let mut q := #[]
  for x in w do q := q.push (rounded (x*scale/root))
  for k in [:g.todo.size-b] do
    let i := g.todo[g.todo.size-1-k]!
    let y := g.parent[i]!
    for a in [:2] do
      let mut z := 0
      for (e,s) in g.adj[i]! do z := z + s*q[2*e+a]!
      let t := if g.l[y]! == i then z else -z
      q := q.set! (2*y+a) (q[2*y+a]!-t)
  return q

def edge (i j : Nat) (w : Int) := s!"⟨{i},{j},{w}⟩"

-- Find the shortest decomposition into tight elementary inequalities.
def pivot (d : Domain) (x y anchor : Nat) : Nat := Id.run do
  let b := d.b
  let mut prev := (Array.replicate b b).set! x x
  let mut todo := #[x]
  for t in [:b] do
    let u := todo[t]!
    for v in [:b] do
      if prev[v]! == b && d.arcs[u*b+v]!+d.m[v*b+y]! == d.m[u*b+y]! then
        prev := prev.set! v u
        todo := todo.push v
    if prev[y]! != b then break
  let mut z := prev[y]!
  if y == anchor then
    for _ in [:b] do
      if prev[z]! == x then break
      z := prev[z]!
  return z

structure Dag where
  roots : Array String := #[]
  nodes : Array String := #[]
  index : Array Nat
  deriving Inhabited

partial def proveEdge (d : Domain) (anchor x y : Nat) : StateM Dag Nat := do
  let ix := x*d.b+y
  let z := (← get).index[ix]!
  if z != 0 then return z-1
  let e := edge x y d.m[ix]!
  let mut cert := 0
  let mut refs := "[]"
  if d.m[ix]! == d.arcs[ix]! then
    cert := (← get).roots.size
    modify fun s => {s with roots := s.roots.push e}
  else
    let p := pivot d x y anchor
    let l ← proveEdge d anchor x p
    let r ← proveEdge d anchor p y
    let t := (← get).nodes.size-1
    refs := s!"[{t-l}, {t-r}]"
  let n := (← get).nodes.size
  modify fun s => {s with index := s.index.set! ix (n+1),
                           nodes := s.nodes.push s!"⟨{e},{cert},{refs}⟩"}
  return n

structure RowSet where
  trace : String
  rows : String
  deriving Inhabited

def rows (g : Graph) (d : Domain) (anchor : Nat) (q : Array Int) : RowSet := Id.run do
  let b := g.b
  let mut dag : Dag := {index := Array.replicate (b*b) 0}
  let mut r := #[]
  for k in [:g.n] do
    let x := q[2*k]!
    let y := q[2*k+1]!
    if x == 0 && y == 0 then continue
    let cost := Nat.sqrt (122651^2*(x*x+y*y).natAbs)+1
    r := r.push s!".rod {g.l[k]!} {g.r[k]!} ({500000*x}) ({500000*y}) {cost}"
  for i in [:b] do
    let x := (q[4*i]!+q[4*i+2]!)*500000
    let y := (q[4*i+1]!+q[4*i+3]!)*500000
    if x == 0 && y == 0 then continue
    let u := d.m[i*b+anchor]!
    let v := d.m[anchor*b+i]!
    let k := min (endpoint (-u) x y) (endpoint v x y)
    let w := if k < 0 || u+v >= 5000000 then -(Nat.sqrt (x*x+y*y).natAbs : Int)-1 else k
    r := r.push s!".arc {i} ({u}) ({v}) ({x}) ({y}) ({w})"
    dag := ((proveEdge d anchor i anchor).run dag).2
    dag := ((proveEdge d anchor anchor i).run dag).2
  let nodes := String.intercalate ",\n" dag.nodes.toList
  let text := String.intercalate ",\n" r.toList
  return ⟨s!"({list dag.roots.toList},[{nodes}],{anchor})",s!"[{text}]"⟩

inductive Tree where
  | leaf (r : RowSet)
  | fork (i j : Nat) (w : Int) (l r : Tree)
  deriving Inhabited

def Tree.cost : Tree → Nat
  | .leaf _ => 1
  | .fork _ _ _ l r => l.cost+r.cost

def signed (a : ByteArray) (t : Nat) : Int :=
  let v := get3 a t + 16777216 * Decode24.get a (t+3)
  if v < 2147483648 then v else (v : Int)-4294967296

partial def readTree (a : ByteArray) (g : Graph) (d : Domain) (t : Nat) : Tree × Nat := Id.run do
  let code := get2 a t
  if code == 65535 then
    let i := Decode24.get a (t+2)
    let j := Decode24.get a (t+3)
    let w := signed a (t+4)
    let (l,u) := readTree a g (d.tighten i j w) (t+8)
    let (r,v) := readTree a g (d.tighten j i (-w)) u
    return (.fork i j w l r,v)
  if code == 65534 then
    let j := Decode24.get a (t+2)
    let q := (Array.range (2*g.n)).map fun k => signed a (t+3+4*k)
    return (.leaf (rows g d j q),t+3+8*g.n)
  let j := code%64/4
  return (.leaf (rows g d j (predict g d j code)),t+2)

def faces (fs : Faces) (sep : String) : String :=
  let face := fun (f : Face) => "[" ++ String.intercalate sep (f.toList.map toString) ++ "]"
  "[" ++ String.intercalate sep (fs.toList.map face) ++ "]"

abbrev Batch := Array (Faces × Tree)

def direct (b part : Nat) (group : Batch) (dest : System.FilePath) : IO Unit := do
  let name := s!"Core{b}Part{part}"
  let mut pats := #[]
  let mut traces := #[]
  let mut mats := #[]
  for (f,t) in group do
    let .leaf r := t | throw (IO.userError "expected direct leaf")
    pats := pats.push (faces f ", ")
    traces := traces.push r.trace
    mats := mats.push r.rows
  IO.FS.writeFile (dest / (name++".lean")) s!"import Project24B{b}
namespace DiskCover.Project24B{b}.{name}
open LocalProjection
set_option maxHeartbeats 200000000
set_option maxRecDepth 20000
noncomputable def patterns : List Pattern := {list pats.toList}
noncomputable def traces : List Trace := {list traces.toList}
noncomputable def rows : List (List Row) := {list mats.toList}
theorem verified : verifyAll patterns traces rows = true := by decide +kernel
theorem checked : Safe patterns := safe verified
#print axioms checked
end DiskCover.Project24B{b}.{name}
"

abbrev Emit := StateM (Array String)

def body (t : Tree) : Emit String := do
  match t with
  | .leaf r =>
    let n := s!"leaf{(← get).size}"
    modify (·.push s!"noncomputable def {n} : Tree := (.leaf {r.trace} {r.rows})")
    return n
  | .fork i j w l r =>
    let a ← body l
    let b ← body r
    return s!"(.fork {edge i j w} {a} {b})"

def visit (t : Tree) (ctx : List String) : Emit String := do
  let mut term := ""
  let mut proof := "by decide +kernel"
  if t.cost <= 5 then term ← body t
  else
    match t with
    | .leaf _ => unreachable!
    | .fork i j w l r =>
      let a ← visit l (edge i j w :: ctx)
      let b ← visit r (edge j i (-w) :: ctx)
      term := s!"(.fork {edge i j w} {a} {b})"
      proof := s!"by rw [node{(← get).size},treeOK,Bool.and_eq_true]; exact ⟨{a}_ok,{b}_ok⟩"
  let name := s!"node{(← get).size}"
  modify (·.push s!"noncomputable def {name} : Tree := {term}")
  modify (·.push s!"theorem {name}_ok : treeOK F {list ctx} {name} = true := {proof}")
  return name

def cut (b part : Nat) (group : Batch) (dest : System.FilePath) : IO Unit := do
  let num := toString part
  let name := s!"Cut24B{b}_" ++ String.ofList (List.replicate (3-num.length) '0') ++ num
  let fs := String.intercalate "," (group.toList.map fun c => faces c.1 ",")
  let mut defs := #[]
  let mut ts := ""
  let mut proof := "by decide +kernel"
  if group.size == 1 && group[0]!.2.cost > 16 then
    let (v,ds) := (visit group[0]!.2 []).run #[s!"noncomputable def F : Pattern := {fs}"]
    ts := v
    defs := ds
    proof := s!"by rw [patterns,ts,treeBatch,Bool.and_eq_true]; exact ⟨{ts}_ok,rfl⟩"
  else
    let (vs,ds) := (group.toList.mapM fun c => body c.2).run #[]
    ts := String.intercalate "," vs
    defs := ds
  let lines := String.intercalate "\n" defs.toList
  IO.FS.writeFile (dest / (name++".lean")) s!"import ArcTree{b}
namespace DiskCover.Project24B{b}.{name}
open LocalProjection
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 20000
noncomputable def patterns : List Pattern := [{fs}]
{lines}
noncomputable def ts : List Tree := [{ts}]
theorem verified : treeBatch patterns ts = true := {proof}
theorem checked : ∀ f ∈ patterns, Excluded f := trees verified
#print axioms checked
end
end DiskCover.Project24B{b}.{name}
"

def run (b n count : Nat) (instructions counts : String) (dest : System.FilePath) : IO Unit := do
  let a := fromHex instructions
  let sizes := fromHex counts
  let mut ix := 0
  let mut t := 0
  let mut group : Batch := #[]
  let mut total := 0
  let mut part := 0
  for i in [:count] do
    let size := Decode24.get a t
    t := t+1
    let f := (Array.range size).map fun k =>
      (Array.range 3).map fun j => Decode24.get a (t+3*k+j)
    let (tree,z) := readTree a (graph b f) (domain b f) (t+3*size)
    t := z
    if !counts.isEmpty then
      group := group.push (f,tree)
      if group.size == Decode24.get sizes ix then
        if i < n then direct b ix group dest
        else
          cut b part group dest
          part := part+1
        group := #[]
        ix := ix+1
    else if i < n then
      group := group.push (f,tree)
      if group.size == 10 || i+1 == n then
        direct b (i/10) group dest
        group := #[]
    else
      if !group.isEmpty && total+tree.cost > 12 then
        cut b part group dest
        part := part+1
        group := #[]
        total := 0
      group := group.push (f,tree)
      total := total+tree.cost
  unless t == a.size do throw (IO.userError "unused projection instructions")
  if !group.isEmpty then cut b part group dest
  IO.println s!"projection {b}, {n} direct, {count-n} split"
end Project24
