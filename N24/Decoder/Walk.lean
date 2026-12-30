/- Reconstruct the structural witnesses from ordered splits and pattern hits.
   The resulting files are checked with decide +kernel. -/
import Init
namespace Decode24

abbrev Face := Array Nat
abbrev Path := List Face
def bit (i : Nat) := 1 <<< i
def first (n : Nat) := (n &&& (n ^^^ (n-1))).log2
def list (s : List String) := "[" ++ String.intercalate "," s ++ "]"
def pair (i j : Nat) := s!"({i},{j})"
def triple (f : Face) := s!"({f[0]!},{f[1]!},{f[2]!})"
def subset (s : Nat) := (List.range 24).filter (fun k => s.testBit k)

structure State where
  b : Nat
  adj : Array Nat
  row : Array Nat
  tip : Array Nat
  idx : Array Nat

def state (b : Nat) (fs : Path) : State := Id.run do
  let mut adj := Array.replicate 24 0
  let mut row := Array.replicate (24*24) 0
  let mut tip := Array.replicate b 0
  let mut idx := Array.replicate b 0
  for f in fs, a in [:fs.length] do
    let mask := bit f[0]! ||| bit f[1]! ||| bit f[2]!
    for r in [:3] do
      let i := f[r]!
      adj := adj.set! i (adj[i]! ||| mask)
      for j in f do row := row.set! (24*i+j) a
      if i < b && f[(r+1)%3]! == (i+1)%b then
        tip := tip.set! i (f[(r+2)%3]!+1)
        idx := idx.set! i a
  return ⟨b,adj,row,tip,idx⟩

def State.atRow (s : State) (i j : Nat) := s.row[24*i+j]!

def State.cross (s : State) : String := Id.run do
  let b := s.b
  let mut arcs := Array.replicate (b*b) 0
  for i in [:b] do
    for k in [i+2:b] do
      let x := ((s.adj[i]! &&& s.adj[k]!) >>> b) <<< b
      arcs := arcs.set! (i*b+k) (if s.adj[i]!.testBit k then x ||| bit i else x)
  for i in [:b] do
    for k in [i+2:b] do
      let xs := arcs[i*b+k]!
      if xs == 0 then continue
      for j in [i+1:k] do
        for l in [k+1:b] do
          let ys := arcs[j*b+l]!
          if ys == 0 then continue
          for x in subset xs do
            for y in subset ys do
              if x == y then continue
              let t := [i,j,k,l,x,y,s.atRow i (if x == i then k else x),s.atRow k x,
                s.atRow j (if y == j then l else y),s.atRow l y]
              return ".cross " ++ String.intercalate " " (t.map toString)
  return ""

def win (tip : Array Nat) : Nat := Id.run do
  let b := tip.size
  let mut lo := 0
  let mut hi := 0
  for i in [:b] do
    let x := tip[i]!
    let y := tip[(i+1)%b]!
    lo := 2*lo + if x != 0 && x == y then 1 else 0
    hi := 2*hi + if x == 0 || y == 0 || x == y then 1 else 0
  for j in [1:b] do
    if ((lo <<< j) % bit b ||| (lo >>> (b-j))) > hi then return j
  return 0

def State.order (s : State) : String := Id.run do
  let mut tip := s.tip
  if win tip == 0 then return ""
  for t in [:s.b] do
    let i := s.b-1-t
    let prev := tip[i]!
    tip := tip.set! i 0
    if win tip == 0 then tip := tip.set! i prev
  let mut n := s.b
  for _ in [:s.b] do
    if tip[n-1]! != 0 then break
    n := n-1
  let terms := (List.range n).map fun i =>
    if tip[i]! == 0 then "none" else "some " ++ pair (tip[i]!-1) s.idx[i]!
  return s!".order {list terms} {win tip}"

def State.shell (s : State) : String := Id.run do
  let mut z := #[]
  for i in [s.b:24] do
    let m := s.adj[i]! % bit s.b
    if m == 0 then return ""
    let j := first m
    z := z.push (pair j (s.atRow i j))
  return ".shell " ++ list z.toList

structure Edge where
  i : Nat
  j : Nat
  w : Int
  kind : Int
  a : Nat := 0
  b : Nat := 0
  deriving Inhabited

def Edge.code (e : Edge) :=
  let k := if e.kind == -1 then "none" else if e.kind == -2 then s!"some (.direct {e.a})"
           else s!"some (.via {e.kind} {e.a} {e.b})"
  s!"(⟨{e.i},{e.j},{e.w*1000}⟩,{k})"

def Edge.len (e : Edge) (b : Nat) := (b+e.j-e.i)%b

def Edge.window (e : Edge) (b start shift : Nat) : String :=
  let lo := start+(b+e.i-start)%b
  let path := if e.kind == -2 then s!".direct {e.a-shift}"
              else s!".via {e.kind} {e.a-shift} {e.b-shift}"
  s!"⟨{lo},{lo+e.len b},{path}⟩"

-- The first window may use the new face. The remaining windows must use only older rows.
def groupHint (b i j k : Nat) (wins : List Edge) : Option (Nat × String) := Id.run do
  let fresh := wins.filter fun e => e.a == 0 || (e.kind >= 0 && e.b == 0)
  let [e] := fresh | return none
  if e.kind != (k : Int) || e.a == e.b then return none
  let rev := e.b == 0
  let x := if rev then (b+e.j-1)%b else e.i
  if x != i && x != j then return none
  let old := (wins.filter fun a => a.i != e.i).mergeSort fun a c =>
    (a.i+b-e.i)%b <= (c.i+b-e.i)%b
  let rest := list (old.map fun a => a.window b e.i 1)
  let t := max e.a e.b - 1
  return some (t,s!".fan {e.i} {e.i+e.len b} {t} {rev} {rest}")

abbrev Evidence := String × Option (Nat × String)

def State.cycle (s : State) (i j k : Nat) : Evidence := Id.run do
  let b := s.b
  let mut edges : Array Edge := #[]
  for i in [:b] do
    let j := (i+1)%b
    let wrap : Int := if j == 0 then 10000 else 0
    edges := edges.push ⟨i,j,790-wrap,-1,0,0⟩
    edges := edges.push ⟨j,i,wrap,-1,0,0⟩
    for k in [3:7] do
      let v := (i+k-1)%b
      let w : Int := if i+k >= b then 10000 else 0
      let m := s.adj[i]! &&& s.adj[v]!
      if k <= 4 && s.adj[i]!.testBit v then
        edges := edges.push ⟨i,(i+k)%b,1635-w,-2,s.atRow i v,0⟩
      else if k >= 4 && m != 0 then
        let x := first m
        edges := edges.push ⟨i,(i+k)%b,2635-w,x,s.atRow i x,s.atRow v x⟩
  let mut dist := Array.replicate b (0 : Int)
  let mut pre := Array.replicate b (default : Edge)
  let mut x := b
  for _ in [:b] do
    x := b
    for e in edges do
      let t := dist[e.i]! + e.w
      if dist[e.j]! > t then
        x := e.j
        dist := dist.set! x t
        pre := pre.set! x e
    if x == b then return ("",none)
  for _ in [:b] do x := pre[x]!.i
  let start := x
  let mut es := []
  for _ in [:b] do
    let e := pre[x]!
    x := e.i
    es := e :: es
    if x == start then break
  if (es.map (fun e => e.len b)).sum == b && es.all (fun e => e.len b <= 6) then
    let wins := es.filter fun e => e.kind != -1
    let xs := list (wins.map fun e => e.window b start 0)
    return (s!".windows {start} {xs}",groupHint b i j k wins)
  return (s!".loop {start} {list (es.map Edge.code)}",none)

def budget (b : Nat) (fs : Path) : String := Id.run do
  let mut m := Array.replicate 24 0
  for i in [:b] do m := m.set! ((i+1)%b) (bit i)
  for f in fs do
    for j in [:3] do
      let i := f[j]!
      m := m.set! i (m[i]! ||| bit f[(j+1)%3]!)
  let mut z := #[]
  for i in [:24] do
    for j in [:24] do
      if m[j]!.testBit i && !m[i]!.testBit j then z := z.push (pair i j)
  return ".budget " ++ list z.toList

def reject (b i j k : Nat) (fs : Path) : Evidence := Id.run do
  let s := state b fs
  let x := s.cross
  if !x.isEmpty then return (x,none)
  let y := s.order
  if !y.isEmpty then return (y,none)
  let z := s.shell
  if !z.isEmpty then return (z,none)
  let w := s.cycle i j k
  if !w.1.isEmpty then return w
  return (budget b fs,none)

def far (b p : Nat) := ((List.range (21-b)).map fun d => bit ((p+b-10+d)%b)).sum

def narrow (b i j mask : Nat) (fs : Path) : Nat × List String := Id.run do
  let mut keep := mask
  let mut opts := #[]
  for f in fs, t in [:fs.length] do
    let xs := bit f[0]! ||| bit f[1]! ||| bit f[2]!
    for p in f do
      if p >= b then continue
      let ban := far b p
      if ban.testBit i || ban.testBit j then keep := keep - (keep &&& xs)
      for x in [i,j] do
        if xs.testBit x then opts := opts.push (x,p,t,ban)
  let mut hints := #[]
  for _ in [:b] do
    let mut best := 0
    let mut pick := (0,0,0,0)
    for a in opts do
      let z := keep &&& a.2.2.2
      if z == 0 then continue
      let cost := (subset z).length
      if cost > best then
        best := cost
        pick := a
    if best == 0 then break
    let (x,p,t,ban) := pick
    keep := keep - (keep &&& ban)
    hints := hints.push s!".arc {x} {p} {t}"
  return (keep,hints.toList)

def fromHex (s : String) : ByteArray := Id.run do
  let a := s.toUTF8
  let digit := fun (c : UInt8) => if c < 65 then c-48 else c-87
  let mut r := ByteArray.emptyWithCapacity (a.size/2)
  for i in [:a.size/2] do r := r.push (digit a[2*i]!*16+digit a[2*i+1]!)
  return r

def get (s : ByteArray) (i : Nat) := s[i]!.toNat
def get2 (s : ByteArray) (i : Nat) := get s i + 256*get s (i+1)
def get3 (s : ByteArray) (i : Nat) := get2 s i + 65536*get s (i+2)
structure Data where
  b : Nat
  shape : ByteArray
  hits : ByteArray
  lookup : ByteArray
  dest : System.FilePath

structure Cursor where
  pos : Nat := 0
  hit : Nat := 0
  count : Nat := 0
structure Part where
  term : String
  size : Nat := 1
  refs : List String := []
  deriving Inhabited

abbrev M := StateT Cursor IO

def pattern (d : Data) : M Part := do
  let off := (← getThe Cursor).hit
  let ix := 4 * get2 d.hits off
  let g := get2 d.lookup ix
  let i := get d.lookup (ix+2)
  let n := get d.lookup (ix+3)
  let j := get d.hits (off+2)
  let xs := (List.range (24-d.b+n)).map fun k => toString (get d.hits (off+3+k))
  modify fun c => { c with hit := off+3+xs.length }
  let a := list (xs.take (24-d.b))
  let q := list (xs.drop (24-d.b))
  return { term := s!".pattern ⟨{g},{i},{((j+1)/2)%d.b},{j%2 == 1},{a},{q}⟩" }

def emit (d : Data) (fs : Path) (p : Part) : M String := do
  let num := toString (← getThe Cursor).count
  let b := d.b
  let name := s!"Cert{b}_" ++ String.ofList (List.replicate (3-num.length) '0') ++ num
  modify fun c => { c with count := c.count+1 }
  let mut body := p.term
  let mut imports := ""
  let mut proof := ""
  for k in [:p.refs.length], r in p.refs do
    imports := imports ++ s!"import {r}\n"
    body := body.replace ("@"++r++"@") (toString k)
    proof := proof ++ s!"  rw [List.forall_mem_cons]\n  refine ⟨{r}.done,?_⟩\n"
  let refs := list (p.refs.map (· ++ ".start"))
  let text := s!"import N24Tree{b}
{imports}namespace DiskCover.TwentyFour.Tree{b}.{name}
set_option maxRecDepth 16000
set_option maxHeartbeats 800000000
noncomputable def start : Faces := {list (fs.map triple)}
noncomputable def data : Tree := {body}
theorem done : Closed start := by
  refine checked (L:=start) (refs:={refs}) (fuel:=36) (t:=data) ?_ (by decide +kernel)
{proof}  simp
#print axioms done
end DiskCover.TwentyFour.Tree{b}.{name}
"
  IO.FS.writeFile (d.dest / (name++".lean")) text
  return name

partial def gen (d : Data) (fs : Path) : M Part := do
  let off := (← getThe Cursor).pos
  modify fun c => { c with pos := off+12 }
  let i := get d.shape off
  let j := get d.shape (off+1)
  let m := get d.shape (off+2)
  let (keep,bans) := narrow d.b i j (get3 d.shape (off+3)) fs
  let sub := get3 d.shape (off+6)
  let pat := get3 d.shape (off+9)
  let mut answers : Array String := Array.replicate 24 ""
  let mut opts := #[]
  let mut pending := keep - (keep &&& (sub ||| pat))
  for k in subset pending do
    let (ans,group) := reject d.b i j k (#[i,j,k]::fs)
    answers := answers.set! k ans
    if let some (t,hint) := group then
      let f := fs[t]!
      opts := opts.push (bit f[0]! ||| bit f[1]! ||| bit f[2]!,hint)
  let mut hints := bans
  for _ in [:opts.size] do
    let mut best := 1
    let mut drop := 0
    let mut proof := ""
    for (vs,hint) in opts do
      let xs := vs &&& pending
      let n := (subset xs).length
      if n > best then
        best := n
        drop := xs
        proof := hint
    if drop == 0 then break
    pending := pending-drop
    hints := proof::hints
  let kids := (subset (pending ||| sub ||| pat)).toArray
  let mut parts := #[]
  let mut size := 1
  for k in kids do
    let child := #[i,j,k] :: fs
    let part ← if sub.testBit k then gen d child else if pat.testBit k then pattern d
      else pure { term := answers[k]! }
    size := size + part.size
    parts := parts.push part
  let limit := if d.b == 16 then 1350 else 950
  if size > limit then
    let order := (List.range parts.size).mergeSort fun a b => parts[a]!.size >= parts[b]!.size
    for a in order do
      let part := parts[a]!
      if size <= limit || part.size < 3 then break
      let name ← emit d (#[i,j,kids[a]!]::fs) part
      parts := parts.set! a ⟨".ref @" ++ name ++ "@",1,[name]⟩
      size := size+1-part.size
  let xs := (List.range parts.size).map fun a => s!"({kids[a]!},{parts[a]!.term})"
  return ⟨s!".split {i} {j} {m} {list hints} {list xs}", size, parts.toList.flatMap (·.refs)⟩

def run (b : Nat) (shape hits lookup : String) (dest : System.FilePath) : IO Unit := do
  let d : Data := ⟨b,fromHex shape,fromHex hits,fromHex lookup,dest⟩
  let (p,c) ← (gen d []).run {}
  unless c.pos == d.shape.size && c.hit == d.hits.size do throw (IO.userError "unused records")
  let (name,_) ← (emit d [] p).run c
  IO.println s!"{name}   splits {c.pos/12}"

end Decode24
