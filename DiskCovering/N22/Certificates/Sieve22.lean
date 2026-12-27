import DiskCovering.N22.Certificates.Codec22

namespace C22
abbrev Adj := Array Nat

def neighbors (L : List Face) : Adj := Id.run do
  let mut p := Array.replicate 22 0
  for (x,y,z) in L do
    let m := (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)
    for i in [x.val,y.val,z.val] do p := p.set! i (p[i]! ||| m)
  return p

-- Recompute the structural domain. A wrong guess is rejected by the split rule.
def domain (b i j : Nat) (L : List Face) : Nat × Nat := Id.run do
  let mut fresh := b
  let mut bad := (1 <<< i) ||| (1 <<< j)
  -- The reversed rim is occupied even at the empty root.
  if j < b then bad := bad ||| (1 <<< ((j+b-1)%b))
  if i < b then bad := bad ||| (1 <<< ((i+1)%b))
  for (x,y,z) in L do
    fresh := max fresh (z.val+1)
    for (u,v) in [(x.val,y.val),(y.val,z.val),(z.val,x.val)] do
      if u == j then bad := bad ||| (1 <<< v)
      if v == i then bad := bad ||| (1 <<< u)
  for v in [i,j] do
    if v < b then
      for k in [:b] do
        if min ((k+b-v)%b) ((v+b-k)%b) > b-12 then bad := bad ||| (1 <<< k)
  let full := (1 <<< min 22 (fresh+1))-1
  return (fresh,full-(bad &&& full))

def crossing (b : Nat) (L : List Face) : List (Fin 22) := Id.run do
  let p := neighbors L
  let mut arcs := Array.replicate (b*b) 0
  for i in [:b] do
    for k in [i+2:b] do
      let m := (((p[i]! &&& p[k]!) >>> b) <<< b) + (if p[i]!.testBit k then 1 <<< i else 0)
      arcs := arcs.set! (i*b+k) m
  for i in [:b] do
    for k in [i+2:b] do
      let m := arcs[i*b+k]!
      if m == 0 then continue
      for j in [i+1:k] do
        for l in [k+1:b] do
          let n := arcs[j*b+l]!
          if n == 0 then continue
          let mut x := m.log2
          let mut y := n.log2
          if x == y then
            if m > 1 <<< x then x := (m-(1 <<< x)).log2
            else if n > 1 <<< y then y := (n-(1 <<< y)).log2
            else continue
          return [i,j,k,l,x,y].map (Fin.ofNat 22)
  return []

structure Step where
  src : Nat
  dst : Nat
  cost : Int
  via : Nat
  deriving Inhabited

def arcs (b : Nat) (p : Adj) (center : Nat := 22) : Array Step := Id.run do
  let mut es := #[]
  for i in [:b] do
    if center == 22 then
      let j := (i+1)%b
      let w : Int := if j == 0 then 10000 else 0
      es := es.push (⟨i,j,816-w,22⟩ : Step)
      es := es.push ⟨j,i,w,22⟩
    else if !(p[i]!.testBit center) then continue
    for k in [(if center == 22 then 3 else 1):7] do
      let v := (i+k-1)%b
      let j := (i+k)%b
      let w : Int := if i+k >= b then 10000 else 0
      if center != 22 then
        if p[v]!.testBit center then es := es.push ⟨i,j,(if i == v then 293 else 889)-w,24⟩
      else if k <= 4 && p[i]!.testBit v then es := es.push ⟨i,j,1691-w,23⟩
      else if k >= 4 then
        let m := p[i]! &&& p[v]!
        if m != 0 then es := es.push ⟨i,j,2747-w,m.log2⟩
  return es

-- Follow the predecessor graph after each relaxation sweep. Emit only a closed
-- negative walk, never a numerical 'infeasible' flag.
def recover (b x : Nat) (pred : Array Step) : List Step := Id.run do
  let mut l := x
  let mut seen := 0
  for _ in [:b] do
    if seen.testBit l then break
    seen := seen ||| (1 <<< l)
    l := pred[l]!.src
    if l == b then return []
  let start := l
  let mut path := []
  let mut total := (0 : Int)
  for _ in [:b] do
    let e := pred[l]!
    path := e::path
    total := total+e.cost
    l := e.src
    if l == start then return if total < 0 then path else []
  return []

def negative (b : Nat) (es : Array Step) : List Step := Id.run do
  let mut d := Array.replicate b (0 : Int)
  let mut pred := Array.replicate b (⟨b,b,0,0⟩ : Step)
  for _ in [:b] do
    let mut last := b
    for e in es do
      let n := d[e.src]!+e.cost
      if d[e.dst]! > n then
        d := d.set! e.dst n
        pred := pred.set! e.dst e
        last := e.dst
    if last == b then return []
    let path := recover b last pred
    if !path.isEmpty then return path
  return []
end C22
