import Lean

namespace C22
-- Little-endian blocks written using 85 printable characters (no quote or backslash).
def unbase (s : String) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut a := 0
  let mut n := 0
  for c in s.toUTF8 do
    let k := c.toNat
    a := a*85 + (k - 33 - (if k>34 then 1 else 0) - (if k>92 then 1 else 0))
    n := n+1
    if n == 5 then
      for i in [:4] do out := out.push (a >>> (8*i)).toUInt8
      a := 0
      n := 0
  return out

-- Raw LZMA1, lc=1, lp=pb=0. The first three bytes delimit the output.
-- This runs only while elaborating data. No decoded flag is accepted as a proof.
structure Decoder where
  src : ByteArray
  pos : Nat
  range : Nat
  code : Nat
  probs : Array Nat

abbrev M := StateM Decoder
def norm (s : Decoder) : Decoder :=
  if s.range < 16777216 then
    { s with range := s.range*256, code := s.code*256+s.src[s.pos]!.toNat, pos := s.pos+1 }
  else s

def bit (i : Nat) : M Nat := fun s =>
  let p := s.probs[i]!
  let b := (s.range >>> 11)*p
  if s.code < b then
    (0,norm {s with range := b, probs := s.probs.set! i (p+((2048-p) >>> 5))})
  else
    (1,norm {s with range := s.range-b,code := s.code-b,probs := s.probs.set! i (p-(p >>> 5))})

def tree (i n : Nat) (rev := false) : M Nat := do
  let mut t := 1
  let mut r := 0
  for k in [:n] do
    let u ← bit (i+t)
    t := 2*t+u
    r := r+(u <<< k)
  return if rev then r else t-(1 <<< n)

def len (i : Nat) : M Nat := do
  if (← bit i) == 0 then return 2+(← tree (i+2) 3)
  if (← bit (i+1)) == 0 then return 10+(← tree (i+10) 3)
  return 18+(← tree (i+18) 8)

def dist (n : Nat) : M Nat := do
  let slot ← tree (700+64*min (n-2) 3) 6
  if slot < 4 then return slot+1
  let k := (slot >>> 1)-1
  let base := (2+slot%2) <<< k
  if slot < 14 then return base+1+(← tree (960+base-slot-1) k true)
  let mut r := 0
  for _ in [:k-4] do
    let b ← modifyGet fun s =>
      let h := s.range >>> 1
      if s.code < h then (0,norm {s with range:=h})
      else (1,norm {s with range:=h,code:=s.code-h})
    r := 2*r+b
  return base+1+16*r+(← tree 1080 4 true)

def expand (size : Nat) : M ByteArray := do
  let mut out := ByteArray.empty
  let mut st := 0
  let mut a := 1
  let mut b := 1
  let mut c := 1
  let mut d := 1
  for _ in [:size] do
    if out.size >= size then break
    if (← bit st) == 0 then
      let last := if out.size == 0 then 0 else out[out.size-1]!.toNat
      let off := 1100 + 768*(last >>> 7)
      let mut t := 1
      let mut same := decide (st >= 7)
      let m := if same then out[out.size-a]!.toNat else 0
      for j in [:8] do
        let v := (m >>> (7-j))%2
        let u ← bit (off+t+if same then 256*(1+v) else 0)
        t := 2*t+u
        same := same && u == v
      out := out.push (t-256).toUInt8
      st := if st < 4 then 0 else if st < 10 then st-3 else st-6
    else
      let mut n := 0
      if (← bit (12+st)) == 0 then
        n ← len 80
        d := c
        c := b
        b := a
        a ← dist n
        st := if st < 7 then 7 else 10
      else
        if (← bit (24+st)) == 0 then
          if (← bit (36+st)) == 0 then n := 1
        else
          let mut w := b
          if (← bit (48+st)) != 0 then
            w := c
            if (← bit (60+st)) != 0 then
              w := d
              d := c
            c := b
          b := a
          a := w
        if n == 1 then st := if st < 7 then 9 else 11
        else
          n ← len 380
          st := if st < 7 then 8 else 11
      if a > out.size || out.size+n > size then return ByteArray.empty
      for _ in [:n] do out := out.push out[out.size-a]!
  return out

def unpack (s : String) : ByteArray := Id.run do
  let bs := unbase s
  let size := bs[0]!.toNat+256*bs[1]!.toNat+65536*bs[2]!.toNat
  let mut code := 0
  for i in [4:8] do code := code*256+bs[i]!.toNat
  return ((expand size).run ⟨bs,8,4294967295,code,Array.replicate 2700 1024⟩).1
abbrev Get := StateM (ByteArray × Nat)
def byte : Get Nat := fun (s,i) => (s[i]!.toNat,(s,i+1))
def fin (n : Nat) [NeZero n] : Get (Fin n) := do return Fin.ofNat n (← byte)
def site := fin 22
def faces : Get (List (Fin 22 × Fin 22 × Fin 22)) := do
  (List.range (← byte)).mapM fun _ => do return (← site,← site,← site)
def claims : Get (List (Option (Fin 22 × Nat))) := do
  let mut r := []
  for _ in [:16] do
    let v ← byte
    if v == 23 then break
    if v == 22 then r := none :: r
    else r := some (Fin.ofNat 22 v,← byte) :: r
  return r.reverse
def nums : Get (List Nat) := do (List.range (← byte)).mapM fun _ => byte
end C22

namespace C22
abbrev Face := Fin 22 × Fin 22 × Fin 22
def has (x : Face) (i : Nat) := x.1.val == i || x.2.1.val == i || x.2.2.val == i
def link (L : List Face) (i j : Nat) := L.findIdx fun x => has x i && has x j
def select (x : Face) (k : Nat) := if k == 0 then x.1 else if k == 1 then x.2.1 else x.2.2
def tips (L : List Face) (b : Nat) : Get (List (Option (Fin 22 × Nat))) := do
  let mask := (← byte)+256*(← byte)
  return (List.range b).map fun i =>
    if mask.testBit i then
      let t := link L i ((i+1)%b)
      let f := L[t]!
      some (select f (if f.1.val == i then 2 else if f.2.1.val == i then 0 else 1),t)
    else none
def nextBlock : Get (Nat × List Nat × String) := do
  let n := (← byte)+256*(← byte)
  let r ← (List.range (← byte)).mapM fun _ => do return (← byte)+256*(← byte)
  let size := (← byte)+256*(← byte)
  let (s,i) ← get
  set (s,i+size)
  return (n,r,String.ofList ((s.extract i (i+size)).data.toList.map fun x => Char.ofNat (x.toNat+256)))
def binary (s : String) : ByteArray := s.toList.foldl (fun a c => a.push c.toNat.toUInt8) ByteArray.empty
end C22

-- Only data expressions are packed. Their types, verifiers and proofs remain explicit.
open Lean in
elab "packed22%" s:str : term <= expected => do
  let some input := String.fromUTF8? (C22.unpack s.getString)
    | throwError "invalid UTF-8"
  match Parser.runParserCategory (← getEnv) `term input with
  | .ok stx => Elab.Term.elabTerm stx expected
  | .error e => throwError e
