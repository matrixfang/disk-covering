import DiskCovering.N21.Classification.OriginCycle
namespace DiskCover.Frontier
open AngleDag
variable {n : ℕ}

-- Decoding is untrusted. Each reconstructed edge is checked by supported.
def decodeStep (n i r : ℕ) : WalkStep n :=
  if r=0 then (⟨i,(i+1)%14,if i=13 then -9153000 else 847000⟩,none)
  else if r=1 then (⟨i,(i+13)%14,if i=0 then 10000000 else 0⟩,none)
  else
    let k := (r-2)%5+1
    let tag := (r-2)/5%3
    let arg := (r-2)/15
    let a := arg%32
    let b := arg/32%32
    let x := arg/1024
    let pair : ℤ × Ticket n :=
      if tag=0 then (1770000,.direct a)
      else if tag=1 then
        if h : x<n then (2895000,.via ⟨x,h⟩ a b) else (0,.direct a)
      else (if k=1 then 562000 else if a=b then 1000000 else 1770000,.center a b)
    (⟨i,(i+k)%14,pair.1-(if 14 ≤ i+k then 10000000 else 0)⟩,some pair.2)

def decodePath (n : ℕ) : ℕ → List ℕ → List (WalkStep n)
  | _,[] => []
  | i,r::rs =>
    let x := decodeStep n i r
    x::decodePath n x.1.dst rs

def unpack (xs : List (ℕ × List ℕ)) : Rays n :=
  xs.map fun x => (x.1,decodePath n x.1 x.2)

theorem unpack_ok {L : List (Plantri.Face n)} {xs} (h : blocked L (unpack xs)) :
    blocked L (xs.map fun x => (x.1,decodePath n x.1 x.2)) := h

#print axioms unpack_ok
end DiskCover.Frontier
