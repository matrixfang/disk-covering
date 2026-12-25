import DiskCovering.Certificates.Certificate

namespace DiskCover.Plantri.Cert
open Finset
variable {n : ℕ}

section
variable [NeZero n]
abbrev Rotation (n : ℕ) := List (List (Fin n))

def successor (a : Rotation n) (i j : Fin n) : Fin n :=
  let row := a.getD j.val []
  row.getD ((row.idxOf i + 1) % row.length) 0

def rimWalk (a : Rotation n) : Nat → Fin n → Fin n → List (Fin n × Fin n)
  | 0, _, _ => []
  | t+1, i, j =>
    let k := successor a i j
    (i,j) :: if j = 0 ∧ k = 1 then [] else rimWalk a t j k

-- The outer dart is 0 → 1. The opposite orientation is used for inner faces.
def readMap (a : Rotation n) : Row n :=
  let b := rimWalk a n 0 1
  let f := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun k => (a.getD i.val []).contains k).filterMap fun k =>
      let j := successor a i k
      if i < k ∧ i < j ∧ (i,k) ∉ b then some (i,j,k) else none
  ⟨univ,b,f⟩

-- Alphabetic plantri lines, with one character per byte and a decimal order prefix.
def decode (n : ℕ) [NeZero n] (line : String) : Row n :=
  let body := (line.toList.dropWhile (· != ' ')).drop 1
  readMap ((List.splitOn ',' body).map fun row =>
    row.map fun c => Fin.ofNat n (c.toNat - 'a'.toNat))

end
def checkRow (a r : Row n) : Bool :=
  (a.b == r.b) && (a.f == r.f) && decide (a.v = r.v)

theorem matched {a r : Row n} (ok : checkRow a r = true) : a.mesh = r.mesh := by
  simp only [checkRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  simp only [Row.mesh,ok.1.1,ok.1.2,ok.2]

def catalogue {m : ℕ} (rows : Fin m → Row n) := univ.image fun i => (rows i).mesh

theorem member {m : ℕ} (rows : Fin m → Row n) (i : Fin m) {r : Row n}
    (ok : checkRow (rows i) r = true) : r.mesh ∈ catalogue rows :=
  mem_image.mpr ⟨i,mem_univ _,matched ok⟩

theorem witness_index {m : ℕ} {rows : Fin m → Row n}
    (all : CompleteUpToMirror (catalogue rows)) (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (le : t ≤ 1) (better : Improvement n t) :
    ∃ i : Fin m, ∃ (z : Layout n) (s : ℝ), s < t ∧ Witness (rows i).mesh z s := by
  obtain ⟨g,h,w⟩ := unoriented_target hn ht le all better
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨i,w⟩

#print axioms witness_index
end DiskCover.Plantri.Cert
