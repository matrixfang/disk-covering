import DiskCovering.N21.Classification.FastSpan
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {L : List (Face n)}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

structure SpanRow (n : ℕ) where
  x : Face n
  y : Face n
  i : Fin n
  j : Fin n
  v : Fin n

def SpanRow.valid (r : SpanRow n) := far [r.x,r.y] r.i r.j r.v 0 1

-- Unordered containment suffices, even if both witnesses use the same face.
def containsFace (L : List (Face n)) (x : Face n) :=
  ∃ y ∈ L, ∀ i, touch x i = true → touch y i = true

theorem spanTable {rows : List (SpanRow n)} (cert : rows.all SpanRow.valid)
    (seq : Aligned R u) (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    {r : SpanRow n} (m : r ∈ rows) (x : containsFace L r.x) (y : containsFace L r.y) :
    ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  have E {f : Face n} (a : containsFace L f) {i j} (p : touch f i) (q : touch f j) :
      edge g (σ i) (σ j) := by
    obtain ⟨b,c,d⟩ := a
    obtain ⟨t,l,k⟩ := List.mem_iff_getElem.mp c
    apply edge_at (t:=t) ok
    simp only [linkAt,List.getElem?_eq_getElem l,k,Bool.and_eq_true]
    exact ⟨d _ p,d _ q⟩
  have h := List.all_eq_true.mp cert _ m
  change (decide (r.i.val < r.j.val ∧ r.j.val < 14 ∧
    4 < min (r.j.val-r.i.val) (14-(r.j.val-r.i.val))) &&
    (touch r.x r.i && touch r.x r.v) && (touch r.y r.v && touch r.y r.j)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ij,jl,d⟩,p,q⟩,a,b⟩ := h
  have e := E x p q
  have f := E y a b
  rw [fixed_owner seq rim (ij.trans jl)] at e
  rw [fixed_owner seq rim jl] at f
  have := shared lt w arcs lap ij jl e f (by decide)
  omega
#print axioms spanTable
end DiskCover.Frontier
