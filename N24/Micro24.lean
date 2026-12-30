import All13
import N24Reduction14
import N24Reduction15
import N24Reduction16
import Cert14_196
import Cert15_378
import Cert16_711

namespace Cover24.Micro
open DiskCover DiskCover.TwentyFour DiskCover.Plantri
set_option maxRecDepth 32000

/-- Compare squared radii directly, with the W1041 pruning in Walk13. -/
theorem sharpLower {z : Layout 24} {s : ℝ} (cov : Covers z s) :
    solution 114 ≤ s := by
  by_contra! lt
  have small := lt.trans candidateBelow
  obtain ⟨g,y,d,_,w⟩ := same_radius cov (small.trans (by norm_num [cutoff]))
  have bounds := range24 d w small
  have f : FeasibleBelow (solution 114) g := ⟨y,s,lt,w⟩
  rcases (show g.b.card = 13 ∨ g.b.card = 14 ∨ g.b.card = 15 ∨ g.b.card = 16 by omega)
      with size|size|size|size
  · exact no13walk d size ⟨y,s,small,w⟩
  · exact reduce14 Tree14.Cert14_196.done d size f
  · exact reduce15 Tree15.Cert15_378.done d size f
  · exact reduce16 Tree16.Cert16_711.done d size f

/-- One point works simultaneously for all 24 centers and all smaller radii. -/
theorem farPoint (z : Fin 24 → ℝ × ℝ) :
    ∃ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 ∧
      ∀ i : Fin 24, solution 114 ≤ (p.1 - (z i).1)^2 + (p.2 - (z i).2)^2 := by
  obtain ⟨p,hp,hm⟩ := max_exists z
  have cov : Covers z (f z p) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
      Finset.univ_nonempty (fun i => d x (z i))
    exact ⟨i,hi.ge.trans (hm hx)⟩
  exact ⟨p,hp,fun i => (sharpLower cov).trans (near_le z p i)⟩

/-- The complete set of feasible radii, with the endpoint included. -/
theorem feasible24 (r : ℝ) :
    (0 ≤ r ∧ ∃ z : Fin 24 → ℝ × ℝ, ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 24, (p.1 - (z i).1)^2 + (p.2 - (z i).2)^2 ≤ r^2) ↔
    Real.sqrt (solution 114) ≤ r := by
  constructor
  · rintro ⟨hr,z,cov⟩
    exact (Real.sqrt_le_iff.mpr ⟨hr,sharpLower (z := z) (s := r^2) cov⟩)
  · intro h
    refine ⟨(Real.sqrt_nonneg _).trans h,centers solution,?_⟩
    intro p hp
    obtain ⟨i,hi⟩ := realized p hp
    exact ⟨i,hi.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)⟩

/-- Uniqueness concerns the root in the isolation box, not the minimizing layout. -/
theorem sharp24 :
    (∃! x : Fin 219 → ℝ, x ∈ box ∧ F x = 0) ∧
    ∀ x : Fin 219 → ℝ, x ∈ box → F x = 0 →
      (245301650168523909950581281845913154110540814246744181950122/10^60 <
        Real.sqrt (x 114) ∧ Real.sqrt (x 114) <
        245301650168523909950581281845913154110540814246744181950123/10^60) ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ z : Fin 24 → ℝ × ℝ, ∀ p : ℝ × ℝ,
        p.1^2 + p.2^2 ≤ 1 →
        ∃ i : Fin 24, (p.1 - (z i).1)^2 + (p.2 - (z i).2)^2 ≤ r^2}
        (Real.sqrt (x 114)) := by
  refine ⟨Newton.root_unique,?_⟩
  intro x hx hF
  have e : x = solution := Newton.root_unique.unique ⟨hx,hF⟩ root
  subst x
  exact ⟨interval,(feasible24 _).mpr le_rfl,fun {r} hr => (feasible24 r).mp hr⟩

#print axioms sharpLower
#print axioms farPoint
#print axioms feasible24
#print axioms sharp24
end Cover24.Micro
