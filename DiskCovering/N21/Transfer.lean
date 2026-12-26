import DiskCovering.N21.Optimal
import DiskCovering.N21.Classification.SubdiskTransfer

namespace DiskCover
open Finset

/-- Two moving test disks may reuse sites. Only the intersection of their
possible site sets can contribute to both lower bounds. -/
theorem shared_budget {n m k : ℕ} {z : Layout n}
    {a b : P} {A B : ℝ} {shared : Finset (Fin n)}
    (left : m < (nearby z a A).card) (right : k < (nearby z b B).card)
    (keep : ∀ i, d a (z i) ≤ A^2 → d b (z i) ≤ B^2 → i ∈ shared) :
    m + 1 + (k + 1) ≤ n + shared.card := by
  have sub : nearby z a A ∩ nearby z b B ⊆ shared := by
    intro i hi
    obtain ⟨x,y⟩ := mem_inter.mp hi
    exact keep i (mem_filter.mp x).2 (mem_filter.mp y).2
  have union := card_le_univ (nearby z a A ∪ nearby z b B)
  rw [Fintype.card_fin] at union
  have := card_union_add_card_inter (nearby z a A) (nearby z b B)
  have := card_le_card sub
  omega

#print axioms shared_budget
end DiskCover

namespace Cover21
set_option maxRecDepth 16000
open DiskCover

theorem exact_bound : RadiusBound 21 candidate :=
  bound_of_minimum optimum nonneg le_rfl

theorem rational_bound : RadiusBound 21 (2628450724/10000000000) :=
  bound_of_minimum optimum (by norm_num) (le_trans (by norm_num) interval.1.le)

theorem moving21 {n : ℕ} {z : Layout n} {s r ρ : ℝ} {a : P}
    (cov : Covers z s) (pos : 0 < ρ) (size : ρ ≤ 1)
    (inside : DiskCover.sq a ≤ (1-ρ)^2) (rp : 0 ≤ r) (small : s ≤ r^2)
    (lt : s < ρ^2 * (2628450724/10000000000)^2) :
    21 < (nearby z a (ρ+r)).card :=
  moving rational_bound cov pos size inside rp small lt

#print axioms exact_bound
#print axioms rational_bound
#print axioms moving21
end Cover21
