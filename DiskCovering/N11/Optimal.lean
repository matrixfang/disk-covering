import DiskCovering.N11.Exact.Root
import DiskCovering.N11.Upper.Cover
import DiskCovering.N11.Lower.Box
import DiskCovering.N11.Lower.Balance
import DiskCovering.N11.Lower.Continuous

namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real Cover11
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- The unique solution of the pinned 110-equation system in its isolating box. -/
def solution : Z := Classical.choose Newton.root_unique.exists

theorem root : Root solution := Classical.choose_spec Newton.root_unique.exists

def radius11 : ℝ := √(solution 56)

theorem certificate {z : Z} (h : Root z) : Nonempty (Stress (candidate z) (z 56)) := by
  exact ⟨{
    w := wt z
    l := lam z
    rim := pinned_unit h
    weights := positive_weights h.1
    exists_pos := ⟨0,by change 0 < z 57; linarith only [abs_le.mp (tight57 h.1)]⟩
    active := contacts h
    radial := lambda_pos h.1
    budget := lambda_sum h.1
    balance := equilibrium h
    stiffness := stiff (minorChecks h.1)
  }⟩

theorem optimum_sq :
    IsLeast {s : ℝ | ∃ c : Layout 11, Covers c s} (solution 56) := by
  obtain ⟨cert⟩ := certificate root
  refine ⟨⟨_,sound (candidate_witness root)⟩,?_⟩
  rintro u ⟨c,h⟩
  exact le_of_not_gt fun lt =>
    exact_lower (range11 root.1).2 (aligned11 root.1) cert ⟨c,u,lt,h⟩

theorem square : radius11^2 = solution 56 :=
  sq_sqrt (le_trans (by norm_num) (range11 root.1).1)

theorem realized : Witness targetRow (candidate solution).center (radius11^2) := by
  rw [square]
  exact candidate_witness root

theorem optimum :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 11, Covers c (r^2)} radius11 := by
  refine ⟨⟨sqrt_nonneg _,_,sound realized⟩,?_⟩
  rintro r ⟨hr,c,h⟩
  exact sqrt_le_iff.mpr ⟨hr,optimum_sq.2 ⟨c,h⟩⟩

def digits : ℕ := 379983853119838689722261606136093214308718956152215317016388

theorem radius_interval :
    (digits:ℝ)/10^60 < radius11 ∧ radius11 < ((digits:ℝ)+1)/10^60 := by
  have h := abs_le.mp (root.1 56)
  unfold mid at h
  rw [show numerator 56 = 1443877286317991431326342415014707733907928813731085463236241780571050056130439355734111 by rfl] at h
  norm_num at h
  have a : 0 ≤ radius11 := sqrt_nonneg _
  norm_num [digits]
  constructor <;> nlinarith only [h,square,a]

#print axioms certificate
#print axioms optimum_sq
#print axioms realized
#print axioms optimum
#print axioms radius_interval
end
end DiskCover.Plantri.FixedRim.Eleven
