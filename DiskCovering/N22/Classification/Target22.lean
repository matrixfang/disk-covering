import DiskCovering.N22.Classification.Canonical22
import DiskCovering.N22.Classification.Global22

namespace DiskCover.TwentyTwo
open Real Plantri.Grid
noncomputable section

def candidate : ℝ :=
  let c := cos (π/7)
  1 / √(4*c^2*(1-c^2)+(6*c^2-1)^2)

set_option maxHeartbeats 1500000 in
theorem candidateCut : candidate^2 ≤ cutoff := by
  have h := (abs_le.mp (approx 714286 (by decide))).2
  have check : (9009687:ℤ)*S ≤ (C 714286-E)*10000000 := by decide +kernel
  have b : (9009687:ℝ)*S ≤ ((C 714286:ℝ)-E)*10000000 := by exact_mod_cast check
  have lo : (9009687:ℝ)/10000000 ≤ cos (π/7) := by
    apply le_trans _ (cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/7)
      (show (↑(714286:ℤ):ℝ)*Plantri.Grid.unit ≤ π by norm_num [Plantri.Grid.unit]; linarith [pi_pos])
      (by norm_num [Plantri.Grid.unit]; linarith [pi_pos]))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S])
    norm_num only [Int.cast_ofNat] at h ⊢
    linarith only [h,b]
  let c := cos (π/7)
  let D := 4*c^2*(1-c^2)+(6*c^2-1)^2
  have u : (9009687/10000000:ℝ)^2 ≤ c^2 := by unfold c; nlinarith only [lo]
  have e : 1 ≤ cutoff*D := by
    unfold cutoff D
    nlinarith only [u,sq_nonneg (c^2-(9009687/10000000:ℝ)^2)]
  have pos : 0 < D := by
    by_contra! neg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ cutoff by unfold cutoff; positivity) neg)) (by linarith)
  change (1 / √D)^2 ≤ cutoff
  rw [div_pow,one_pow,sq_sqrt pos.le,div_le_iff₀ pos]
  exact e

theorem finish {r : ℝ} (mem : r ∈ radii) (le : r^2 ≤ cutoff)
    (a : ¬ retained 13 (r^2)) (b : ¬ retained 14 (r^2)) (c : ¬ retained 15 (r^2)) :
    IsLeast radii r := by
  refine ⟨mem,?_⟩
  rintro u ⟨hu,z,h⟩
  by_contra! lt
  have e : u^2 < r^2 := by nlinarith
  exact (canonical le ⟨z,u^2,e,h⟩).elim a (fun q => q.elim b c)

-- A contradiction only at radii strictly below the target is required.
theorem target (mem : candidate ∈ radii)
    (a : ¬ retained 13 (candidate^2)) (b : ¬ retained 14 (candidate^2))
    (c : ¬ retained 15 (candidate^2)) :
    R = candidate := attained.unique (finish mem candidateCut a b c)

end
end DiskCover.TwentyTwo
