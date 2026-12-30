import E24Root
namespace Cover24
open Real
noncomputable section

def solution : Z := Newton.root_unique.exists.choose
theorem root : Root solution := Newton.root_unique.exists.choose_spec
def candidate : ℝ := √(solution 114)

set_option maxRecDepth 8192 in
theorem interval :
    245301650168523909950581281845913154110540814246744181950122/10^60 < candidate ∧
    candidate < 245301650168523909950581281845913154110540814246744181950123/10^60 := by
  have h := root.1 114
  have k : numerator 114 = 601728995754008863790583220168667137014527024604146031762044789413206046564972385417382 := rfl
  rw [mid,k,abs_le] at h
  norm_num at h
  have pos : 0 ≤ solution 114 := by linarith
  have eq : candidate^2 = solution 114 := sq_sqrt pos
  have nonneg : 0 ≤ candidate := sqrt_nonneg _
  constructor <;> nlinarith only [h.1,h.2,eq,nonneg]

end
end Cover24
