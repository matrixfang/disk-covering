import E23Root
namespace Cover23
open Real
noncomputable section

def solution : Z := Newton.root_unique.exists.choose
theorem root : Root solution := Newton.root_unique.exists.choose_spec
def candidate : ℝ := √(solution 120)

set_option maxRecDepth 8192 in
theorem interval :
    249953776586050183252369502777379010046867111695424496992599/10^60 < candidate ∧
    candidate < 249953776586050183252369502777379010046867111695424496992600/10^60 := by
  have h := root.1 120
  have k : numerator 120 = 624768904296290888022982536230326175250070632057223605298514826471178353281961648463874 := rfl
  rw [mid,k,abs_le] at h
  norm_num at h
  have pos : 0 ≤ solution 120 := by linarith
  have eq : candidate^2 = solution 120 := sq_sqrt pos
  have nonneg : 0 ≤ candidate := sqrt_nonneg _
  constructor <;> nlinarith only [h.1,h.2,eq,nonneg]

#print axioms root
#print axioms interval
end
end Cover23
