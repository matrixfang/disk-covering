import DiskCovering.N21.Exact.E21Root
namespace Cover21
open Real
noncomputable section

def solution : Z := Newton.root_unique.exists.choose
theorem root : Root solution := Newton.root_unique.exists.choose_spec
def candidate : ℝ := √(solution 92)

set_option maxRecDepth 8192 in
theorem interval :
    262845072403584580653861950178999493509063772851358688245421/10^60 < candidate ∧
    candidate < 262845072403584580653861950178999493509063772851358688245422/10^60 := by
  have h := root.1 92
  have k : numerator 92 = 690875320868456204829888164872726710281871207634349131199870340501501092975597187547547 := rfl
  rw [mid,k,abs_le] at h
  norm_num at h
  have pos : 0 ≤ solution 92 := by linarith
  have eq : candidate^2 = solution 92 := sq_sqrt pos
  have nonneg : 0 ≤ candidate := sqrt_nonneg _
  constructor <;> nlinarith only [h.1,h.2,eq,nonneg]

#print axioms root
#print axioms interval
end
end Cover21
