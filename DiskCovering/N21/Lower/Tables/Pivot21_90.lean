import DiskCovering.Geometry.Extrema
namespace Cover21
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem pivot90 (x : ℕ → ℝ) : 0 ≤ 146166229*(x 90)^2 + (-196696144)*x 90*x 91 + 66173585*(x 91)^2 := by
  linarith only [sq_nonneg (146166229*x 90 + (-98348072)*x 91), sq_nonneg (x 91)]
#print axioms pivot90
theorem pivot91 (x : ℕ → ℝ) : 0 ≤ 105106222*(x 91)^2 := by
  linarith only [sq_nonneg (105106222*x 91)]
#print axioms pivot91
end
end Cover21
