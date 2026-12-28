import DiskCovering.N22.Classification.Global22

-- Candidate formula from the compact proof, without the canonical search reduction.
namespace DiskCover.TwentyTwo
open Real Plantri.Grid
noncomputable section

def candidate : ℝ :=
  let c := cos (π/7)
  1 / √(4*c^2*(1-c^2)+(6*c^2-1)^2)

end
end DiskCover.TwentyTwo
