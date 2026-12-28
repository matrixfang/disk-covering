import DiskCovering.N22.Certificates.Codec22
import DiskCovering.N22.Lower.EnergyElim22

namespace DiskCover.TwentyTwo.Energy
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000
network22 Boundary 14 "5194947683 0,1;353219847 0,2 0,12;77867472 0,3;-62660186 0,4 0,10;-124152666 0,5;-130848327 0,6 0,8;-134592749 0,7;-104732827 0,9;30010727 0,11;4447571370 0,13;4447591370 1,2 3,4 5,6 7,8 9,10 11,12;353239847 1,3 1,13 2,4 3,5 4,6 5,7 6,8 7,9 8,10 9,11 10,12 11,13;30030727 1,4 2,13 3,6 5,8 7,10 9,12;-62640186 1,5 1,11 2,6 2,12 3,7 3,13 4,8 5,9 6,10 7,11 8,12 9,13;-104712827 1,6 2,11 3,8 4,13 5,10 7,12;-130828327 1,7 1,9 2,8 2,10 3,9 3,11 4,10 4,12 5,11 5,13 6,12 7,13;-134572749 1,8 2,9 3,10 4,11 5,12 6,13;-124132666 1,10 2,7 3,12 4,9 6,11 8,13;77887472 1,12 2,5 4,7 6,9 8,11 10,13;5194967683 2,3 4,5 6,7 8,9 10,11 12,13"
theorem BoundaryNonneg (x : ℕ → ℝ) : 0 ≤ energy x Boundary0 :=
  positive x _ [Boundary1,Boundary2,Boundary3,Boundary4,Boundary5,Boundary6,Boundary7,Boundary8,Boundary9,Boundary10,Boundary11,Boundary12,Boundary13] (by decide +kernel)
end DiskCover.TwentyTwo.Energy
