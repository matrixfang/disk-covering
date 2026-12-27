import DiskCovering.N22.Lower.Frame22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false
theorem unit0_28 (t : ℝ) :
    dist2 (frame t 0) (frame t 28) = candidate^2 := by
  rw [show frame t 0 = V (base t 0) (p+1) q from rfl,
      show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit0_29 (t : ℝ) :
    dist2 (frame t 0) (frame t 29) = candidate^2 := by
  rw [show frame t 0 = V (base t 0) (p+1) q from rfl,
      show frame t 29 = V (base t 0) (2*p) (2*q) from (show V (base t 0) (2*p) (2*q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit0_42 (t : ℝ) :
    dist2 (frame t 0) (frame t 42) = candidate^2 := by
  rw [show frame t 0 = V (base t 0) (p+1) q from rfl,
      show frame t 42 = V (base t 0) p q from (show V (base t 0) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit1_29 (t : ℝ) :
    dist2 (frame t 1) (frame t 29) = candidate^2 := by
  rw [show frame t 1 = V (base t 1) (p+1) (-q) from rfl,
      show frame t 29 = V (base t 1) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 0) (2*p) (2*q) = _ from by rw [down1,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit1_30 (t : ℝ) :
    dist2 (frame t 1) (frame t 30) = candidate^2 := by
  rw [show frame t 1 = V (base t 1) (p+1) (-q) from rfl,
      show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit1_42 (t : ℝ) :
    dist2 (frame t 1) (frame t 42) = candidate^2 := by
  rw [show frame t 1 = V (base t 1) (p+1) (-q) from rfl,
      show frame t 42 = V (base t 1) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 0) p q = _ from by rw [down1,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit2_30 (t : ℝ) :
    dist2 (frame t 2) (frame t 30) = candidate^2 := by
  rw [show frame t 2 = V (base t 1) (p+1) q from rfl,
      show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit2_31 (t : ℝ) :
    dist2 (frame t 2) (frame t 31) = candidate^2 := by
  rw [show frame t 2 = V (base t 1) (p+1) q from rfl,
      show frame t 31 = V (base t 1) (2*p) (2*q) from (show V (base t 1) (2*p) (2*q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit2_43 (t : ℝ) :
    dist2 (frame t 2) (frame t 43) = candidate^2 := by
  rw [show frame t 2 = V (base t 1) (p+1) q from rfl,
      show frame t 43 = V (base t 1) p q from (show V (base t 1) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit3_31 (t : ℝ) :
    dist2 (frame t 3) (frame t 31) = candidate^2 := by
  rw [show frame t 3 = V (base t 2) (p+1) (-q) from rfl,
      show frame t 31 = V (base t 2) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 1) (2*p) (2*q) = _ from by rw [down2,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit3_32 (t : ℝ) :
    dist2 (frame t 3) (frame t 32) = candidate^2 := by
  rw [show frame t 3 = V (base t 2) (p+1) (-q) from rfl,
      show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit3_43 (t : ℝ) :
    dist2 (frame t 3) (frame t 43) = candidate^2 := by
  rw [show frame t 3 = V (base t 2) (p+1) (-q) from rfl,
      show frame t 43 = V (base t 2) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 1) p q = _ from by rw [down2,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit4_32 (t : ℝ) :
    dist2 (frame t 4) (frame t 32) = candidate^2 := by
  rw [show frame t 4 = V (base t 2) (p+1) q from rfl,
      show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit4_33 (t : ℝ) :
    dist2 (frame t 4) (frame t 33) = candidate^2 := by
  rw [show frame t 4 = V (base t 2) (p+1) q from rfl,
      show frame t 33 = V (base t 2) (2*p) (2*q) from (show V (base t 2) (2*p) (2*q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit4_44 (t : ℝ) :
    dist2 (frame t 4) (frame t 44) = candidate^2 := by
  rw [show frame t 4 = V (base t 2) (p+1) q from rfl,
      show frame t 44 = V (base t 2) p q from (show V (base t 2) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit5_33 (t : ℝ) :
    dist2 (frame t 5) (frame t 33) = candidate^2 := by
  rw [show frame t 5 = V (base t 3) (p+1) (-q) from rfl,
      show frame t 33 = V (base t 3) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 2) (2*p) (2*q) = _ from by rw [down3,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit5_34 (t : ℝ) :
    dist2 (frame t 5) (frame t 34) = candidate^2 := by
  rw [show frame t 5 = V (base t 3) (p+1) (-q) from rfl,
      show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit5_44 (t : ℝ) :
    dist2 (frame t 5) (frame t 44) = candidate^2 := by
  rw [show frame t 5 = V (base t 3) (p+1) (-q) from rfl,
      show frame t 44 = V (base t 3) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 2) p q = _ from by rw [down3,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit6_34 (t : ℝ) :
    dist2 (frame t 6) (frame t 34) = candidate^2 := by
  rw [show frame t 6 = V (base t 3) (p+1) q from rfl,
      show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit6_35 (t : ℝ) :
    dist2 (frame t 6) (frame t 35) = candidate^2 := by
  rw [show frame t 6 = V (base t 3) (p+1) q from rfl,
      show frame t 35 = V (base t 3) (2*p) (2*q) from (show V (base t 3) (2*p) (2*q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit6_45 (t : ℝ) :
    dist2 (frame t 6) (frame t 45) = candidate^2 := by
  rw [show frame t 6 = V (base t 3) (p+1) q from rfl,
      show frame t 45 = V (base t 3) p q from (show V (base t 3) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit7_35 (t : ℝ) :
    dist2 (frame t 7) (frame t 35) = candidate^2 := by
  rw [show frame t 7 = V (base t 4) (p+1) (-q) from rfl,
      show frame t 35 = V (base t 4) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 3) (2*p) (2*q) = _ from by rw [down4,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit7_36 (t : ℝ) :
    dist2 (frame t 7) (frame t 36) = candidate^2 := by
  rw [show frame t 7 = V (base t 4) (p+1) (-q) from rfl,
      show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit7_45 (t : ℝ) :
    dist2 (frame t 7) (frame t 45) = candidate^2 := by
  rw [show frame t 7 = V (base t 4) (p+1) (-q) from rfl,
      show frame t 45 = V (base t 4) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 3) p q = _ from by rw [down4,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit8_36 (t : ℝ) :
    dist2 (frame t 8) (frame t 36) = candidate^2 := by
  rw [show frame t 8 = V (base t 4) (p+1) q from rfl,
      show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit8_37 (t : ℝ) :
    dist2 (frame t 8) (frame t 37) = candidate^2 := by
  rw [show frame t 8 = V (base t 4) (p+1) q from rfl,
      show frame t 37 = V (base t 4) (2*p) (2*q) from (show V (base t 4) (2*p) (2*q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit8_46 (t : ℝ) :
    dist2 (frame t 8) (frame t 46) = candidate^2 := by
  rw [show frame t 8 = V (base t 4) (p+1) q from rfl,
      show frame t 46 = V (base t 4) p q from (show V (base t 4) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit9_37 (t : ℝ) :
    dist2 (frame t 9) (frame t 37) = candidate^2 := by
  rw [show frame t 9 = V (base t 5) (p+1) (-q) from rfl,
      show frame t 37 = V (base t 5) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 4) (2*p) (2*q) = _ from by rw [down5,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit9_38 (t : ℝ) :
    dist2 (frame t 9) (frame t 38) = candidate^2 := by
  rw [show frame t 9 = V (base t 5) (p+1) (-q) from rfl,
      show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit9_46 (t : ℝ) :
    dist2 (frame t 9) (frame t 46) = candidate^2 := by
  rw [show frame t 9 = V (base t 5) (p+1) (-q) from rfl,
      show frame t 46 = V (base t 5) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 4) p q = _ from by rw [down5,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit10_38 (t : ℝ) :
    dist2 (frame t 10) (frame t 38) = candidate^2 := by
  rw [show frame t 10 = V (base t 5) (p+1) q from rfl,
      show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit10_39 (t : ℝ) :
    dist2 (frame t 10) (frame t 39) = candidate^2 := by
  rw [show frame t 10 = V (base t 5) (p+1) q from rfl,
      show frame t 39 = V (base t 5) (2*p) (2*q) from (show V (base t 5) (2*p) (2*q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit10_47 (t : ℝ) :
    dist2 (frame t 10) (frame t 47) = candidate^2 := by
  rw [show frame t 10 = V (base t 5) (p+1) q from rfl,
      show frame t 47 = V (base t 5) p q from (show V (base t 5) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit11_39 (t : ℝ) :
    dist2 (frame t 11) (frame t 39) = candidate^2 := by
  rw [show frame t 11 = V (base t 6) (p+1) (-q) from rfl,
      show frame t 39 = V (base t 6) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 5) (2*p) (2*q) = _ from by rw [down6,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit11_40 (t : ℝ) :
    dist2 (frame t 11) (frame t 40) = candidate^2 := by
  rw [show frame t 11 = V (base t 6) (p+1) (-q) from rfl,
      show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit11_47 (t : ℝ) :
    dist2 (frame t 11) (frame t 47) = candidate^2 := by
  rw [show frame t 11 = V (base t 6) (p+1) (-q) from rfl,
      show frame t 47 = V (base t 6) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 5) p q = _ from by rw [down6,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit12_40 (t : ℝ) :
    dist2 (frame t 12) (frame t 40) = candidate^2 := by
  rw [show frame t 12 = V (base t 6) (p+1) q from rfl,
      show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit12_41 (t : ℝ) :
    dist2 (frame t 12) (frame t 41) = candidate^2 := by
  rw [show frame t 12 = V (base t 6) (p+1) q from rfl,
      show frame t 41 = V (base t 6) (2*p) (2*q) from (show V (base t 6) (2*p) (2*q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit12_48 (t : ℝ) :
    dist2 (frame t 12) (frame t 48) = candidate^2 := by
  rw [show frame t 12 = V (base t 6) (p+1) q from rfl,
      show frame t 48 = V (base t 6) p q from (show V (base t 6) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit13_28 (t : ℝ) :
    dist2 (frame t 13) (frame t 28) = candidate^2 := by
  rw [show frame t 13 = V (base t 0) (p+1) (-q) from rfl,
      show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit13_41 (t : ℝ) :
    dist2 (frame t 13) (frame t 41) = candidate^2 := by
  rw [show frame t 13 = V (base t 0) (p+1) (-q) from rfl,
      show frame t 41 = V (base t 0) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 6) (2*p) (2*q) = _ from by rw [retreat,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit13_48 (t : ℝ) :
    dist2 (frame t 13) (frame t 48) = candidate^2 := by
  rw [show frame t 13 = V (base t 0) (p+1) (-q) from rfl,
      show frame t 48 = V (base t 0) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 6) p q = _ from by rw [retreat,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit14_28 (t : ℝ) :
    dist2 (frame t 14) (frame t 28) = candidate^2 := by
  rw [show frame t 14 = V (base t 0) (1+a) 0 from rfl,
      show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit14_42 (t : ℝ) :
    dist2 (frame t 14) (frame t 42) = candidate^2 := by
  rw [show frame t 14 = V (base t 0) (1+a) 0 from rfl,
      show frame t 42 = V (base t 0) p q from (show V (base t 0) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit14_48 (t : ℝ) :
    dist2 (frame t 14) (frame t 48) = candidate^2 := by
  rw [show frame t 14 = V (base t 0) (1+a) 0 from rfl,
      show frame t 48 = V (base t 0) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 6) p q = _ from by rw [retreat,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit15_40 (t : ℝ) :
    dist2 (frame t 15) (frame t 40) = candidate^2 := by
  rw [show frame t 15 = V (base t 6) (1+a) 0 from rfl,
      show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit15_47 (t : ℝ) :
    dist2 (frame t 15) (frame t 47) = candidate^2 := by
  rw [show frame t 15 = V (base t 6) (1+a) 0 from rfl,
      show frame t 47 = V (base t 6) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 5) p q = _ from by rw [down6,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit15_48 (t : ℝ) :
    dist2 (frame t 15) (frame t 48) = candidate^2 := by
  rw [show frame t 15 = V (base t 6) (1+a) 0 from rfl,
      show frame t 48 = V (base t 6) p q from (show V (base t 6) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit16_38 (t : ℝ) :
    dist2 (frame t 16) (frame t 38) = candidate^2 := by
  rw [show frame t 16 = V (base t 5) (1+a) 0 from rfl,
      show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit16_46 (t : ℝ) :
    dist2 (frame t 16) (frame t 46) = candidate^2 := by
  rw [show frame t 16 = V (base t 5) (1+a) 0 from rfl,
      show frame t 46 = V (base t 5) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 4) p q = _ from by rw [down5,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit16_47 (t : ℝ) :
    dist2 (frame t 16) (frame t 47) = candidate^2 := by
  rw [show frame t 16 = V (base t 5) (1+a) 0 from rfl,
      show frame t 47 = V (base t 5) p q from (show V (base t 5) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit17_36 (t : ℝ) :
    dist2 (frame t 17) (frame t 36) = candidate^2 := by
  rw [show frame t 17 = V (base t 4) (1+a) 0 from rfl,
      show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit17_45 (t : ℝ) :
    dist2 (frame t 17) (frame t 45) = candidate^2 := by
  rw [show frame t 17 = V (base t 4) (1+a) 0 from rfl,
      show frame t 45 = V (base t 4) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 3) p q = _ from by rw [down4,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit17_46 (t : ℝ) :
    dist2 (frame t 17) (frame t 46) = candidate^2 := by
  rw [show frame t 17 = V (base t 4) (1+a) 0 from rfl,
      show frame t 46 = V (base t 4) p q from (show V (base t 4) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit18_34 (t : ℝ) :
    dist2 (frame t 18) (frame t 34) = candidate^2 := by
  rw [show frame t 18 = V (base t 3) (1+a) 0 from rfl,
      show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit18_44 (t : ℝ) :
    dist2 (frame t 18) (frame t 44) = candidate^2 := by
  rw [show frame t 18 = V (base t 3) (1+a) 0 from rfl,
      show frame t 44 = V (base t 3) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 2) p q = _ from by rw [down3,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit18_45 (t : ℝ) :
    dist2 (frame t 18) (frame t 45) = candidate^2 := by
  rw [show frame t 18 = V (base t 3) (1+a) 0 from rfl,
      show frame t 45 = V (base t 3) p q from (show V (base t 3) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit19_32 (t : ℝ) :
    dist2 (frame t 19) (frame t 32) = candidate^2 := by
  rw [show frame t 19 = V (base t 2) (1+a) 0 from rfl,
      show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit19_43 (t : ℝ) :
    dist2 (frame t 19) (frame t 43) = candidate^2 := by
  rw [show frame t 19 = V (base t 2) (1+a) 0 from rfl,
      show frame t 43 = V (base t 2) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 1) p q = _ from by rw [down2,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit19_44 (t : ℝ) :
    dist2 (frame t 19) (frame t 44) = candidate^2 := by
  rw [show frame t 19 = V (base t 2) (1+a) 0 from rfl,
      show frame t 44 = V (base t 2) p q from (show V (base t 2) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit20_30 (t : ℝ) :
    dist2 (frame t 20) (frame t 30) = candidate^2 := by
  rw [show frame t 20 = V (base t 1) (1+a) 0 from rfl,
      show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit20_42 (t : ℝ) :
    dist2 (frame t 20) (frame t 42) = candidate^2 := by
  rw [show frame t 20 = V (base t 1) (1+a) 0 from rfl,
      show frame t 42 = V (base t 1) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 0) p q = _ from by rw [down1,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit20_43 (t : ℝ) :
    dist2 (frame t 20) (frame t 43) = candidate^2 := by
  rw [show frame t 20 = V (base t 1) (1+a) 0 from rfl,
      show frame t 43 = V (base t 1) p q from (show V (base t 1) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit21_42 (t : ℝ) :
    dist2 (frame t 21) (frame t 42) = candidate^2 := by
  rw [show frame t 21 = V (base t 1) 1 0 from rfl,
      show frame t 42 = V (base t 1) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 0) p q = _ from by rw [down1,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit21_43 (t : ℝ) :
    dist2 (frame t 21) (frame t 43) = candidate^2 := by
  rw [show frame t 21 = V (base t 1) 1 0 from rfl,
      show frame t 43 = V (base t 1) p q from (show V (base t 1) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit21_49 (t : ℝ) :
    dist2 (frame t 21) (frame t 49) = candidate^2 := by
  rw [show frame t 21 = V (base t 1) 1 0 from rfl,
      show frame t 49 = V (base t 1) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit22_43 (t : ℝ) :
    dist2 (frame t 22) (frame t 43) = candidate^2 := by
  rw [show frame t 22 = V (base t 2) 1 0 from rfl,
      show frame t 43 = V (base t 2) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 1) p q = _ from by rw [down2,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit22_44 (t : ℝ) :
    dist2 (frame t 22) (frame t 44) = candidate^2 := by
  rw [show frame t 22 = V (base t 2) 1 0 from rfl,
      show frame t 44 = V (base t 2) p q from (show V (base t 2) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit22_49 (t : ℝ) :
    dist2 (frame t 22) (frame t 49) = candidate^2 := by
  rw [show frame t 22 = V (base t 2) 1 0 from rfl,
      show frame t 49 = V (base t 2) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit23_44 (t : ℝ) :
    dist2 (frame t 23) (frame t 44) = candidate^2 := by
  rw [show frame t 23 = V (base t 3) 1 0 from rfl,
      show frame t 44 = V (base t 3) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 2) p q = _ from by rw [down3,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit23_45 (t : ℝ) :
    dist2 (frame t 23) (frame t 45) = candidate^2 := by
  rw [show frame t 23 = V (base t 3) 1 0 from rfl,
      show frame t 45 = V (base t 3) p q from (show V (base t 3) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit23_49 (t : ℝ) :
    dist2 (frame t 23) (frame t 49) = candidate^2 := by
  rw [show frame t 23 = V (base t 3) 1 0 from rfl,
      show frame t 49 = V (base t 3) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit24_45 (t : ℝ) :
    dist2 (frame t 24) (frame t 45) = candidate^2 := by
  rw [show frame t 24 = V (base t 4) 1 0 from rfl,
      show frame t 45 = V (base t 4) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 3) p q = _ from by rw [down4,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit24_46 (t : ℝ) :
    dist2 (frame t 24) (frame t 46) = candidate^2 := by
  rw [show frame t 24 = V (base t 4) 1 0 from rfl,
      show frame t 46 = V (base t 4) p q from (show V (base t 4) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit24_49 (t : ℝ) :
    dist2 (frame t 24) (frame t 49) = candidate^2 := by
  rw [show frame t 24 = V (base t 4) 1 0 from rfl,
      show frame t 49 = V (base t 4) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit25_42 (t : ℝ) :
    dist2 (frame t 25) (frame t 42) = candidate^2 := by
  rw [show frame t 25 = V (base t 0) 1 0 from rfl,
      show frame t 42 = V (base t 0) p q from (show V (base t 0) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit25_48 (t : ℝ) :
    dist2 (frame t 25) (frame t 48) = candidate^2 := by
  rw [show frame t 25 = V (base t 0) 1 0 from rfl,
      show frame t 48 = V (base t 0) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 6) p q = _ from by rw [retreat,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit25_49 (t : ℝ) :
    dist2 (frame t 25) (frame t 49) = candidate^2 := by
  rw [show frame t 25 = V (base t 0) 1 0 from rfl,
      show frame t 49 = V (base t 0) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit26_47 (t : ℝ) :
    dist2 (frame t 26) (frame t 47) = candidate^2 := by
  rw [show frame t 26 = V (base t 6) 1 0 from rfl,
      show frame t 47 = V (base t 6) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 5) p q = _ from by rw [down6,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit26_48 (t : ℝ) :
    dist2 (frame t 26) (frame t 48) = candidate^2 := by
  rw [show frame t 26 = V (base t 6) 1 0 from rfl,
      show frame t 48 = V (base t 6) p q from (show V (base t 6) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit26_49 (t : ℝ) :
    dist2 (frame t 26) (frame t 49) = candidate^2 := by
  rw [show frame t 26 = V (base t 6) 1 0 from rfl,
      show frame t 49 = V (base t 6) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit27_46 (t : ℝ) :
    dist2 (frame t 27) (frame t 46) = candidate^2 := by
  rw [show frame t 27 = V (base t 5) 1 0 from rfl,
      show frame t 46 = V (base t 5) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 4) p q = _ from by rw [down5,backV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit27_47 (t : ℝ) :
    dist2 (frame t 27) (frame t 47) = candidate^2 := by
  rw [show frame t 27 = V (base t 5) 1 0 from rfl,
      show frame t 47 = V (base t 5) p q from (show V (base t 5) p q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit27_49 (t : ℝ) :
    dist2 (frame t 27) (frame t 49) = candidate^2 := by
  rw [show frame t 27 = V (base t 5) 1 0 from rfl,
      show frame t 49 = V (base t 5) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit28_50 (t : ℝ) :
    dist2 (frame t 28) (frame t 50) = candidate^2 := by
  rw [show frame t 28 = V (base t 0) (2*p) 0 from rfl,
      show frame t 50 = V (base t 0) X (-q) from (show V (base t 0) X (-q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit28_51 (t : ℝ) :
    dist2 (frame t 28) (frame t 51) = candidate^2 := by
  rw [show frame t 28 = V (base t 0) (2*p) 0 from rfl,
      show frame t 51 = V (base t 0) X q from (show V (base t 0) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit29_51 (t : ℝ) :
    dist2 (frame t 29) (frame t 51) = candidate^2 := by
  rw [show frame t 29 = V (base t 0) (2*p) (2*q) from rfl,
      show frame t 51 = V (base t 0) X q from (show V (base t 0) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit29_52 (t : ℝ) :
    dist2 (frame t 29) (frame t 52) = candidate^2 := by
  rw [show frame t 29 = V (base t 0) (2*p) (2*q) from rfl,
      show frame t 52 = V (base t 0) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 1) X (-q) = _ from by rw [up0,shiftV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit30_52 (t : ℝ) :
    dist2 (frame t 30) (frame t 52) = candidate^2 := by
  rw [show frame t 30 = V (base t 1) (2*p) 0 from rfl,
      show frame t 52 = V (base t 1) X (-q) from (show V (base t 1) X (-q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit30_53 (t : ℝ) :
    dist2 (frame t 30) (frame t 53) = candidate^2 := by
  rw [show frame t 30 = V (base t 1) (2*p) 0 from rfl,
      show frame t 53 = V (base t 1) X q from (show V (base t 1) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit31_53 (t : ℝ) :
    dist2 (frame t 31) (frame t 53) = candidate^2 := by
  rw [show frame t 31 = V (base t 1) (2*p) (2*q) from rfl,
      show frame t 53 = V (base t 1) X q from (show V (base t 1) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit31_54 (t : ℝ) :
    dist2 (frame t 31) (frame t 54) = candidate^2 := by
  rw [show frame t 31 = V (base t 1) (2*p) (2*q) from rfl,
      show frame t 54 = V (base t 1) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 2) X (-q) = _ from by rw [up1,shiftV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit32_54 (t : ℝ) :
    dist2 (frame t 32) (frame t 54) = candidate^2 := by
  rw [show frame t 32 = V (base t 2) (2*p) 0 from rfl,
      show frame t 54 = V (base t 2) X (-q) from (show V (base t 2) X (-q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit32_55 (t : ℝ) :
    dist2 (frame t 32) (frame t 55) = candidate^2 := by
  rw [show frame t 32 = V (base t 2) (2*p) 0 from rfl,
      show frame t 55 = V (base t 2) X q from (show V (base t 2) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit33_55 (t : ℝ) :
    dist2 (frame t 33) (frame t 55) = candidate^2 := by
  rw [show frame t 33 = V (base t 2) (2*p) (2*q) from rfl,
      show frame t 55 = V (base t 2) X q from (show V (base t 2) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit33_56 (t : ℝ) :
    dist2 (frame t 33) (frame t 56) = candidate^2 := by
  rw [show frame t 33 = V (base t 2) (2*p) (2*q) from rfl,
      show frame t 56 = V (base t 2) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 3) X (-q) = _ from by rw [up2,shiftV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit34_56 (t : ℝ) :
    dist2 (frame t 34) (frame t 56) = candidate^2 := by
  rw [show frame t 34 = V (base t 3) (2*p) 0 from rfl,
      show frame t 56 = V (base t 3) X (-q) from (show V (base t 3) X (-q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit34_57 (t : ℝ) :
    dist2 (frame t 34) (frame t 57) = candidate^2 := by
  rw [show frame t 34 = V (base t 3) (2*p) 0 from rfl,
      show frame t 57 = V (base t 3) X q from (show V (base t 3) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit35_57 (t : ℝ) :
    dist2 (frame t 35) (frame t 57) = candidate^2 := by
  rw [show frame t 35 = V (base t 3) (2*p) (2*q) from rfl,
      show frame t 57 = V (base t 3) X q from (show V (base t 3) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit35_58 (t : ℝ) :
    dist2 (frame t 35) (frame t 58) = candidate^2 := by
  rw [show frame t 35 = V (base t 3) (2*p) (2*q) from rfl,
      show frame t 58 = V (base t 3) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 4) X (-q) = _ from by rw [up3,shiftV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit36_58 (t : ℝ) :
    dist2 (frame t 36) (frame t 58) = candidate^2 := by
  rw [show frame t 36 = V (base t 4) (2*p) 0 from rfl,
      show frame t 58 = V (base t 4) X (-q) from (show V (base t 4) X (-q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit36_59 (t : ℝ) :
    dist2 (frame t 36) (frame t 59) = candidate^2 := by
  rw [show frame t 36 = V (base t 4) (2*p) 0 from rfl,
      show frame t 59 = V (base t 4) X q from (show V (base t 4) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit37_59 (t : ℝ) :
    dist2 (frame t 37) (frame t 59) = candidate^2 := by
  rw [show frame t 37 = V (base t 4) (2*p) (2*q) from rfl,
      show frame t 59 = V (base t 4) X q from (show V (base t 4) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit37_60 (t : ℝ) :
    dist2 (frame t 37) (frame t 60) = candidate^2 := by
  rw [show frame t 37 = V (base t 4) (2*p) (2*q) from rfl,
      show frame t 60 = V (base t 4) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 5) X (-q) = _ from by rw [up4,shiftV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit38_60 (t : ℝ) :
    dist2 (frame t 38) (frame t 60) = candidate^2 := by
  rw [show frame t 38 = V (base t 5) (2*p) 0 from rfl,
      show frame t 60 = V (base t 5) X (-q) from (show V (base t 5) X (-q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit38_61 (t : ℝ) :
    dist2 (frame t 38) (frame t 61) = candidate^2 := by
  rw [show frame t 38 = V (base t 5) (2*p) 0 from rfl,
      show frame t 61 = V (base t 5) X q from (show V (base t 5) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit39_61 (t : ℝ) :
    dist2 (frame t 39) (frame t 61) = candidate^2 := by
  rw [show frame t 39 = V (base t 5) (2*p) (2*q) from rfl,
      show frame t 61 = V (base t 5) X q from (show V (base t 5) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit39_62 (t : ℝ) :
    dist2 (frame t 39) (frame t 62) = candidate^2 := by
  rw [show frame t 39 = V (base t 5) (2*p) (2*q) from rfl,
      show frame t 62 = V (base t 5) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 6) X (-q) = _ from by rw [up5,shiftV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit40_62 (t : ℝ) :
    dist2 (frame t 40) (frame t 62) = candidate^2 := by
  rw [show frame t 40 = V (base t 6) (2*p) 0 from rfl,
      show frame t 62 = V (base t 6) X (-q) from (show V (base t 6) X (-q) = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit40_63 (t : ℝ) :
    dist2 (frame t 40) (frame t 63) = candidate^2 := by
  rw [show frame t 40 = V (base t 6) (2*p) 0 from rfl,
      show frame t 63 = V (base t 6) X q from (show V (base t 6) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit41_50 (t : ℝ) :
    dist2 (frame t 41) (frame t 50) = candidate^2 := by
  rw [show frame t 41 = V (base t 6) (2*p) (2*q) from rfl,
      show frame t 50 = V (base t 6) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 0) X (-q) = _ from by rw [advance,shiftV])]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
theorem unit41_63 (t : ℝ) :
    dist2 (frame t 41) (frame t 63) = candidate^2 := by
  rw [show frame t 41 = V (base t 6) (2*p) (2*q) from rfl,
      show frame t 63 = V (base t 6) X q from (show V (base t 6) X q = _ from rfl)]
  apply unitV
  try simp only [X,p]
  have l := cubic
  have m := qsq
  grind
end
end DiskCover.TwentyTwo.Stress
