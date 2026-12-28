import DiskCovering.N22.Lower.Frame22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false
private theorem rod0 (s : ℝ) : dist2 (V s (p+1) q) (V s (2*p) 0) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod1 (s : ℝ) : dist2 (V s (p+1) q) (V s (2*p) (2*q)) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod2 (s : ℝ) : dist2 (V s (p+1) q) (V s p q) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod3 (s : ℝ) : dist2 (V s (p+1) (-q)) (V s ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2))) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod4 (s : ℝ) : dist2 (V s (p+1) (-q)) (V s (2*p) 0) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod5 (s : ℝ) : dist2 (V s (p+1) (-q)) (V s (p*(a/2)+q*q) (-p*q+q*(a/2))) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod6 (s : ℝ) : dist2 (V s (1+a) 0) (V s (2*p) 0) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod7 (s : ℝ) : dist2 (V s (1+a) 0) (V s p q) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod8 (s : ℝ) : dist2 (V s (1+a) 0) (V s (p*(a/2)+q*q) (-p*q+q*(a/2))) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod9 (s : ℝ) : dist2 (V s 1 0) (V s (p*(a/2)+q*q) (-p*q+q*(a/2))) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod10 (s : ℝ) : dist2 (V s 1 0) (V s p q) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod11 (s : ℝ) : dist2 (V s 1 0) (V s 0 0) = candidate^2 := by
  apply unitV
  have l := cubic
  have m := qsq
  grind
private theorem rod12 (s : ℝ) : dist2 (V s (2*p) 0) (V s X (-q)) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod13 (s : ℝ) : dist2 (V s (2*p) 0) (V s X q) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod14 (s : ℝ) : dist2 (V s (2*p) (2*q)) (V s X q) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind
private theorem rod15 (s : ℝ) : dist2 (V s (2*p) (2*q)) (V s (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2))) = candidate^2 := by
  apply unitV
  simp only [X,p]
  have l := cubic
  have m := qsq
  grind

local macro "rodEq " nm:ident i:num j:num r:ident : command =>
  `(theorem $nm (t : ℝ) : dist2 (frame t $i) (frame t $j) = candidate^2 := by
      apply $r)
local macro "rodEq " nm:ident i:num j:num r:ident " via " a:ident b:ident : command =>
  `(theorem $nm (t : ℝ) : dist2 (frame t $i) (frame t $j) = candidate^2 := by
      simp only [frame]
      rw [($a),($b)]
      apply $r)
local macro "rodEq " nm:ident i:num j:num r:ident " hub" : command =>
  `(theorem $nm (t : ℝ) : dist2 (frame t $i) (frame t $j) = candidate^2 := by
      simp only [frame,zeroV]
      have k := $r
      simp only [zeroV] at k
      apply k)

rodEq unit0_28 0 28 rod0
rodEq unit0_29 0 29 rod1
rodEq unit0_42 0 42 rod2
rodEq unit1_29 1 29 rod3 via down1 backV
rodEq unit1_30 1 30 rod4
rodEq unit1_42 1 42 rod5 via down1 backV
rodEq unit2_30 2 30 rod0
rodEq unit2_31 2 31 rod1
rodEq unit2_43 2 43 rod2
rodEq unit3_31 3 31 rod3 via down2 backV
rodEq unit3_32 3 32 rod4
rodEq unit3_43 3 43 rod5 via down2 backV
rodEq unit4_32 4 32 rod0
rodEq unit4_33 4 33 rod1
rodEq unit4_44 4 44 rod2
rodEq unit5_33 5 33 rod3 via down3 backV
rodEq unit5_34 5 34 rod4
rodEq unit5_44 5 44 rod5 via down3 backV
rodEq unit6_34 6 34 rod0
rodEq unit6_35 6 35 rod1
rodEq unit6_45 6 45 rod2
rodEq unit7_35 7 35 rod3 via down4 backV
rodEq unit7_36 7 36 rod4
rodEq unit7_45 7 45 rod5 via down4 backV
rodEq unit8_36 8 36 rod0
rodEq unit8_37 8 37 rod1
rodEq unit8_46 8 46 rod2
rodEq unit9_37 9 37 rod3 via down5 backV
rodEq unit9_38 9 38 rod4
rodEq unit9_46 9 46 rod5 via down5 backV
rodEq unit10_38 10 38 rod0
rodEq unit10_39 10 39 rod1
rodEq unit10_47 10 47 rod2
rodEq unit11_39 11 39 rod3 via down6 backV
rodEq unit11_40 11 40 rod4
rodEq unit11_47 11 47 rod5 via down6 backV
rodEq unit12_40 12 40 rod0
rodEq unit12_41 12 41 rod1
rodEq unit12_48 12 48 rod2
rodEq unit13_28 13 28 rod4
rodEq unit13_41 13 41 rod3 via retreat backV
rodEq unit13_48 13 48 rod5 via retreat backV
rodEq unit14_28 14 28 rod6
rodEq unit14_42 14 42 rod7
rodEq unit14_48 14 48 rod8 via retreat backV
rodEq unit15_40 15 40 rod6
rodEq unit15_47 15 47 rod8 via down6 backV
rodEq unit15_48 15 48 rod7
rodEq unit16_38 16 38 rod6
rodEq unit16_46 16 46 rod8 via down5 backV
rodEq unit16_47 16 47 rod7
rodEq unit17_36 17 36 rod6
rodEq unit17_45 17 45 rod8 via down4 backV
rodEq unit17_46 17 46 rod7
rodEq unit18_34 18 34 rod6
rodEq unit18_44 18 44 rod8 via down3 backV
rodEq unit18_45 18 45 rod7
rodEq unit19_32 19 32 rod6
rodEq unit19_43 19 43 rod8 via down2 backV
rodEq unit19_44 19 44 rod7
rodEq unit20_30 20 30 rod6
rodEq unit20_42 20 42 rod8 via down1 backV
rodEq unit20_43 20 43 rod7
rodEq unit21_42 21 42 rod9 via down1 backV
rodEq unit21_43 21 43 rod10
rodEq unit21_49 21 49 rod11 hub
rodEq unit22_43 22 43 rod9 via down2 backV
rodEq unit22_44 22 44 rod10
rodEq unit22_49 22 49 rod11 hub
rodEq unit23_44 23 44 rod9 via down3 backV
rodEq unit23_45 23 45 rod10
rodEq unit23_49 23 49 rod11 hub
rodEq unit24_45 24 45 rod9 via down4 backV
rodEq unit24_46 24 46 rod10
rodEq unit24_49 24 49 rod11 hub
rodEq unit25_42 25 42 rod10
rodEq unit25_48 25 48 rod9 via retreat backV
rodEq unit25_49 25 49 rod11 hub
rodEq unit26_47 26 47 rod9 via down6 backV
rodEq unit26_48 26 48 rod10
rodEq unit26_49 26 49 rod11 hub
rodEq unit27_46 27 46 rod9 via down5 backV
rodEq unit27_47 27 47 rod10
rodEq unit27_49 27 49 rod11 hub
rodEq unit28_50 28 50 rod12
rodEq unit28_51 28 51 rod13
rodEq unit29_51 29 51 rod14
rodEq unit29_52 29 52 rod15 via up0 shiftV
rodEq unit30_52 30 52 rod12
rodEq unit30_53 30 53 rod13
rodEq unit31_53 31 53 rod14
rodEq unit31_54 31 54 rod15 via up1 shiftV
rodEq unit32_54 32 54 rod12
rodEq unit32_55 32 55 rod13
rodEq unit33_55 33 55 rod14
rodEq unit33_56 33 56 rod15 via up2 shiftV
rodEq unit34_56 34 56 rod12
rodEq unit34_57 34 57 rod13
rodEq unit35_57 35 57 rod14
rodEq unit35_58 35 58 rod15 via up3 shiftV
rodEq unit36_58 36 58 rod12
rodEq unit36_59 36 59 rod13
rodEq unit37_59 37 59 rod14
rodEq unit37_60 37 60 rod15 via up4 shiftV
rodEq unit38_60 38 60 rod12
rodEq unit38_61 38 61 rod13
rodEq unit39_61 39 61 rod14
rodEq unit39_62 39 62 rod15 via up5 shiftV
rodEq unit40_62 40 62 rod12
rodEq unit40_63 40 63 rod13
rodEq unit41_50 41 50 rod15 via advance shiftV
rodEq unit41_63 41 63 rod14
end
end DiskCover.TwentyTwo.Stress
