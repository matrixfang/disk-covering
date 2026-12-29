import Coords23

namespace Cover23
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {x : Z}

theorem inside0 (h : Root x) : (x 112, x 113) ∈ D := by
  change (x 112)^2+(x 113)^2 ≤ (1:ℝ)
  have a := near_sq (bound112 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound113 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside1 (h : Root x) : (x 114, x 115) ∈ D := by
  change (x 114)^2+(x 115)^2 ≤ (1:ℝ)
  have a := near_sq (bound114 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound115 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside2 (h : Root x) : (x 116, x 117) ∈ D := by
  change (x 116)^2+(x 117)^2 ≤ (1:ℝ)
  have a := near_sq (bound116 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound117 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside3 (h : Root x) : (x 118, x 119) ∈ D := by
  change (x 118)^2+(x 119)^2 ≤ (1:ℝ)
  have a := near_sq (bound118 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound119 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside4 (h : Root x) : (x 110, x 111) ∈ D := by
  change (x 110)^2+(x 111)^2 ≤ (1:ℝ)
  have a := near_sq (bound110 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound111 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside5 (h : Root x) : (x 108, x 109) ∈ D := by
  change (x 108)^2+(x 109)^2 ≤ (1:ℝ)
  have a := near_sq (bound108 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound109 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside6 (h : Root x) : (x 106, x 107) ∈ D := by
  change (x 106)^2+(x 107)^2 ≤ (1:ℝ)
  have a := near_sq (bound106 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound107 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside7 (h : Root x) : (x 88, x 89) ∈ D := by
  change (x 88)^2+(x 89)^2 ≤ (1:ℝ)
  have a := near_sq (bound88 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound89 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside8 (h : Root x) : (x 94, x 95) ∈ D := by
  change (x 94)^2+(x 95)^2 ≤ (1:ℝ)
  have a := near_sq (bound94 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound95 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside9 (h : Root x) : (x 100, x 101) ∈ D := by
  change (x 100)^2+(x 101)^2 ≤ (1:ℝ)
  have a := near_sq (bound100 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound101 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside10 (h : Root x) : (x 82, x 83) ∈ D := by
  change (x 82)^2+(x 83)^2 ≤ (1:ℝ)
  have a := near_sq (bound82 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound83 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside11 (h : Root x) : (x 104, x 105) ∈ D := by
  change (x 104)^2+(x 105)^2 ≤ (1:ℝ)
  have a := near_sq (bound104 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound105 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside12 (h : Root x) : (x 78, x 79) ∈ D := by
  change (x 78)^2+(x 79)^2 ≤ (1:ℝ)
  have a := near_sq (bound78 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound79 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside13 (h : Root x) : (x 74, x 75) ∈ D := by
  change (x 74)^2+(x 75)^2 ≤ (1:ℝ)
  have a := near_sq (bound74 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound75 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside14 (h : Root x) : ((6735143/10000000), (-990201/10000000)) ∈ D := by
  change ((6735143/10000000))^2+((-990201/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((6735143/10000000):ℝ) - (6735143)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-990201/10000000):ℝ) - (-990201)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack14_0 (h : Root x) : d ((6735143/10000000), (-990201/10000000)) (x 0, x 1) ≤ x 120 := by
  have a := near_sq (by norm_num : |((6735143/10000000):ℝ) - (6735143)/10000000| ≤ 2/10000000) (bound0 h)
  have b := near_sq (by norm_num : |((-990201/10000000):ℝ) - (-990201)/10000000| ≤ 2/10000000) (bound1 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack14_14 (h : Root x) : d ((6735143/10000000), (-990201/10000000)) (x 28, x 29) ≤ x 120 := by
  have a := near_sq (by norm_num : |((6735143/10000000):ℝ) - (6735143)/10000000| ≤ 2/10000000) (bound28 h)
  have b := near_sq (by norm_num : |((-990201/10000000):ℝ) - (-990201)/10000000| ≤ 2/10000000) (bound29 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack14_21 (h : Root x) : d ((6735143/10000000), (-990201/10000000)) (x 42, x 43) ≤ x 120 := by
  have a := near_sq (by norm_num : |((6735143/10000000):ℝ) - (6735143)/10000000| ≤ 2/10000000) (bound42 h)
  have b := near_sq (by norm_num : |((-990201/10000000):ℝ) - (-990201)/10000000| ≤ 2/10000000) (bound43 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside15 (h : Root x) : (x 102, x 103) ∈ D := by
  change (x 102)^2+(x 103)^2 ≤ (1:ℝ)
  have a := near_sq (bound102 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound103 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside16 (h : Root x) : ((3944133/10000000), (-5612799/10000000)) ∈ D := by
  change ((3944133/10000000))^2+((-5612799/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((3944133/10000000):ℝ) - (3944133)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-5612799/10000000):ℝ) - (-5612799)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack16_12 (h : Root x) : d ((3944133/10000000), (-5612799/10000000)) (x 24, x 25) ≤ x 120 := by
  have a := near_sq (by norm_num : |((3944133/10000000):ℝ) - (3944133)/10000000| ≤ 2/10000000) (bound24 h)
  have b := near_sq (by norm_num : |((-5612799/10000000):ℝ) - (-5612799)/10000000| ≤ 2/10000000) (bound25 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack16_13 (h : Root x) : d ((3944133/10000000), (-5612799/10000000)) (x 26, x 27) ≤ x 120 := by
  have a := near_sq (by norm_num : |((3944133/10000000):ℝ) - (3944133)/10000000| ≤ 2/10000000) (bound26 h)
  have b := near_sq (by norm_num : |((-5612799/10000000):ℝ) - (-5612799)/10000000| ≤ 2/10000000) (bound27 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack16_20 (h : Root x) : d ((3944133/10000000), (-5612799/10000000)) (x 40, x 41) ≤ x 120 := by
  have a := near_sq (by norm_num : |((3944133/10000000):ℝ) - (3944133)/10000000| ≤ 2/10000000) (bound40 h)
  have b := near_sq (by norm_num : |((-5612799/10000000):ℝ) - (-5612799)/10000000| ≤ 2/10000000) (bound41 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside17 (h : Root x) : (x 98, x 99) ∈ D := by
  change (x 98)^2+(x 99)^2 ≤ (1:ℝ)
  have a := near_sq (bound98 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound99 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside18 (h : Root x) : (x 96, x 97) ∈ D := by
  change (x 96)^2+(x 97)^2 ≤ (1:ℝ)
  have a := near_sq (bound96 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound97 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside19 (h : Root x) : (x 92, x 93) ∈ D := by
  change (x 92)^2+(x 93)^2 ≤ (1:ℝ)
  have a := near_sq (bound92 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound93 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside20 (h : Root x) : (x 90, x 91) ∈ D := by
  change (x 90)^2+(x 91)^2 ≤ (1:ℝ)
  have a := near_sq (bound90 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound91 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside21 (h : Root x) : (x 86, x 87) ∈ D := by
  change (x 86)^2+(x 87)^2 ≤ (1:ℝ)
  have a := near_sq (bound86 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound87 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside22 (h : Root x) : (x 84, x 85) ∈ D := by
  change (x 84)^2+(x 85)^2 ≤ (1:ℝ)
  have a := near_sq (bound84 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound85 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside23 (h : Root x) : ((-5065704/10000000), (4625834/10000000)) ∈ D := by
  change ((-5065704/10000000))^2+((4625834/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-5065704/10000000):ℝ) - (-5065704)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((4625834/10000000):ℝ) - (4625834)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack23_5 (h : Root x) : d ((-5065704/10000000), (4625834/10000000)) (x 10, x 11) ≤ x 120 := by
  have a := near_sq (by norm_num : |((-5065704/10000000):ℝ) - (-5065704)/10000000| ≤ 2/10000000) (bound10 h)
  have b := near_sq (by norm_num : |((4625834/10000000):ℝ) - (4625834)/10000000| ≤ 2/10000000) (bound11 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack23_6 (h : Root x) : d ((-5065704/10000000), (4625834/10000000)) (x 12, x 13) ≤ x 120 := by
  have a := near_sq (by norm_num : |((-5065704/10000000):ℝ) - (-5065704)/10000000| ≤ 2/10000000) (bound12 h)
  have b := near_sq (by norm_num : |((4625834/10000000):ℝ) - (4625834)/10000000| ≤ 2/10000000) (bound13 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack23_17 (h : Root x) : d ((-5065704/10000000), (4625834/10000000)) (x 34, x 35) ≤ x 120 := by
  have a := near_sq (by norm_num : |((-5065704/10000000):ℝ) - (-5065704)/10000000| ≤ 2/10000000) (bound34 h)
  have b := near_sq (by norm_num : |((4625834/10000000):ℝ) - (4625834)/10000000| ≤ 2/10000000) (bound35 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside24 (h : Root x) : (x 80, x 81) ∈ D := by
  change (x 80)^2+(x 81)^2 ≤ (1:ℝ)
  have a := near_sq (bound80 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound81 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside25 (h : Root x) : ((-125728/10000000), (6806382/10000000)) ∈ D := by
  change ((-125728/10000000))^2+((6806382/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-125728/10000000):ℝ) - (-125728)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((6806382/10000000):ℝ) - (6806382)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack25_3 (h : Root x) : d ((-125728/10000000), (6806382/10000000)) (x 6, x 7) ≤ x 120 := by
  have a := near_sq (by norm_num : |((-125728/10000000):ℝ) - (-125728)/10000000| ≤ 2/10000000) (bound6 h)
  have b := near_sq (by norm_num : |((6806382/10000000):ℝ) - (6806382)/10000000| ≤ 2/10000000) (bound7 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack25_4 (h : Root x) : d ((-125728/10000000), (6806382/10000000)) (x 8, x 9) ≤ x 120 := by
  have a := near_sq (by norm_num : |((-125728/10000000):ℝ) - (-125728)/10000000| ≤ 2/10000000) (bound8 h)
  have b := near_sq (by norm_num : |((6806382/10000000):ℝ) - (6806382)/10000000| ≤ 2/10000000) (bound9 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack25_16 (h : Root x) : d ((-125728/10000000), (6806382/10000000)) (x 32, x 33) ≤ x 120 := by
  have a := near_sq (by norm_num : |((-125728/10000000):ℝ) - (-125728)/10000000| ≤ 2/10000000) (bound32 h)
  have b := near_sq (by norm_num : |((6806382/10000000):ℝ) - (6806382)/10000000| ≤ 2/10000000) (bound33 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside26 (h : Root x) : ((3220676/10000000), (5364462/10000000)) ∈ D := by
  change ((3220676/10000000))^2+((5364462/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((3220676/10000000):ℝ) - (3220676)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((5364462/10000000):ℝ) - (5364462)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack26_2 (h : Root x) : d ((3220676/10000000), (5364462/10000000)) (x 4, x 5) ≤ x 120 := by
  have a := near_sq (by norm_num : |((3220676/10000000):ℝ) - (3220676)/10000000| ≤ 2/10000000) (bound4 h)
  have b := near_sq (by norm_num : |((5364462/10000000):ℝ) - (5364462)/10000000| ≤ 2/10000000) (bound5 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack26_3 (h : Root x) : d ((3220676/10000000), (5364462/10000000)) (x 6, x 7) ≤ x 120 := by
  have a := near_sq (by norm_num : |((3220676/10000000):ℝ) - (3220676)/10000000| ≤ 2/10000000) (bound6 h)
  have b := near_sq (by norm_num : |((5364462/10000000):ℝ) - (5364462)/10000000| ≤ 2/10000000) (bound7 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack26_15 (h : Root x) : d ((3220676/10000000), (5364462/10000000)) (x 30, x 31) ≤ x 120 := by
  have a := near_sq (by norm_num : |((3220676/10000000):ℝ) - (3220676)/10000000| ≤ 2/10000000) (bound30 h)
  have b := near_sq (by norm_num : |((5364462/10000000):ℝ) - (5364462)/10000000| ≤ 2/10000000) (bound31 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside27 (h : Root x) : (x 76, x 77) ∈ D := by
  change (x 76)^2+(x 77)^2 ≤ (1:ℝ)
  have a := near_sq (bound76 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound77 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside28 (h : Root x) : ((5730454/10000000), (2512391/10000000)) ∈ D := by
  change ((5730454/10000000))^2+((2512391/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((5730454/10000000):ℝ) - (5730454)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((2512391/10000000):ℝ) - (2512391)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack28_0 (h : Root x) : d ((5730454/10000000), (2512391/10000000)) (x 0, x 1) ≤ x 120 := by
  have a := near_sq (by norm_num : |((5730454/10000000):ℝ) - (5730454)/10000000| ≤ 2/10000000) (bound0 h)
  have b := near_sq (by norm_num : |((2512391/10000000):ℝ) - (2512391)/10000000| ≤ 2/10000000) (bound1 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack28_1 (h : Root x) : d ((5730454/10000000), (2512391/10000000)) (x 2, x 3) ≤ x 120 := by
  have a := near_sq (by norm_num : |((5730454/10000000):ℝ) - (5730454)/10000000| ≤ 2/10000000) (bound2 h)
  have b := near_sq (by norm_num : |((2512391/10000000):ℝ) - (2512391)/10000000| ≤ 2/10000000) (bound3 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack28_15 (h : Root x) : d ((5730454/10000000), (2512391/10000000)) (x 30, x 31) ≤ x 120 := by
  have a := near_sq (by norm_num : |((5730454/10000000):ℝ) - (5730454)/10000000| ≤ 2/10000000) (bound30 h)
  have b := near_sq (by norm_num : |((2512391/10000000):ℝ) - (2512391)/10000000| ≤ 2/10000000) (bound31 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
end
end Cover23
