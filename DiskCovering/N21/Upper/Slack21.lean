import DiskCovering.N21.Exact.Coords21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {x : Z}

theorem inside0 (h : Root x) : (x 64, x 65) ∈ D := by
  change (x 64)^2+(x 65)^2 ≤ (1:ℝ)
  have a := near_sq (bound64 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound65 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside1 (h : Root x) : ((6884318/10000000), (0/10000000)) ∈ D := by
  change ((6884318/10000000))^2+((0/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((6884318/10000000):ℝ) - (6884318)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack1_0 (h : Root x) : d ((6884318/10000000), (0/10000000)) (x 0, x 1) ≤ x 92 := by
  have a := near_sq (by norm_num : |((6884318/10000000):ℝ) - (6884318)/10000000| ≤ 2/10000000) (bound0 h)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (bound1 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack1_10 (h : Root x) : d ((6884318/10000000), (0/10000000)) (x 20, x 21) ≤ x 92 := by
  have a := near_sq (by norm_num : |((6884318/10000000):ℝ) - (6884318)/10000000| ≤ 2/10000000) (bound20 h)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (bound21 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack1_14 (h : Root x) : d ((6884318/10000000), (0/10000000)) ((43/100), 0) ≤ x 92 := by
  have a := near_sq (by norm_num : |((6884318/10000000):ℝ) - (6884318)/10000000| ≤ 2/10000000) (by norm_num : |((43/100):ℝ) - (4300000)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside2 (h : Root x) : ((5787861/10000000), (2154336/10000000)) ∈ D := by
  change ((5787861/10000000))^2+((2154336/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((2154336/10000000):ℝ) - (2154336)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack2_0 (h : Root x) : d ((5787861/10000000), (2154336/10000000)) (x 0, x 1) ≤ x 92 := by
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (bound0 h)
  have b := near_sq (by norm_num : |((2154336/10000000):ℝ) - (2154336)/10000000| ≤ 2/10000000) (bound1 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack2_14 (h : Root x) : d ((5787861/10000000), (2154336/10000000)) ((43/100), 0) ≤ x 92 := by
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (by norm_num : |((43/100):ℝ) - (4300000)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((2154336/10000000):ℝ) - (2154336)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack2_15 (h : Root x) : d ((5787861/10000000), (2154336/10000000)) (x 28, x 29) ≤ x 92 := by
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (bound28 h)
  have b := near_sq (by norm_num : |((2154336/10000000):ℝ) - (2154336)/10000000| ≤ 2/10000000) (bound29 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside3 (h : Root x) : ((4096807/10000000), (5831264/10000000)) ∈ D := by
  change ((4096807/10000000))^2+((5831264/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((5831264/10000000):ℝ) - (5831264)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack3_1 (h : Root x) : d ((4096807/10000000), (5831264/10000000)) (x 2, x 3) ≤ x 92 := by
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (bound2 h)
  have b := near_sq (by norm_num : |((5831264/10000000):ℝ) - (5831264)/10000000| ≤ 2/10000000) (bound3 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack3_2 (h : Root x) : d ((4096807/10000000), (5831264/10000000)) (x 4, x 5) ≤ x 92 := by
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (bound4 h)
  have b := near_sq (by norm_num : |((5831264/10000000):ℝ) - (5831264)/10000000| ≤ 2/10000000) (bound5 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack3_15 (h : Root x) : d ((4096807/10000000), (5831264/10000000)) (x 28, x 29) ≤ x 92 := by
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (bound28 h)
  have b := near_sq (by norm_num : |((5831264/10000000):ℝ) - (5831264)/10000000| ≤ 2/10000000) (bound29 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside4 (h : Root x) : (x 66, x 67) ∈ D := by
  change (x 66)^2+(x 67)^2 ≤ (1:ℝ)
  have a := near_sq (bound66 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound67 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside5 (h : Root x) : (x 68, x 69) ∈ D := by
  change (x 68)^2+(x 69)^2 ≤ (1:ℝ)
  have a := near_sq (bound68 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound69 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside6 (h : Root x) : ((-2187481/10000000), (6542302/10000000)) ∈ D := by
  change ((-2187481/10000000))^2+((6542302/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((6542302/10000000):ℝ) - (6542302)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack6_3 (h : Root x) : d ((-2187481/10000000), (6542302/10000000)) (x 6, x 7) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (bound6 h)
  have b := near_sq (by norm_num : |((6542302/10000000):ℝ) - (6542302)/10000000| ≤ 2/10000000) (bound7 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack6_4 (h : Root x) : d ((-2187481/10000000), (6542302/10000000)) (x 8, x 9) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (bound8 h)
  have b := near_sq (by norm_num : |((6542302/10000000):ℝ) - (6542302)/10000000| ≤ 2/10000000) (bound9 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack6_16 (h : Root x) : d ((-2187481/10000000), (6542302/10000000)) (x 30, x 31) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (bound30 h)
  have b := near_sq (by norm_num : |((6542302/10000000):ℝ) - (6542302)/10000000| ≤ 2/10000000) (bound31 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside7 (h : Root x) : ((-5594855/10000000), (4209104/10000000)) ∈ D := by
  change ((-5594855/10000000))^2+((4209104/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((4209104/10000000):ℝ) - (4209104)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack7_4 (h : Root x) : d ((-5594855/10000000), (4209104/10000000)) (x 8, x 9) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (bound8 h)
  have b := near_sq (by norm_num : |((4209104/10000000):ℝ) - (4209104)/10000000| ≤ 2/10000000) (bound9 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack7_5 (h : Root x) : d ((-5594855/10000000), (4209104/10000000)) (x 10, x 11) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (bound10 h)
  have b := near_sq (by norm_num : |((4209104/10000000):ℝ) - (4209104)/10000000| ≤ 2/10000000) (bound11 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack7_11 (h : Root x) : d ((-5594855/10000000), (4209104/10000000)) (x 22, x 23) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (bound22 h)
  have b := near_sq (by norm_num : |((4209104/10000000):ℝ) - (4209104)/10000000| ≤ 2/10000000) (bound23 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside8 (h : Root x) : (x 70, x 71) ∈ D := by
  change (x 70)^2+(x 71)^2 ≤ (1:ℝ)
  have a := near_sq (bound70 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound71 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside9 (h : Root x) : (x 72, x 73) ∈ D := by
  change (x 72)^2+(x 73)^2 ≤ (1:ℝ)
  have a := near_sq (bound72 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound73 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside10 (h : Root x) : (x 74, x 75) ∈ D := by
  change (x 74)^2+(x 75)^2 ≤ (1:ℝ)
  have a := near_sq (bound74 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound75 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside11 (h : Root x) : (x 76, x 77) ∈ D := by
  change (x 76)^2+(x 77)^2 ≤ (1:ℝ)
  have a := near_sq (bound76 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound77 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside12 (h : Root x) : (x 78, x 79) ∈ D := by
  change (x 78)^2+(x 79)^2 ≤ (1:ℝ)
  have a := near_sq (bound78 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound79 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside13 (h : Root x) : ((-2187481/10000000), (-6542302/10000000)) ∈ D := by
  change ((-2187481/10000000))^2+((-6542302/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-6542302/10000000):ℝ) - (-6542302)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack13_7 (h : Root x) : d ((-2187481/10000000), (-6542302/10000000)) (x 14, x 15) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (bound14 h)
  have b := near_sq (by norm_num : |((-6542302/10000000):ℝ) - (-6542302)/10000000| ≤ 2/10000000) (bound15 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack13_12 (h : Root x) : d ((-2187481/10000000), (-6542302/10000000)) (x 24, x 25) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (bound24 h)
  have b := near_sq (by norm_num : |((-6542302/10000000):ℝ) - (-6542302)/10000000| ≤ 2/10000000) (bound25 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack13_19 (h : Root x) : d ((-2187481/10000000), (-6542302/10000000)) (x 36, x 37) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-2187481/10000000):ℝ) - (-2187481)/10000000| ≤ 2/10000000) (bound36 h)
  have b := near_sq (by norm_num : |((-6542302/10000000):ℝ) - (-6542302)/10000000| ≤ 2/10000000) (bound37 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside14 (h : Root x) : ((4096807/10000000), (-5831264/10000000)) ∈ D := by
  change ((4096807/10000000))^2+((-5831264/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-5831264/10000000):ℝ) - (-5831264)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack14_8 (h : Root x) : d ((4096807/10000000), (-5831264/10000000)) (x 16, x 17) ≤ x 92 := by
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (bound16 h)
  have b := near_sq (by norm_num : |((-5831264/10000000):ℝ) - (-5831264)/10000000| ≤ 2/10000000) (bound17 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack14_9 (h : Root x) : d ((4096807/10000000), (-5831264/10000000)) (x 18, x 19) ≤ x 92 := by
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (bound18 h)
  have b := near_sq (by norm_num : |((-5831264/10000000):ℝ) - (-5831264)/10000000| ≤ 2/10000000) (bound19 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack14_13 (h : Root x) : d ((4096807/10000000), (-5831264/10000000)) (x 26, x 27) ≤ x 92 := by
  have a := near_sq (by norm_num : |((4096807/10000000):ℝ) - (4096807)/10000000| ≤ 2/10000000) (bound26 h)
  have b := near_sq (by norm_num : |((-5831264/10000000):ℝ) - (-5831264)/10000000| ≤ 2/10000000) (bound27 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside15 (h : Root x) : (x 80, x 81) ∈ D := by
  change (x 80)^2+(x 81)^2 ≤ (1:ℝ)
  have a := near_sq (bound80 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound81 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside16 (h : Root x) : (x 82, x 83) ∈ D := by
  change (x 82)^2+(x 83)^2 ≤ (1:ℝ)
  have a := near_sq (bound82 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound83 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside17 (h : Root x) : ((5787861/10000000), (-2154336/10000000)) ∈ D := by
  change ((5787861/10000000))^2+((-2154336/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-2154336/10000000):ℝ) - (-2154336)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack17_10 (h : Root x) : d ((5787861/10000000), (-2154336/10000000)) (x 20, x 21) ≤ x 92 := by
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (bound20 h)
  have b := near_sq (by norm_num : |((-2154336/10000000):ℝ) - (-2154336)/10000000| ≤ 2/10000000) (bound21 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack17_13 (h : Root x) : d ((5787861/10000000), (-2154336/10000000)) (x 26, x 27) ≤ x 92 := by
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (bound26 h)
  have b := near_sq (by norm_num : |((-2154336/10000000):ℝ) - (-2154336)/10000000| ≤ 2/10000000) (bound27 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack17_14 (h : Root x) : d ((5787861/10000000), (-2154336/10000000)) ((43/100), 0) ≤ x 92 := by
  have a := near_sq (by norm_num : |((5787861/10000000):ℝ) - (5787861)/10000000| ≤ 2/10000000) (by norm_num : |((43/100):ℝ) - (4300000)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-2154336/10000000):ℝ) - (-2154336)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside18 (h : Root x) : ((-1416546/10000000), (2089838/10000000)) ∈ D := by
  change ((-1416546/10000000))^2+((2089838/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((2089838/10000000):ℝ) - (2089838)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack18_11 (h : Root x) : d ((-1416546/10000000), (2089838/10000000)) (x 22, x 23) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (bound22 h)
  have b := near_sq (by norm_num : |((2089838/10000000):ℝ) - (2089838)/10000000| ≤ 2/10000000) (bound23 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack18_16 (h : Root x) : d ((-1416546/10000000), (2089838/10000000)) (x 30, x 31) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (bound30 h)
  have b := near_sq (by norm_num : |((2089838/10000000):ℝ) - (2089838)/10000000| ≤ 2/10000000) (bound31 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack18_17 (h : Root x) : d ((-1416546/10000000), (2089838/10000000)) (x 32, x 33) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (bound32 h)
  have b := near_sq (by norm_num : |((2089838/10000000):ℝ) - (2089838)/10000000| ≤ 2/10000000) (bound33 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside19 (h : Root x) : (x 84, x 85) ∈ D := by
  change (x 84)^2+(x 85)^2 ≤ (1:ℝ)
  have a := near_sq (bound84 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound85 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside20 (h : Root x) : (x 86, x 87) ∈ D := by
  change (x 86)^2+(x 87)^2 ≤ (1:ℝ)
  have a := near_sq (bound86 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound87 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside21 (h : Root x) : ((-1416546/10000000), (-2089838/10000000)) ∈ D := by
  change ((-1416546/10000000))^2+((-2089838/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-2089838/10000000):ℝ) - (-2089838)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack21_12 (h : Root x) : d ((-1416546/10000000), (-2089838/10000000)) (x 24, x 25) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (bound24 h)
  have b := near_sq (by norm_num : |((-2089838/10000000):ℝ) - (-2089838)/10000000| ≤ 2/10000000) (bound25 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack21_17 (h : Root x) : d ((-1416546/10000000), (-2089838/10000000)) (x 32, x 33) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (bound32 h)
  have b := near_sq (by norm_num : |((-2089838/10000000):ℝ) - (-2089838)/10000000| ≤ 2/10000000) (bound33 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack21_18 (h : Root x) : d ((-1416546/10000000), (-2089838/10000000)) (x 34, x 35) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-1416546/10000000):ℝ) - (-1416546)/10000000| ≤ 2/10000000) (bound34 h)
  have b := near_sq (by norm_num : |((-2089838/10000000):ℝ) - (-2089838)/10000000| ≤ 2/10000000) (bound35 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside22 (h : Root x) : (x 88, x 89) ∈ D := by
  change (x 88)^2+(x 89)^2 ≤ (1:ℝ)
  have a := near_sq (bound88 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound89 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside23 (h : Root x) : ((2229168/10000000), (-1327981/10000000)) ∈ D := by
  change ((2229168/10000000))^2+((-1327981/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-1327981/10000000):ℝ) - (-1327981)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack23_13 (h : Root x) : d ((2229168/10000000), (-1327981/10000000)) (x 26, x 27) ≤ x 92 := by
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (bound26 h)
  have b := near_sq (by norm_num : |((-1327981/10000000):ℝ) - (-1327981)/10000000| ≤ 2/10000000) (bound27 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack23_14 (h : Root x) : d ((2229168/10000000), (-1327981/10000000)) ((43/100), 0) ≤ x 92 := by
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (by norm_num : |((43/100):ℝ) - (4300000)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-1327981/10000000):ℝ) - (-1327981)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack23_17 (h : Root x) : d ((2229168/10000000), (-1327981/10000000)) (x 32, x 33) ≤ x 92 := by
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (bound32 h)
  have b := near_sq (by norm_num : |((-1327981/10000000):ℝ) - (-1327981)/10000000| ≤ 2/10000000) (bound33 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside24 (h : Root x) : ((2229168/10000000), (1327981/10000000)) ∈ D := by
  change ((2229168/10000000))^2+((1327981/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((1327981/10000000):ℝ) - (1327981)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack24_14 (h : Root x) : d ((2229168/10000000), (1327981/10000000)) ((43/100), 0) ≤ x 92 := by
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (by norm_num : |((43/100):ℝ) - (4300000)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((1327981/10000000):ℝ) - (1327981)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack24_15 (h : Root x) : d ((2229168/10000000), (1327981/10000000)) (x 28, x 29) ≤ x 92 := by
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (bound28 h)
  have b := near_sq (by norm_num : |((1327981/10000000):ℝ) - (1327981)/10000000| ≤ 2/10000000) (bound29 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack24_17 (h : Root x) : d ((2229168/10000000), (1327981/10000000)) (x 32, x 33) ≤ x 92 := by
  have a := near_sq (by norm_num : |((2229168/10000000):ℝ) - (2229168)/10000000| ≤ 2/10000000) (bound32 h)
  have b := near_sq (by norm_num : |((1327981/10000000):ℝ) - (1327981)/10000000| ≤ 2/10000000) (bound33 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside25 (h : Root x) : (x 90, x 91) ∈ D := by
  change (x 90)^2+(x 91)^2 ≤ (1:ℝ)
  have a := near_sq (bound90 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound91 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside26 (h : Root x) : ((-5594855/10000000), (-4209104/10000000)) ∈ D := by
  change ((-5594855/10000000))^2+((-4209104/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-4209104/10000000):ℝ) - (-4209104)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack26_18 (h : Root x) : d ((-5594855/10000000), (-4209104/10000000)) (x 34, x 35) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (bound34 h)
  have b := near_sq (by norm_num : |((-4209104/10000000):ℝ) - (-4209104)/10000000| ≤ 2/10000000) (bound35 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack26_19 (h : Root x) : d ((-5594855/10000000), (-4209104/10000000)) (x 36, x 37) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (bound36 h)
  have b := near_sq (by norm_num : |((-4209104/10000000):ℝ) - (-4209104)/10000000| ≤ 2/10000000) (bound37 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack26_20 (h : Root x) : d ((-5594855/10000000), (-4209104/10000000)) (x 38, x 39) ≤ x 92 := by
  have a := near_sq (by norm_num : |((-5594855/10000000):ℝ) - (-5594855)/10000000| ≤ 2/10000000) (bound38 h)
  have b := near_sq (by norm_num : |((-4209104/10000000):ℝ) - (-4209104)/10000000| ≤ 2/10000000) (bound39 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
end
end Cover21
