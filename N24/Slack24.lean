import Coords24

namespace Cover24
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {x : Z}

theorem inside0 (h : Root x) : (x 102, x 103) ∈ D := by
  change (x 102)^2+(x 103)^2 ≤ (1:ℝ)
  have a := near_sq (bound102 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound103 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside1 (h : Root x) : (x 106, x 107) ∈ D := by
  change (x 106)^2+(x 107)^2 ≤ (1:ℝ)
  have a := near_sq (bound106 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound107 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside2 (h : Root x) : (x 108, x 109) ∈ D := by
  change (x 108)^2+(x 109)^2 ≤ (1:ℝ)
  have a := near_sq (bound108 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound109 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside3 (h : Root x) : ((2260660/10000000), (-904206/10000000)) ∈ D := by
  change ((2260660/10000000))^2+((-904206/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-904206/10000000):ℝ) - (-904206)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack3_18 (h : Root x) : d ((2260660/10000000), (-904206/10000000)) (x 36, x 37) ≤ x 114 := by
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (bound36 h)
  have b := near_sq (by norm_num : |((-904206/10000000):ℝ) - (-904206)/10000000| ≤ 2/10000000) (bound37 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack3_19 (h : Root x) : d ((2260660/10000000), (-904206/10000000)) ((4474914/10000000), (0/10000000)) ≤ x 114 := by
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (by norm_num : |((4474914/10000000):ℝ) - (4474914)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-904206/10000000):ℝ) - (-904206)/10000000| ≤ 2/10000000) (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack3_23 (h : Root x) : d ((2260660/10000000), (-904206/10000000)) (x 44, x 45) ≤ x 114 := by
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (bound44 h)
  have b := near_sq (by norm_num : |((-904206/10000000):ℝ) - (-904206)/10000000| ≤ 2/10000000) (bound45 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside4 (h : Root x) : ((2260660/10000000), (904206/10000000)) ∈ D := by
  change ((2260660/10000000))^2+((904206/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((904206/10000000):ℝ) - (904206)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack4_19 (h : Root x) : d ((2260660/10000000), (904206/10000000)) ((4474914/10000000), (0/10000000)) ≤ x 114 := by
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (by norm_num : |((4474914/10000000):ℝ) - (4474914)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((904206/10000000):ℝ) - (904206)/10000000| ≤ 2/10000000) (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack4_20 (h : Root x) : d ((2260660/10000000), (904206/10000000)) (x 38, x 39) ≤ x 114 := by
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (bound38 h)
  have b := near_sq (by norm_num : |((904206/10000000):ℝ) - (904206)/10000000| ≤ 2/10000000) (bound39 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack4_23 (h : Root x) : d ((2260660/10000000), (904206/10000000)) (x 44, x 45) ≤ x 114 := by
  have a := near_sq (by norm_num : |((2260660/10000000):ℝ) - (2260660)/10000000| ≤ 2/10000000) (bound44 h)
  have b := near_sq (by norm_num : |((904206/10000000):ℝ) - (904206)/10000000| ≤ 2/10000000) (bound45 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside5 (h : Root x) : (x 110, x 111) ∈ D := by
  change (x 110)^2+(x 111)^2 ≤ (1:ℝ)
  have a := near_sq (bound110 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound111 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside6 (h : Root x) : (x 112, x 113) ∈ D := by
  change (x 112)^2+(x 113)^2 ≤ (1:ℝ)
  have a := near_sq (bound112 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound113 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside7 (h : Root x) : (x 104, x 105) ∈ D := by
  change (x 104)^2+(x 105)^2 ≤ (1:ℝ)
  have a := near_sq (bound104 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound105 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside8 (h : Root x) : (x 74, x 75) ∈ D := by
  change (x 74)^2+(x 75)^2 ≤ (1:ℝ)
  have a := near_sq (bound74 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound75 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside9 (h : Root x) : (x 80, x 81) ∈ D := by
  change (x 80)^2+(x 81)^2 ≤ (1:ℝ)
  have a := near_sq (bound80 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound81 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside10 (h : Root x) : (x 78, x 79) ∈ D := by
  change (x 78)^2+(x 79)^2 ≤ (1:ℝ)
  have a := near_sq (bound78 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound79 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside11 (h : Root x) : ((-3868787/10000000), (-5647059/10000000)) ∈ D := by
  change ((-3868787/10000000))^2+((-5647059/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-5647059/10000000):ℝ) - (-5647059)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack11_9 (h : Root x) : d ((-3868787/10000000), (-5647059/10000000)) (x 4, x 5) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (bound4 h)
  have b := near_sq (by norm_num : |((-5647059/10000000):ℝ) - (-5647059)/10000000| ≤ 2/10000000) (bound5 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack11_10 (h : Root x) : d ((-3868787/10000000), (-5647059/10000000)) (x 6, x 7) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (bound6 h)
  have b := near_sq (by norm_num : |((-5647059/10000000):ℝ) - (-5647059)/10000000| ≤ 2/10000000) (bound7 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack11_16 (h : Root x) : d ((-3868787/10000000), (-5647059/10000000)) (x 32, x 33) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (bound32 h)
  have b := near_sq (by norm_num : |((-5647059/10000000):ℝ) - (-5647059)/10000000| ≤ 2/10000000) (bound33 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside12 (h : Root x) : (x 82, x 83) ∈ D := by
  change (x 82)^2+(x 83)^2 ≤ (1:ℝ)
  have a := near_sq (bound82 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound83 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside13 (h : Root x) : ((-432942/10000000), (-6631018/10000000)) ∈ D := by
  change ((-432942/10000000))^2+((-6631018/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-6631018/10000000):ℝ) - (-6631018)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack13_10 (h : Root x) : d ((-432942/10000000), (-6631018/10000000)) (x 6, x 7) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (bound6 h)
  have b := near_sq (by norm_num : |((-6631018/10000000):ℝ) - (-6631018)/10000000| ≤ 2/10000000) (bound7 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack13_11 (h : Root x) : d ((-432942/10000000), (-6631018/10000000)) (x 8, x 9) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (bound8 h)
  have b := near_sq (by norm_num : |((-6631018/10000000):ℝ) - (-6631018)/10000000| ≤ 2/10000000) (bound9 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack13_17 (h : Root x) : d ((-432942/10000000), (-6631018/10000000)) (x 34, x 35) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (bound34 h)
  have b := near_sq (by norm_num : |((-6631018/10000000):ℝ) - (-6631018)/10000000| ≤ 2/10000000) (bound35 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside14 (h : Root x) : (x 84, x 85) ∈ D := by
  change (x 84)^2+(x 85)^2 ≤ (1:ℝ)
  have a := near_sq (bound84 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound85 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside15 (h : Root x) : (x 86, x 87) ∈ D := by
  change (x 86)^2+(x 87)^2 ≤ (1:ℝ)
  have a := near_sq (bound86 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound87 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside16 (h : Root x) : ((4606850/10000000), (-4986518/10000000)) ∈ D := by
  change ((4606850/10000000))^2+((-4986518/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-4986518/10000000):ℝ) - (-4986518)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack16_12 (h : Root x) : d ((4606850/10000000), (-4986518/10000000)) (x 10, x 11) ≤ x 114 := by
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (bound10 h)
  have b := near_sq (by norm_num : |((-4986518/10000000):ℝ) - (-4986518)/10000000| ≤ 2/10000000) (bound11 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack16_13 (h : Root x) : d ((4606850/10000000), (-4986518/10000000)) (x 12, x 13) ≤ x 114 := by
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (bound12 h)
  have b := near_sq (by norm_num : |((-4986518/10000000):ℝ) - (-4986518)/10000000| ≤ 2/10000000) (bound13 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack16_18 (h : Root x) : d ((4606850/10000000), (-4986518/10000000)) (x 36, x 37) ≤ x 114 := by
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (bound36 h)
  have b := near_sq (by norm_num : |((-4986518/10000000):ℝ) - (-4986518)/10000000| ≤ 2/10000000) (bound37 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside17 (h : Root x) : (x 88, x 89) ∈ D := by
  change (x 88)^2+(x 89)^2 ≤ (1:ℝ)
  have a := near_sq (bound88 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound89 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside18 (h : Root x) : ((5914290/10000000), (-1925757/10000000)) ∈ D := by
  change ((5914290/10000000))^2+((-1925757/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-1925757/10000000):ℝ) - (-1925757)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack18_14 (h : Root x) : d ((5914290/10000000), (-1925757/10000000)) (x 14, x 15) ≤ x 114 := by
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (bound14 h)
  have b := near_sq (by norm_num : |((-1925757/10000000):ℝ) - (-1925757)/10000000| ≤ 2/10000000) (bound15 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack18_18 (h : Root x) : d ((5914290/10000000), (-1925757/10000000)) (x 36, x 37) ≤ x 114 := by
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (bound36 h)
  have b := near_sq (by norm_num : |((-1925757/10000000):ℝ) - (-1925757)/10000000| ≤ 2/10000000) (bound37 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack18_19 (h : Root x) : d ((5914290/10000000), (-1925757/10000000)) ((4474914/10000000), (0/10000000)) ≤ x 114 := by
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (by norm_num : |((4474914/10000000):ℝ) - (4474914)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((-1925757/10000000):ℝ) - (-1925757)/10000000| ≤ 2/10000000) (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside19 (h : Root x) : ((6808111/10000000), (0/10000000)) ∈ D := by
  change ((6808111/10000000))^2+((0/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((6808111/10000000):ℝ) - (6808111)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack19_0 (h : Root x) : d ((6808111/10000000), (0/10000000)) (x 16, x 17) ≤ x 114 := by
  have a := near_sq (by norm_num : |((6808111/10000000):ℝ) - (6808111)/10000000| ≤ 2/10000000) (bound16 h)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (bound17 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack19_14 (h : Root x) : d ((6808111/10000000), (0/10000000)) (x 14, x 15) ≤ x 114 := by
  have a := near_sq (by norm_num : |((6808111/10000000):ℝ) - (6808111)/10000000| ≤ 2/10000000) (bound14 h)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (bound15 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack19_19 (h : Root x) : d ((6808111/10000000), (0/10000000)) ((4474914/10000000), (0/10000000)) ≤ x 114 := by
  have a := near_sq (by norm_num : |((6808111/10000000):ℝ) - (6808111)/10000000| ≤ 2/10000000) (by norm_num : |((4474914/10000000):ℝ) - (4474914)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000) (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside20 (h : Root x) : ((5914290/10000000), (1925757/10000000)) ∈ D := by
  change ((5914290/10000000))^2+((1925757/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((1925757/10000000):ℝ) - (1925757)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack20_0 (h : Root x) : d ((5914290/10000000), (1925757/10000000)) (x 16, x 17) ≤ x 114 := by
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (bound16 h)
  have b := near_sq (by norm_num : |((1925757/10000000):ℝ) - (1925757)/10000000| ≤ 2/10000000) (bound17 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack20_19 (h : Root x) : d ((5914290/10000000), (1925757/10000000)) ((4474914/10000000), (0/10000000)) ≤ x 114 := by
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (by norm_num : |((4474914/10000000):ℝ) - (4474914)/10000000| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((1925757/10000000):ℝ) - (1925757)/10000000| ≤ 2/10000000) (by norm_num : |((0/10000000):ℝ) - (0)/10000000| ≤ 2/10000000)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack20_20 (h : Root x) : d ((5914290/10000000), (1925757/10000000)) (x 38, x 39) ≤ x 114 := by
  have a := near_sq (by norm_num : |((5914290/10000000):ℝ) - (5914290)/10000000| ≤ 2/10000000) (bound38 h)
  have b := near_sq (by norm_num : |((1925757/10000000):ℝ) - (1925757)/10000000| ≤ 2/10000000) (bound39 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside21 (h : Root x) : (x 90, x 91) ∈ D := by
  change (x 90)^2+(x 91)^2 ≤ (1:ℝ)
  have a := near_sq (bound90 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound91 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside22 (h : Root x) : ((4606850/10000000), (4986518/10000000)) ∈ D := by
  change ((4606850/10000000))^2+((4986518/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((4986518/10000000):ℝ) - (4986518)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack22_1 (h : Root x) : d ((4606850/10000000), (4986518/10000000)) (x 18, x 19) ≤ x 114 := by
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (bound18 h)
  have b := near_sq (by norm_num : |((4986518/10000000):ℝ) - (4986518)/10000000| ≤ 2/10000000) (bound19 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack22_2 (h : Root x) : d ((4606850/10000000), (4986518/10000000)) (x 20, x 21) ≤ x 114 := by
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (bound20 h)
  have b := near_sq (by norm_num : |((4986518/10000000):ℝ) - (4986518)/10000000| ≤ 2/10000000) (bound21 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack22_20 (h : Root x) : d ((4606850/10000000), (4986518/10000000)) (x 38, x 39) ≤ x 114 := by
  have a := near_sq (by norm_num : |((4606850/10000000):ℝ) - (4606850)/10000000| ≤ 2/10000000) (bound38 h)
  have b := near_sq (by norm_num : |((4986518/10000000):ℝ) - (4986518)/10000000| ≤ 2/10000000) (bound39 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside23 (h : Root x) : (x 94, x 95) ∈ D := by
  change (x 94)^2+(x 95)^2 ≤ (1:ℝ)
  have a := near_sq (bound94 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound95 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside24 (h : Root x) : (x 92, x 93) ∈ D := by
  change (x 92)^2+(x 93)^2 ≤ (1:ℝ)
  have a := near_sq (bound92 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound93 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside25 (h : Root x) : ((-432942/10000000), (6631018/10000000)) ∈ D := by
  change ((-432942/10000000))^2+((6631018/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((6631018/10000000):ℝ) - (6631018)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack25_3 (h : Root x) : d ((-432942/10000000), (6631018/10000000)) (x 22, x 23) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (bound22 h)
  have b := near_sq (by norm_num : |((6631018/10000000):ℝ) - (6631018)/10000000| ≤ 2/10000000) (bound23 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack25_4 (h : Root x) : d ((-432942/10000000), (6631018/10000000)) (x 24, x 25) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (bound24 h)
  have b := near_sq (by norm_num : |((6631018/10000000):ℝ) - (6631018)/10000000| ≤ 2/10000000) (bound25 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack25_21 (h : Root x) : d ((-432942/10000000), (6631018/10000000)) (x 40, x 41) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-432942/10000000):ℝ) - (-432942)/10000000| ≤ 2/10000000) (bound40 h)
  have b := near_sq (by norm_num : |((6631018/10000000):ℝ) - (6631018)/10000000| ≤ 2/10000000) (bound41 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside26 (h : Root x) : (x 96, x 97) ∈ D := by
  change (x 96)^2+(x 97)^2 ≤ (1:ℝ)
  have a := near_sq (bound96 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound97 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside27 (h : Root x) : ((-3868787/10000000), (5647059/10000000)) ∈ D := by
  change ((-3868787/10000000))^2+((5647059/10000000))^2 ≤ (1:ℝ)
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (by norm_num : |((5647059/10000000):ℝ) - (5647059)/10000000| ≤ 2/10000000) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem slack27_4 (h : Root x) : d ((-3868787/10000000), (5647059/10000000)) (x 24, x 25) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (bound24 h)
  have b := near_sq (by norm_num : |((5647059/10000000):ℝ) - (5647059)/10000000| ≤ 2/10000000) (bound25 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack27_5 (h : Root x) : d ((-3868787/10000000), (5647059/10000000)) (x 26, x 27) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (bound26 h)
  have b := near_sq (by norm_num : |((5647059/10000000):ℝ) - (5647059)/10000000| ≤ 2/10000000) (bound27 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem slack27_22 (h : Root x) : d ((-3868787/10000000), (5647059/10000000)) (x 42, x 43) ≤ x 114 := by
  have a := near_sq (by norm_num : |((-3868787/10000000):ℝ) - (-3868787)/10000000| ≤ 2/10000000) (bound42 h)
  have b := near_sq (by norm_num : |((5647059/10000000):ℝ) - (5647059)/10000000| ≤ 2/10000000) (bound43 h)
  unfold d
  norm_num at a b ⊢
  linarith only [a,b,(rangeSq h).1]
theorem inside28 (h : Root x) : (x 98, x 99) ∈ D := by
  change (x 98)^2+(x 99)^2 ≤ (1:ℝ)
  have a := near_sq (bound98 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound99 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside29 (h : Root x) : (x 100, x 101) ∈ D := by
  change (x 100)^2+(x 101)^2 ≤ (1:ℝ)
  have a := near_sq (bound100 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound101 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
theorem inside30 (h : Root x) : (x 76, x 77) ∈ D := by
  change (x 76)^2+(x 77)^2 ≤ (1:ℝ)
  have a := near_sq (bound76 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  have b := near_sq (bound77 h) (by norm_num : |(0:ℝ)-0| ≤ 2/10000000)
  norm_num at a b
  linarith only [a,b]
end
end Cover24
