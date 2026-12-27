import DiskCovering.N11.Lower.Perturb
import DiskCovering.N11.Exact.Polys11
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Cover11 Finset

noncomputable def rim11 (z : Z) : Fin 9 → P
  | 0 => (z 0, z 1)
  | 1 => (z 2, z 3)
  | 2 => (z 4, z 5)
  | 3 => (z 6, z 7)
  | 4 => (z 8, z 9)
  | 5 => (z 10, z 11)
  | 6 => (1, 0)
  | 7 => (z 12, z 13)
  | _ => (z 14, z 15)
noncomputable def faces11 (z : Z) : ℕ → P
  | 0 => (z 16, z 17)
  | 1 => (z 18, z 19)
  | 2 => (z 20, z 21)
  | 3 => (z 22, z 23)
  | 4 => (z 24, z 25)
  | 5 => (z 26, z 27)
  | 6 => (z 28, z 29)
  | 7 => (z 30, z 31)
  | 8 => ((385883/1000000:ℝ), (295977/1000000:ℝ))
  | 9 => ((385883/1000000:ℝ), (-295977/1000000:ℝ))
  | _ => (z 32, z 33)
noncomputable def centers11 (z : Z) : Fin 11 → P
  | 0 => (z 34, z 35)
  | 1 => (z 36, z 37)
  | 2 => (z 38, z 39)
  | 3 => (z 40, z 41)
  | 4 => (z 42, z 43)
  | 5 => (z 44, z 45)
  | 6 => (z 46, z 47)
  | 7 => (z 48, z 49)
  | 8 => (z 50, z 51)
  | 9 => (z 52, z 53)
  | _ => (z 54, z 55)
noncomputable def wt (z : Z) : Fin 51 → ℝ
  | 0 => z 57
  | 1 => z 58
  | 2 => z 59
  | 3 => z 60
  | 4 => z 61
  | 5 => z 62
  | 6 => z 63
  | 7 => z 64
  | 8 => z 65
  | 9 => z 66
  | 10 => z 67
  | 11 => z 68
  | 12 => z 69
  | 13 => z 70
  | 14 => z 71
  | 15 => z 72
  | 16 => z 73
  | 17 => z 74
  | 18 => z 75
  | 19 => z 76
  | 20 => z 77
  | 21 => z 78
  | 22 => z 79
  | 23 => z 80
  | 24 => z 81
  | 25 => z 82
  | 26 => z 83
  | 27 => z 84
  | 28 => z 85
  | 29 => z 86
  | 30 => z 87
  | 31 => z 88
  | 32 => z 89
  | 33 => z 90
  | 34 => z 91
  | 35 => z 92
  | 36 => z 93
  | 37 => z 94
  | 38 => z 95
  | 39 => z 96
  | 40 => z 97
  | 41 => z 98
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => z 99
  | 49 => z 100
  | _ => z 101
noncomputable def lam (z : Z) : Fin 9 → ℝ
  | 0 => z 102
  | 1 => z 103
  | 2 => z 104
  | 3 => z 105
  | 4 => z 106
  | 5 => z 107
  | 6 => 0
  | 7 => z 108
  | _ => z 109
noncomputable def candidate (z : Z) : Frame11 := ⟨rim11 z,faces11 z,centers11 z⟩
variable {z : Z}

private theorem near_mid14_int (hz : z ∈ box) (i : Fin 110) (a : ℤ)
    (chk : (numTree11.getD 0 i.val - a * 10^74).natAbs ≤ 10^74 - 10^23) :
    |z i - (a : ℝ) / 10^14| ≤ 1 / 10^14 := by
  have hi := abs_le.mp (hz i)
  have hnum := numTree11_eq i
  have hint : |numerator i - a * 10^74| ≤ ((10^74 - 10^23 : ℕ) : ℤ) := by
    rw [← hnum, abs_le]; constructor <;> omega
  have hreal : |(numerator i : ℝ) - (a : ℝ) * 10^74| ≤ (10 : ℝ)^74 - (10 : ℝ)^23 := by
    have h1 : ((((numerator i - a * 10^74 : ℤ) : ℝ))) = (numerator i : ℝ) - (a : ℝ) * 10^74 := by
      push_cast; ring
    have h2 : (((10^74 - 10^23 : ℕ) : ℤ) : ℝ) = (10 : ℝ)^74 - (10 : ℝ)^23 := by norm_num
    rw [← h1, ← h2]
    exact_mod_cast hint
  have habs := abs_le.mp hreal
  unfold mid at hi
  rw [abs_le]
  constructor <;> linarith

private theorem near_mid14_ge2 (hz : z ∈ box) (i : Fin 110) (n : ℕ) [n.AtLeastTwo]
    (chk : (numTree11.getD 0 i.val - (OfNat.ofNat n : ℤ) * 10^74).natAbs ≤ 10^74 - 10^23) :
    |z i - ((OfNat.ofNat n : ℝ) / 10^14)| ≤ 1 / 10^14 := by
  simpa only [Int.cast_ofNat] using near_mid14_int hz i (OfNat.ofNat n) chk

private theorem near_mid14_neg2 (hz : z ∈ box) (i : Fin 110) (n : ℕ) [n.AtLeastTwo]
    (chk : (numTree11.getD 0 i.val - (-(OfNat.ofNat n : ℤ)) * 10^74).natAbs ≤ 10^74 - 10^23) :
    |z i - (-(OfNat.ofNat n : ℝ) / 10^14)| ≤ 1 / 10^14 := by
  simpa only [Int.cast_neg, Int.cast_ofNat] using near_mid14_int hz i (-(OfNat.ofNat n)) chk

private theorem near_mid14_zero (hz : z ∈ box) (i : Fin 110)
    (chk : (numTree11.getD 0 i.val - 0 * 10^74).natAbs ≤ 10^74 - 10^23) :
    |z i - (0 / 10^14)| ≤ 1 / 10^14 := by
  simpa only [Int.cast_zero] using near_mid14_int hz i 0 chk

theorem tight0 (hz : z ∈ box) : |z 0 - (-40460868615360/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 0 40460868615360 (by decide +kernel)
theorem tight1 (hz : z ∈ box) : |z 1 - (91448991852784/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 1 91448991852784 (by decide +kernel)
theorem tight2 (hz : z ∈ box) : |z 2 - (-92558380057376/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 2 92558380057376 (by decide +kernel)
theorem tight3 (hz : z ∈ box) : |z 3 - (37854276920243/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 3 37854276920243 (by decide +kernel)
theorem tight4 (hz : z ∈ box) : |z 4 - (-92558380057376/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 4 92558380057376 (by decide +kernel)
theorem tight5 (hz : z ∈ box) : |z 5 - (-37854276920244/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 5 37854276920244 (by decide +kernel)
theorem tight6 (hz : z ∈ box) : |z 6 - (-40460868615360/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 6 40460868615360 (by decide +kernel)
theorem tight7 (hz : z ∈ box) : |z 7 - (-91448991852785/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 7 91448991852785 (by decide +kernel)
theorem tight8 (hz : z ∈ box) : |z 8 - (14458441033687/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 8 14458441033687 (by decide +kernel)
theorem tight9 (hz : z ∈ box) : |z 9 - (-98949247005096/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 9 98949247005096 (by decide +kernel)
theorem tight10 (hz : z ∈ box) : |z 10 - (73575383089711/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 10 73575383089711 (by decide +kernel)
theorem tight11 (hz : z ∈ box) : |z 11 - (-67724906815752/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 11 67724906815752 (by decide +kernel)
theorem tight12 (hz : z ∈ box) : |z 12 - (73575383089711/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 12 73575383089711 (by decide +kernel)
theorem tight13 (hz : z ∈ box) : |z 13 - (67724906815751/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 13 67724906815751 (by decide +kernel)
theorem tight14 (hz : z ∈ box) : |z 14 - (14458441033687/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 14 14458441033687 (by decide +kernel)
theorem tight15 (hz : z ∈ box) : |z 15 - (98949247005095/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 15 98949247005095 (by decide +kernel)
theorem tight16 (hz : z ∈ box) : |z 16 - (-58274959812987/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 16 58274959812987 (by decide +kernel)
theorem tight17 (hz : z ∈ box) : |z 17 - (22006579698377/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 17 22006579698377 (by decide +kernel)
theorem tight18 (hz : z ∈ box) : |z 18 - (-30603953700676/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 18 30603953700676 (by decide +kernel)
theorem tight19 (hz : z ∈ box) : |z 19 - (37854276920243/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 19 37854276920243 (by decide +kernel)
theorem tight20 (hz : z ∈ box) : |z 20 - (-58274959812987/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 20 58274959812987 (by decide +kernel)
theorem tight21 (hz : z ∈ box) : |z 21 - (-22006579698378/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 21 22006579698378 (by decide +kernel)
theorem tight22 (hz : z ∈ box) : |z 22 - (-6177448370971/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 22 6177448370971 (by decide +kernel)
theorem tight23 (hz : z ∈ box) : |z 23 - (31588135234163/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 23 31588135234163 (by decide +kernel)
theorem tight24 (hz : z ∈ box) : |z 24 - (-30603953700676/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 24 30603953700676 (by decide +kernel)
theorem tight25 (hz : z ∈ box) : |z 25 - (-37854276920244/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 25 37854276920244 (by decide +kernel)
theorem tight26 (hz : z ∈ box) : |z 26 - (-6177448370971/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 26 6177448370971 (by decide +kernel)
theorem tight27 (hz : z ∈ box) : |z 27 - (-31588135234164/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 27 31588135234164 (by decide +kernel)
theorem tight28 (hz : z ∈ box) : |z 28 - (11636642826656/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 28 11636642826656 (by decide +kernel)
theorem tight29 (hz : z ∈ box) : |z 29 - (37854276920243/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 29 37854276920243 (by decide +kernel)
theorem tight30 (hz : z ∈ box) : |z 30 - (11636642826656/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 30 11636642826656 (by decide +kernel)
theorem tight31 (hz : z ∈ box) : |z 31 - (-37854276920244/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 31 37854276920244 (by decide +kernel)
theorem tight32 (hz : z ∈ box) : |z 32 - (52941235204679/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 32 52941235204679 (by decide +kernel)
theorem tight33 (hz : z ∈ box) : |z 33 - (0/10^14)| ≤ 1/10^14 :=
  near_mid14_zero hz 33 (by decide +kernel)
theorem tight34 (hz : z ∈ box) : |z 34 - (-61581166879026/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 34 61581166879026 (by decide +kernel)
theorem tight35 (hz : z ∈ box) : |z 35 - (59860856618621/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 35 59860856618621 (by decide +kernel)
theorem tight36 (hz : z ∈ box) : |z 36 - (-89252172991337/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 36 89252172991337 (by decide +kernel)
theorem tight37 (hz : z ∈ box) : |z 37 - (0/10^14)| ≤ 1/10^14 :=
  near_mid14_zero hz 37 (by decide +kernel)
theorem tight38 (hz : z ∈ box) : |z 38 - (-27297746634637/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 38 27297746634637 (by decide +kernel)
theorem tight39 (hz : z ∈ box) : |z 39 - (0/10^14)| ≤ 1/10^14 :=
  near_mid14_zero hz 39 (by decide +kernel)
theorem tight40 (hz : z ∈ box) : |z 40 - (-9483655437010/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 40 9483655437010 (by decide +kernel)
theorem tight41 (hz : z ∈ box) : |z 41 - (69442412154406/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 41 69442412154406 (by decide +kernel)
theorem tight42 (hz : z ∈ box) : |z 42 - (-61581166879026/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 42 61581166879026 (by decide +kernel)
theorem tight43 (hz : z ∈ box) : |z 43 - (-59860856618622/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 43 59860856618622 (by decide +kernel)
theorem tight44 (hz : z ∈ box) : |z 44 - (-9483655437010/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 44 9483655437010 (by decide +kernel)
theorem tight45 (hz : z ∈ box) : |z 45 - (-69442412154407/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 45 69442412154407 (by decide +kernel)
theorem tight46 (hz : z ∈ box) : |z 46 - (14942849892695/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 46 14942849892695 (by decide +kernel)
theorem tight47 (hz : z ∈ box) : |z 47 - (0/10^14)| ≤ 1/10^14 :=
  near_mid14_zero hz 47 (by decide +kernel)
theorem tight48 (hz : z ∈ box) : |z 48 - (35578739297353/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 48 35578739297353 (by decide +kernel)
theorem tight49 (hz : z ∈ box) : |z 49 - (67361111770932/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 49 67361111770932 (by decide +kernel)
theorem tight50 (hz : z ∈ box) : |z 50 - (35578739297353/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 50 35578739297353 (by decide +kernel)
theorem tight51 (hz : z ∈ box) : |z 51 - (-67361111770933/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 51 67361111770933 (by decide +kernel)
theorem tight52 (hz : z ∈ box) : |z 52 - (76470617602339/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 52 76470617602339 (by decide +kernel)
theorem tight53 (hz : z ∈ box) : |z 53 - (-29836981253181/10^14)| ≤ 1/10^14 :=
  near_mid14_neg2 hz 53 29836981253181 (by decide +kernel)
theorem tight54 (hz : z ∈ box) : |z 54 - (76470617602339/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 54 76470617602339 (by decide +kernel)
theorem tight55 (hz : z ∈ box) : |z 55 - (29836981253180/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 55 29836981253180 (by decide +kernel)
theorem tight56 (hz : z ∈ box) : |z 56 - (14438772863179/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 56 14438772863179 (by decide +kernel)
theorem tight57 (hz : z ∈ box) : |z 57 - (3011217631475/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 57 3011217631475 (by decide +kernel)
theorem tight58 (hz : z ∈ box) : |z 58 - (4975492202837/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 58 4975492202837 (by decide +kernel)
theorem tight59 (hz : z ∈ box) : |z 59 - (2749398761844/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 59 2749398761844 (by decide +kernel)
theorem tight60 (hz : z ∈ box) : |z 60 - (2894225039357/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 60 2894225039357 (by decide +kernel)
theorem tight61 (hz : z ∈ box) : |z 61 - (2894225039357/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 61 2894225039357 (by decide +kernel)
theorem tight62 (hz : z ∈ box) : |z 62 - (2749398761844/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 62 2749398761844 (by decide +kernel)
theorem tight63 (hz : z ∈ box) : |z 63 - (4975492202837/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 63 4975492202837 (by decide +kernel)
theorem tight64 (hz : z ∈ box) : |z 64 - (3011217631475/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 64 3011217631475 (by decide +kernel)
theorem tight65 (hz : z ∈ box) : |z 65 - (2641124687966/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 65 2641124687966 (by decide +kernel)
theorem tight66 (hz : z ∈ box) : |z 66 - (3462552012021/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 66 3462552012021 (by decide +kernel)
theorem tight67 (hz : z ∈ box) : |z 67 - (2795253131127/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 67 2795253131127 (by decide +kernel)
theorem tight68 (hz : z ∈ box) : |z 68 - (3275090752469/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 68 3275090752469 (by decide +kernel)
theorem tight69 (hz : z ∈ box) : |z 69 - (1946724247717/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 69 1946724247717 (by decide +kernel)
theorem tight70 (hz : z ∈ box) : |z 70 - (1946724247717/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 70 1946724247717 (by decide +kernel)
theorem tight71 (hz : z ∈ box) : |z 71 - (3275090752469/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 71 3275090752469 (by decide +kernel)
theorem tight72 (hz : z ∈ box) : |z 72 - (2795253131127/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 72 2795253131127 (by decide +kernel)
theorem tight73 (hz : z ∈ box) : |z 73 - (3462552012021/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 73 3462552012021 (by decide +kernel)
theorem tight74 (hz : z ∈ box) : |z 74 - (2641124687966/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 74 2641124687966 (by decide +kernel)
theorem tight75 (hz : z ∈ box) : |z 75 - (363757745399/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 75 363757745399 (by decide +kernel)
theorem tight76 (hz : z ∈ box) : |z 76 - (293444137838/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 76 293444137838 (by decide +kernel)
theorem tight77 (hz : z ∈ box) : |z 77 - (332268108905/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 77 332268108905 (by decide +kernel)
theorem tight78 (hz : z ∈ box) : |z 78 - (802349551118/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 78 802349551118 (by decide +kernel)
theorem tight79 (hz : z ∈ box) : |z 79 - (1281104463478/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 79 1281104463478 (by decide +kernel)
theorem tight80 (hz : z ∈ box) : |z 80 - (976262560389/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 80 976262560389 (by decide +kernel)
theorem tight81 (hz : z ∈ box) : |z 81 - (293444137838/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 81 293444137838 (by decide +kernel)
theorem tight82 (hz : z ∈ box) : |z 82 - (363757745399/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 82 363757745399 (by decide +kernel)
theorem tight83 (hz : z ∈ box) : |z 83 - (332268108905/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 83 332268108905 (by decide +kernel)
theorem tight84 (hz : z ∈ box) : |z 84 - (687885014219/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 84 687885014219 (by decide +kernel)
theorem tight85 (hz : z ∈ box) : |z 85 - (894603657628/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 85 894603657628 (by decide +kernel)
theorem tight86 (hz : z ∈ box) : |z 86 - (1320534170503/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 86 1320534170503 (by decide +kernel)
theorem tight87 (hz : z ∈ box) : |z 87 - (1281104463478/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 87 1281104463478 (by decide +kernel)
theorem tight88 (hz : z ∈ box) : |z 88 - (802349551118/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 88 802349551118 (by decide +kernel)
theorem tight89 (hz : z ∈ box) : |z 89 - (976262560389/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 89 976262560389 (by decide +kernel)
theorem tight90 (hz : z ∈ box) : |z 90 - (687885014219/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 90 687885014219 (by decide +kernel)
theorem tight91 (hz : z ∈ box) : |z 91 - (1320534170503/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 91 1320534170503 (by decide +kernel)
theorem tight92 (hz : z ∈ box) : |z 92 - (894603657628/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 92 894603657628 (by decide +kernel)
theorem tight93 (hz : z ∈ box) : |z 93 - (4141945548751/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 93 4141945548751 (by decide +kernel)
theorem tight94 (hz : z ∈ box) : |z 94 - (5691721497714/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 94 5691721497714 (by decide +kernel)
theorem tight95 (hz : z ∈ box) : |z 95 - (2867798800822/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 95 2867798800822 (by decide +kernel)
theorem tight96 (hz : z ∈ box) : |z 96 - (4141945548751/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 96 4141945548751 (by decide +kernel)
theorem tight97 (hz : z ∈ box) : |z 97 - (2867798800822/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 97 2867798800822 (by decide +kernel)
theorem tight98 (hz : z ∈ box) : |z 98 - (5691721497714/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 98 5691721497714 (by decide +kernel)
theorem tight99 (hz : z ∈ box) : |z 99 - (1984942549580/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 99 1984942549580 (by decide +kernel)
theorem tight100 (hz : z ∈ box) : |z 100 - (1602775001621/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 100 1602775001621 (by decide +kernel)
theorem tight101 (hz : z ∈ box) : |z 101 - (1602775001621/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 101 1602775001621 (by decide +kernel)
theorem tight102 (hz : z ∈ box) : |z 102 - (2237447470086/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 102 2237447470086 (by decide +kernel)
theorem tight103 (hz : z ∈ box) : |z 103 - (1066841355508/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 103 1066841355508 (by decide +kernel)
theorem tight104 (hz : z ∈ box) : |z 104 - (1066841355508/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 104 1066841355508 (by decide +kernel)
theorem tight105 (hz : z ∈ box) : |z 105 - (2237447470086/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 105 2237447470086 (by decide +kernel)
theorem tight106 (hz : z ∈ box) : |z 106 - (1875680308965/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 106 1875680308965 (by decide +kernel)
theorem tight107 (hz : z ∈ box) : |z 107 - (1581365104556/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 107 1581365104556 (by decide +kernel)
theorem tight108 (hz : z ∈ box) : |z 108 - (1581365104556/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 108 1581365104556 (by decide +kernel)
theorem tight109 (hz : z ∈ box) : |z 109 - (1875680308965/10^14)| ≤ 1/10^14 :=
  near_mid14_ge2 hz 109 1875680308965 (by decide +kernel)

theorem unfold51 (f : Fin 51 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
  rfl
theorem unfold9 (f : Fin 9 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
  rfl
end DiskCover.Plantri.Grid
