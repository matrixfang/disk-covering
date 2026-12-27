import DiskCovering.N21.Exact.E21Polys
import DiskCovering.Optimization.AngleGrid

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
variable {x : Z}

def centers (x : Z) : Fin 21 → P
  | 0 => (x 0, x 1)
  | 1 => (x 2, x 3)
  | 2 => (x 4, x 5)
  | 3 => (x 6, x 7)
  | 4 => (x 8, x 9)
  | 5 => (x 10, x 11)
  | 6 => (x 12, x 13)
  | 7 => (x 14, x 15)
  | 8 => (x 16, x 17)
  | 9 => (x 18, x 19)
  | 10 => (x 20, x 21)
  | 11 => (x 22, x 23)
  | 12 => (x 24, x 25)
  | 13 => (x 26, x 27)
  | 14 => ((44/100), 0)
  | 15 => (x 28, x 29)
  | 16 => (x 30, x 31)
  | 17 => (x 32, x 33)
  | 18 => (x 34, x 35)
  | 19 => (x 36, x 37)
  | _ => (x 38, x 39)
def corners (x : Z) : Fin 13 → P
  | 0 => (1, 0)
  | 1 => (x 40, x 41)
  | 2 => (x 42, x 43)
  | 3 => (x 44, x 45)
  | 4 => (x 46, x 47)
  | 5 => (x 48, x 49)
  | 6 => (x 50, x 51)
  | 7 => (x 52, x 53)
  | 8 => (x 62, x 63)
  | 9 => (x 56, x 57)
  | 10 => (x 54, x 55)
  | 11 => (x 58, x 59)
  | _ => (x 60, x 61)
def faces (x : Z) : Fin 27 → P
  | 0 => (x 64, x 65)
  | 1 => ((6884318/10000000), (0/10000000))
  | 2 => ((5787861/10000000), (2154336/10000000))
  | 3 => ((4096807/10000000), (5831264/10000000))
  | 4 => (x 66, x 67)
  | 5 => (x 68, x 69)
  | 6 => ((-2187481/10000000), (6542302/10000000))
  | 7 => ((-5594855/10000000), (4209104/10000000))
  | 8 => (x 70, x 71)
  | 9 => (x 72, x 73)
  | 10 => (x 74, x 75)
  | 11 => (x 76, x 77)
  | 12 => (x 78, x 79)
  | 13 => ((-2187481/10000000), (-6542302/10000000))
  | 14 => ((4096807/10000000), (-5831264/10000000))
  | 15 => (x 80, x 81)
  | 16 => (x 82, x 83)
  | 17 => ((5787861/10000000), (-2154336/10000000))
  | 18 => ((-1416546/10000000), (2089838/10000000))
  | 19 => (x 84, x 85)
  | 20 => (x 86, x 87)
  | 21 => ((-1416546/10000000), (-2089838/10000000))
  | 22 => (x 88, x 89)
  | 23 => ((2229168/10000000), (-1327981/10000000))
  | 24 => ((2229168/10000000), (1327981/10000000))
  | 25 => (x 90, x 91)
  | _ => ((-5594855/10000000), (-4209104/10000000))

private theorem near_mid (h : Root x) (i : Fin 173) (a : ℤ)
    (chk : (numTree.getD 0 i.val - a * 10^81).natAbs ≤ 19 * 10^80) :
    |x i - (a : ℝ) / 10000000| ≤ 2 / 10000000 := by
  have hi := abs_le.mp (h.1 i)
  have hnum : numTree.getD 0 i.val = numerator i := numTree_eq i
  rw [hnum] at chk
  have h_int : |numerator i - a * 10^81| ≤ (19 * 10^80 : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have h_real : |(numerator i : ℝ) - (a : ℝ) * 10^81| ≤ 19 * 10^80 := by
    exact_mod_cast h_int
  have h_abs := abs_le.mp h_real
  unfold mid at hi
  rw [abs_le]
  constructor <;> linarith

theorem bound0 (h : Root x) : |x 0 - (8405240)/10000000| ≤ 2/10000000 :=
  near_mid h 0 (8405240) (by decide +kernel)
theorem bound1 (h : Root x) : |x 1 - (2089377)/10000000| ≤ 2/10000000 :=
  near_mid h 1 (2089377) (by decide +kernel)
theorem bound2 (h : Root x) : |x 2 - (6562095)/10000000| ≤ 2/10000000 :=
  near_mid h 2 (6562095) (by decide +kernel)
theorem bound3 (h : Root x) : |x 3 - (6000515)/10000000| ≤ 2/10000000 :=
  near_mid h 3 (6000515) (by decide +kernel)
theorem bound4 (h : Root x) : |x 4 - (2856459)/10000000| ≤ 2/10000000 :=
  near_mid h 4 (2856459) (by decide +kernel)
theorem bound5 (h : Root x) : |x 5 - (7968511)/10000000| ≤ 2/10000000 :=
  near_mid h 5 (7968511) (by decide +kernel)
theorem bound6 (h : Root x) : |x 6 - (-1330496)/10000000| ≤ 2/10000000 :=
  near_mid h 6 (-1330496) (by decide +kernel)
theorem bound7 (h : Root x) : |x 7 - (8975031)/10000000| ≤ 2/10000000 :=
  near_mid h 7 (8975031) (by decide +kernel)
theorem bound8 (h : Root x) : |x 8 - (-4762690)/10000000| ≤ 2/10000000 :=
  near_mid h 8 (-4762690) (by decide +kernel)
theorem bound9 (h : Root x) : |x 9 - (6686840)/10000000| ≤ 2/10000000 :=
  near_mid h 9 (6686840) (by decide +kernel)
theorem bound10 (h : Root x) : |x 10 - (-8208439)/10000000| ≤ 2/10000000 :=
  near_mid h 10 (-8208439) (by decide +kernel)
theorem bound11 (h : Root x) : |x 11 - (4238311)/10000000| ≤ 2/10000000 :=
  near_mid h 11 (4238311) (by decide +kernel)
theorem bound12 (h : Root x) : |x 12 - (-8224834)/10000000| ≤ 2/10000000 :=
  near_mid h 12 (-8224834) (by decide +kernel)
theorem bound13 (h : Root x) : |x 13 - (0)/10000000| ≤ 2/10000000 :=
  near_mid h 13 (0) (by decide +kernel)
theorem bound14 (h : Root x) : |x 14 - (-1330496)/10000000| ≤ 2/10000000 :=
  near_mid h 14 (-1330496) (by decide +kernel)
theorem bound15 (h : Root x) : |x 15 - (-8975031)/10000000| ≤ 2/10000000 :=
  near_mid h 15 (-8975031) (by decide +kernel)
theorem bound16 (h : Root x) : |x 16 - (2856459)/10000000| ≤ 2/10000000 :=
  near_mid h 16 (2856459) (by decide +kernel)
theorem bound17 (h : Root x) : |x 17 - (-7968511)/10000000| ≤ 2/10000000 :=
  near_mid h 17 (-7968511) (by decide +kernel)
theorem bound18 (h : Root x) : |x 18 - (6562095)/10000000| ≤ 2/10000000 :=
  near_mid h 18 (6562095) (by decide +kernel)
theorem bound19 (h : Root x) : |x 19 - (-6000515)/10000000| ≤ 2/10000000 :=
  near_mid h 19 (-6000515) (by decide +kernel)
theorem bound20 (h : Root x) : |x 20 - (8405240)/10000000| ≤ 2/10000000 :=
  near_mid h 20 (8405240) (by decide +kernel)
theorem bound21 (h : Root x) : |x 21 - (-2089377)/10000000| ≤ 2/10000000 :=
  near_mid h 21 (-2089377) (by decide +kernel)
theorem bound22 (h : Root x) : |x 22 - (-4033249)/10000000| ≤ 2/10000000 :=
  near_mid h 22 (-4033249) (by decide +kernel)
theorem bound23 (h : Root x) : |x 23 - (2113141)/10000000| ≤ 2/10000000 :=
  near_mid h 23 (2113141) (by decide +kernel)
theorem bound24 (h : Root x) : |x 24 - (-541933)/10000000| ≤ 2/10000000 :=
  near_mid h 24 (-541933) (by decide +kernel)
theorem bound25 (h : Root x) : |x 25 - (-4556157)/10000000| ≤ 2/10000000 :=
  near_mid h 25 (-4556157) (by decide +kernel)
theorem bound26 (h : Root x) : |x 26 - (3502925)/10000000| ≤ 2/10000000 :=
  near_mid h 26 (3502925) (by decide +kernel)
theorem bound27 (h : Root x) : |x 27 - (-3432599)/10000000| ≤ 2/10000000 :=
  near_mid h 27 (-3432599) (by decide +kernel)
theorem bound28 (h : Root x) : |x 28 - (3502925)/10000000| ≤ 2/10000000 :=
  near_mid h 28 (3502925) (by decide +kernel)
theorem bound29 (h : Root x) : |x 29 - (3432599)/10000000| ≤ 2/10000000 :=
  near_mid h 29 (3432599) (by decide +kernel)
theorem bound30 (h : Root x) : |x 30 - (-541933)/10000000| ≤ 2/10000000 :=
  near_mid h 30 (-541933) (by decide +kernel)
theorem bound31 (h : Root x) : |x 31 - (4556157)/10000000| ≤ 2/10000000 :=
  near_mid h 31 (4556157) (by decide +kernel)
theorem bound32 (h : Root x) : |x 32 - (158336)/10000000| ≤ 2/10000000 :=
  near_mid h 32 (158336) (by decide +kernel)
theorem bound33 (h : Root x) : |x 33 - (0)/10000000| ≤ 2/10000000 :=
  near_mid h 33 (0) (by decide +kernel)
theorem bound34 (h : Root x) : |x 34 - (-4033249)/10000000| ≤ 2/10000000 :=
  near_mid h 34 (-4033249) (by decide +kernel)
theorem bound35 (h : Root x) : |x 35 - (-2113141)/10000000| ≤ 2/10000000 :=
  near_mid h 35 (-2113141) (by decide +kernel)
theorem bound36 (h : Root x) : |x 36 - (-4762690)/10000000| ≤ 2/10000000 :=
  near_mid h 36 (-4762690) (by decide +kernel)
theorem bound37 (h : Root x) : |x 37 - (-6686840)/10000000| ≤ 2/10000000 :=
  near_mid h 37 (-6686840) (by decide +kernel)
theorem bound38 (h : Root x) : |x 38 - (-8208439)/10000000| ≤ 2/10000000 :=
  near_mid h 38 (-8208439) (by decide +kernel)
theorem bound39 (h : Root x) : |x 39 - (-4238311)/10000000| ≤ 2/10000000 :=
  near_mid h 39 (-4238311) (by decide +kernel)
theorem bound40 (h : Root x) : |x 40 - (8836078)/10000000| ≤ 2/10000000 :=
  near_mid h 40 (8836078) (by decide +kernel)
theorem bound41 (h : Root x) : |x 41 - (4682277)/10000000| ≤ 2/10000000 :=
  near_mid h 41 (4682277) (by decide +kernel)
theorem bound42 (h : Root x) : |x 42 - (5452014)/10000000| ≤ 2/10000000 :=
  near_mid h 42 (5452014) (by decide +kernel)
theorem bound43 (h : Root x) : |x 43 - (8383051)/10000000| ≤ 2/10000000 :=
  near_mid h 43 (8383051) (by decide +kernel)
theorem bound44 (h : Root x) : |x 44 - (1115359)/10000000| ≤ 2/10000000 :=
  near_mid h 44 (1115359) (by decide +kernel)
theorem bound45 (h : Root x) : |x 45 - (9937604)/10000000| ≤ 2/10000000 :=
  near_mid h 45 (9937604) (by decide +kernel)
theorem bound46 (h : Root x) : |x 46 - (-3950415)/10000000| ≤ 2/10000000 :=
  near_mid h 46 (-3950415) (by decide +kernel)
theorem bound47 (h : Root x) : |x 47 - (9186633)/10000000| ≤ 2/10000000 :=
  near_mid h 47 (9186633) (by decide +kernel)
theorem bound48 (h : Root x) : |x 48 - (-7390675)/10000000| ≤ 2/10000000 :=
  near_mid h 48 (-7390675) (by decide +kernel)
theorem bound49 (h : Root x) : |x 49 - (6736313)/10000000| ≤ 2/10000000 :=
  near_mid h 49 (6736313) (by decide +kernel)
theorem bound50 (h : Root x) : |x 50 - (-9771574)/10000000| ≤ 2/10000000 :=
  near_mid h 50 (-9771574) (by decide +kernel)
theorem bound51 (h : Root x) : |x 51 - (2125170)/10000000| ≤ 2/10000000 :=
  near_mid h 51 (2125170) (by decide +kernel)
theorem bound52 (h : Root x) : |x 52 - (-9771574)/10000000| ≤ 2/10000000 :=
  near_mid h 52 (-9771574) (by decide +kernel)
theorem bound53 (h : Root x) : |x 53 - (-2125170)/10000000| ≤ 2/10000000 :=
  near_mid h 53 (-2125170) (by decide +kernel)
theorem bound54 (h : Root x) : |x 54 - (1115359)/10000000| ≤ 2/10000000 :=
  near_mid h 54 (1115359) (by decide +kernel)
theorem bound55 (h : Root x) : |x 55 - (-9937604)/10000000| ≤ 2/10000000 :=
  near_mid h 55 (-9937604) (by decide +kernel)
theorem bound56 (h : Root x) : |x 56 - (-3950415)/10000000| ≤ 2/10000000 :=
  near_mid h 56 (-3950415) (by decide +kernel)
theorem bound57 (h : Root x) : |x 57 - (-9186633)/10000000| ≤ 2/10000000 :=
  near_mid h 57 (-9186633) (by decide +kernel)
theorem bound58 (h : Root x) : |x 58 - (5452014)/10000000| ≤ 2/10000000 :=
  near_mid h 58 (5452014) (by decide +kernel)
theorem bound59 (h : Root x) : |x 59 - (-8383051)/10000000| ≤ 2/10000000 :=
  near_mid h 59 (-8383051) (by decide +kernel)
theorem bound60 (h : Root x) : |x 60 - (8836078)/10000000| ≤ 2/10000000 :=
  near_mid h 60 (8836078) (by decide +kernel)
theorem bound61 (h : Root x) : |x 61 - (-4682277)/10000000| ≤ 2/10000000 :=
  near_mid h 61 (-4682277) (by decide +kernel)
theorem bound62 (h : Root x) : |x 62 - (-7390675)/10000000| ≤ 2/10000000 :=
  near_mid h 62 (-7390675) (by decide +kernel)
theorem bound63 (h : Root x) : |x 63 - (-6736313)/10000000| ≤ 2/10000000 :=
  near_mid h 63 (-6736313) (by decide +kernel)
theorem bound64 (h : Root x) : |x 64 - (6131257)/10000000| ≤ 2/10000000 :=
  near_mid h 64 (6131257) (by decide +kernel)
theorem bound65 (h : Root x) : |x 65 - (3407615)/10000000| ≤ 2/10000000 :=
  near_mid h 65 (3407615) (by decide +kernel)
theorem bound66 (h : Root x) : |x 66 - (410604)/10000000| ≤ 2/10000000 :=
  near_mid h 66 (410604) (by decide +kernel)
theorem bound67 (h : Root x) : |x 67 - (7005938)/10000000| ≤ 2/10000000 :=
  near_mid h 67 (7005938) (by decide +kernel)
theorem bound68 (h : Root x) : |x 68 - (1903922)/10000000| ≤ 2/10000000 :=
  near_mid h 68 (1903922) (by decide +kernel)
theorem bound69 (h : Root x) : |x 69 - (5518730)/10000000| ≤ 2/10000000 :=
  near_mid h 69 (5518730) (by decide +kernel)
theorem bound70 (h : Root x) : |x 70 - (-3170085)/10000000| ≤ 2/10000000 :=
  near_mid h 70 (-3170085) (by decide +kernel)
theorem bound71 (h : Root x) : |x 71 - (4595821)/10000000| ≤ 2/10000000 :=
  near_mid h 71 (4595821) (by decide +kernel)
theorem bound72 (h : Root x) : |x 72 - (-6661699)/10000000| ≤ 2/10000000 :=
  near_mid h 72 (-6661699) (by decide +kernel)
theorem bound73 (h : Root x) : |x 73 - (2113141)/10000000| ≤ 2/10000000 :=
  near_mid h 73 (2113141) (by decide +kernel)
theorem bound74 (h : Root x) : |x 74 - (-5596383)/10000000| ≤ 2/10000000 :=
  near_mid h 74 (-5596383) (by decide +kernel)
theorem bound75 (h : Root x) : |x 75 - (0)/10000000| ≤ 2/10000000 :=
  near_mid h 75 (0) (by decide +kernel)
theorem bound76 (h : Root x) : |x 76 - (-6661699)/10000000| ≤ 2/10000000 :=
  near_mid h 76 (-6661699) (by decide +kernel)
theorem bound77 (h : Root x) : |x 77 - (-2113141)/10000000| ≤ 2/10000000 :=
  near_mid h 77 (-2113141) (by decide +kernel)
theorem bound78 (h : Root x) : |x 78 - (410604)/10000000| ≤ 2/10000000 :=
  near_mid h 78 (410604) (by decide +kernel)
theorem bound79 (h : Root x) : |x 79 - (-7005938)/10000000| ≤ 2/10000000 :=
  near_mid h 79 (-7005938) (by decide +kernel)
theorem bound80 (h : Root x) : |x 80 - (1903922)/10000000| ≤ 2/10000000 :=
  near_mid h 80 (1903922) (by decide +kernel)
theorem bound81 (h : Root x) : |x 81 - (-5518730)/10000000| ≤ 2/10000000 :=
  near_mid h 81 (-5518730) (by decide +kernel)
theorem bound82 (h : Root x) : |x 82 - (6131257)/10000000| ≤ 2/10000000 :=
  near_mid h 82 (6131257) (by decide +kernel)
theorem bound83 (h : Root x) : |x 83 - (-3407615)/10000000| ≤ 2/10000000 :=
  near_mid h 83 (-3407615) (by decide +kernel)
theorem bound84 (h : Root x) : |x 84 - (-2470114)/10000000| ≤ 2/10000000 :=
  near_mid h 84 (-2470114) (by decide +kernel)
theorem bound85 (h : Root x) : |x 85 - (0)/10000000| ≤ 2/10000000 :=
  near_mid h 85 (0) (by decide +kernel)
theorem bound86 (h : Root x) : |x 86 - (1057070)/10000000| ≤ 2/10000000 :=
  near_mid h 86 (1057070) (by decide +kernel)
theorem bound87 (h : Root x) : |x 87 - (-2470027)/10000000| ≤ 2/10000000 :=
  near_mid h 87 (-2470027) (by decide +kernel)
theorem bound88 (h : Root x) : |x 88 - (-3170085)/10000000| ≤ 2/10000000 :=
  near_mid h 88 (-3170085) (by decide +kernel)
theorem bound89 (h : Root x) : |x 89 - (-4595821)/10000000| ≤ 2/10000000 :=
  near_mid h 89 (-4595821) (by decide +kernel)
theorem bound90 (h : Root x) : |x 90 - (1057070)/10000000| ≤ 2/10000000 :=
  near_mid h 90 (1057070) (by decide +kernel)
theorem bound91 (h : Root x) : |x 91 - (2470027)/10000000| ≤ 2/10000000 :=
  near_mid h 91 (2470027) (by decide +kernel)

theorem rangeSq (h : Root x) : 69/1000 ≤ x 92 ∧ x 92 ≤ 1 := by
  have hi := abs_le.mp (h.1 92)
  have chk : (6908 : ℤ) * 10^83 ≤ numTree.getD 0 92 ∧ numTree.getD 0 92 ≤ 6909 * 10^83 := by
    decide +kernel
  rw [show numTree.getD 0 92 = numerator 92 from numTree_eq 92] at chk
  have hlo : (6908 : ℝ) * 10^83 ≤ numerator 92 := by exact_mod_cast chk.1
  have hhi : (numerator 92 : ℝ) ≤ 6909 * 10^83 := by exact_mod_cast chk.2
  unfold mid at hi
  constructor <;> linarith

end
end Cover21
