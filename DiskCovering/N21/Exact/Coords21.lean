import DiskCovering.N21.Exact.E21Mid
import DiskCovering.N21.Upper.Arc21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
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
  | 14 => ((43/100), 0)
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
theorem bound0 (h : Root x) : |x 0 - (8405240)/10000000| ≤ 2/10000000 := by
  have b := h.1 0
  rw [Newton.m0,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound1 (h : Root x) : |x 1 - (2089377)/10000000| ≤ 2/10000000 := by
  have b := h.1 1
  rw [Newton.m1,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound2 (h : Root x) : |x 2 - (6562095)/10000000| ≤ 2/10000000 := by
  have b := h.1 2
  rw [Newton.m2,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound3 (h : Root x) : |x 3 - (6000515)/10000000| ≤ 2/10000000 := by
  have b := h.1 3
  rw [Newton.m3,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound4 (h : Root x) : |x 4 - (2856459)/10000000| ≤ 2/10000000 := by
  have b := h.1 4
  rw [Newton.m4,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound5 (h : Root x) : |x 5 - (7968511)/10000000| ≤ 2/10000000 := by
  have b := h.1 5
  rw [Newton.m5,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound6 (h : Root x) : |x 6 - (-1330496)/10000000| ≤ 2/10000000 := by
  have b := h.1 6
  rw [Newton.m6,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound7 (h : Root x) : |x 7 - (8975031)/10000000| ≤ 2/10000000 := by
  have b := h.1 7
  rw [Newton.m7,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound8 (h : Root x) : |x 8 - (-4762690)/10000000| ≤ 2/10000000 := by
  have b := h.1 8
  rw [Newton.m8,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound9 (h : Root x) : |x 9 - (6686840)/10000000| ≤ 2/10000000 := by
  have b := h.1 9
  rw [Newton.m9,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound10 (h : Root x) : |x 10 - (-8208439)/10000000| ≤ 2/10000000 := by
  have b := h.1 10
  rw [Newton.m10,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound11 (h : Root x) : |x 11 - (4238311)/10000000| ≤ 2/10000000 := by
  have b := h.1 11
  rw [Newton.m11,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound12 (h : Root x) : |x 12 - (-8224834)/10000000| ≤ 2/10000000 := by
  have b := h.1 12
  rw [Newton.m12,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound13 (h : Root x) : |x 13 - (0)/10000000| ≤ 2/10000000 := by
  have b := h.1 13
  rw [Newton.m13,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound14 (h : Root x) : |x 14 - (-1330496)/10000000| ≤ 2/10000000 := by
  have b := h.1 14
  rw [Newton.m14,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound15 (h : Root x) : |x 15 - (-8975031)/10000000| ≤ 2/10000000 := by
  have b := h.1 15
  rw [Newton.m15,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound16 (h : Root x) : |x 16 - (2856459)/10000000| ≤ 2/10000000 := by
  have b := h.1 16
  rw [Newton.m16,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound17 (h : Root x) : |x 17 - (-7968511)/10000000| ≤ 2/10000000 := by
  have b := h.1 17
  rw [Newton.m17,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound18 (h : Root x) : |x 18 - (6562095)/10000000| ≤ 2/10000000 := by
  have b := h.1 18
  rw [Newton.m18,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound19 (h : Root x) : |x 19 - (-6000515)/10000000| ≤ 2/10000000 := by
  have b := h.1 19
  rw [Newton.m19,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound20 (h : Root x) : |x 20 - (8405240)/10000000| ≤ 2/10000000 := by
  have b := h.1 20
  rw [Newton.m20,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound21 (h : Root x) : |x 21 - (-2089377)/10000000| ≤ 2/10000000 := by
  have b := h.1 21
  rw [Newton.m21,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound22 (h : Root x) : |x 22 - (-4033249)/10000000| ≤ 2/10000000 := by
  have b := h.1 22
  rw [Newton.m22,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound23 (h : Root x) : |x 23 - (2113141)/10000000| ≤ 2/10000000 := by
  have b := h.1 23
  rw [Newton.m23,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound24 (h : Root x) : |x 24 - (-541933)/10000000| ≤ 2/10000000 := by
  have b := h.1 24
  rw [Newton.m24,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound25 (h : Root x) : |x 25 - (-4556157)/10000000| ≤ 2/10000000 := by
  have b := h.1 25
  rw [Newton.m25,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound26 (h : Root x) : |x 26 - (3502925)/10000000| ≤ 2/10000000 := by
  have b := h.1 26
  rw [Newton.m26,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound27 (h : Root x) : |x 27 - (-3432599)/10000000| ≤ 2/10000000 := by
  have b := h.1 27
  rw [Newton.m27,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound28 (h : Root x) : |x 28 - (3502925)/10000000| ≤ 2/10000000 := by
  have b := h.1 28
  rw [Newton.m28,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound29 (h : Root x) : |x 29 - (3432599)/10000000| ≤ 2/10000000 := by
  have b := h.1 29
  rw [Newton.m29,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound30 (h : Root x) : |x 30 - (-541933)/10000000| ≤ 2/10000000 := by
  have b := h.1 30
  rw [Newton.m30,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound31 (h : Root x) : |x 31 - (4556157)/10000000| ≤ 2/10000000 := by
  have b := h.1 31
  rw [Newton.m31,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound32 (h : Root x) : |x 32 - (158336)/10000000| ≤ 2/10000000 := by
  have b := h.1 32
  rw [Newton.m32,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound33 (h : Root x) : |x 33 - (0)/10000000| ≤ 2/10000000 := by
  have b := h.1 33
  rw [Newton.m33,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound34 (h : Root x) : |x 34 - (-4033249)/10000000| ≤ 2/10000000 := by
  have b := h.1 34
  rw [Newton.m34,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound35 (h : Root x) : |x 35 - (-2113141)/10000000| ≤ 2/10000000 := by
  have b := h.1 35
  rw [Newton.m35,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound36 (h : Root x) : |x 36 - (-4762690)/10000000| ≤ 2/10000000 := by
  have b := h.1 36
  rw [Newton.m36,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound37 (h : Root x) : |x 37 - (-6686840)/10000000| ≤ 2/10000000 := by
  have b := h.1 37
  rw [Newton.m37,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound38 (h : Root x) : |x 38 - (-8208439)/10000000| ≤ 2/10000000 := by
  have b := h.1 38
  rw [Newton.m38,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound39 (h : Root x) : |x 39 - (-4238311)/10000000| ≤ 2/10000000 := by
  have b := h.1 39
  rw [Newton.m39,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound40 (h : Root x) : |x 40 - (8836078)/10000000| ≤ 2/10000000 := by
  have b := h.1 40
  rw [Newton.m40,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound41 (h : Root x) : |x 41 - (4682277)/10000000| ≤ 2/10000000 := by
  have b := h.1 41
  rw [Newton.m41,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound42 (h : Root x) : |x 42 - (5452014)/10000000| ≤ 2/10000000 := by
  have b := h.1 42
  rw [Newton.m42,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound43 (h : Root x) : |x 43 - (8383051)/10000000| ≤ 2/10000000 := by
  have b := h.1 43
  rw [Newton.m43,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound44 (h : Root x) : |x 44 - (1115359)/10000000| ≤ 2/10000000 := by
  have b := h.1 44
  rw [Newton.m44,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound45 (h : Root x) : |x 45 - (9937604)/10000000| ≤ 2/10000000 := by
  have b := h.1 45
  rw [Newton.m45,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound46 (h : Root x) : |x 46 - (-3950415)/10000000| ≤ 2/10000000 := by
  have b := h.1 46
  rw [Newton.m46,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound47 (h : Root x) : |x 47 - (9186633)/10000000| ≤ 2/10000000 := by
  have b := h.1 47
  rw [Newton.m47,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound48 (h : Root x) : |x 48 - (-7390675)/10000000| ≤ 2/10000000 := by
  have b := h.1 48
  rw [Newton.m48,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound49 (h : Root x) : |x 49 - (6736313)/10000000| ≤ 2/10000000 := by
  have b := h.1 49
  rw [Newton.m49,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound50 (h : Root x) : |x 50 - (-9771574)/10000000| ≤ 2/10000000 := by
  have b := h.1 50
  rw [Newton.m50,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound51 (h : Root x) : |x 51 - (2125170)/10000000| ≤ 2/10000000 := by
  have b := h.1 51
  rw [Newton.m51,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound52 (h : Root x) : |x 52 - (-9771574)/10000000| ≤ 2/10000000 := by
  have b := h.1 52
  rw [Newton.m52,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound53 (h : Root x) : |x 53 - (-2125170)/10000000| ≤ 2/10000000 := by
  have b := h.1 53
  rw [Newton.m53,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound54 (h : Root x) : |x 54 - (1115359)/10000000| ≤ 2/10000000 := by
  have b := h.1 54
  rw [Newton.m54,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound55 (h : Root x) : |x 55 - (-9937604)/10000000| ≤ 2/10000000 := by
  have b := h.1 55
  rw [Newton.m55,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound56 (h : Root x) : |x 56 - (-3950415)/10000000| ≤ 2/10000000 := by
  have b := h.1 56
  rw [Newton.m56,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound57 (h : Root x) : |x 57 - (-9186633)/10000000| ≤ 2/10000000 := by
  have b := h.1 57
  rw [Newton.m57,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound58 (h : Root x) : |x 58 - (5452014)/10000000| ≤ 2/10000000 := by
  have b := h.1 58
  rw [Newton.m58,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound59 (h : Root x) : |x 59 - (-8383051)/10000000| ≤ 2/10000000 := by
  have b := h.1 59
  rw [Newton.m59,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound60 (h : Root x) : |x 60 - (8836078)/10000000| ≤ 2/10000000 := by
  have b := h.1 60
  rw [Newton.m60,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound61 (h : Root x) : |x 61 - (-4682277)/10000000| ≤ 2/10000000 := by
  have b := h.1 61
  rw [Newton.m61,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound62 (h : Root x) : |x 62 - (-7390675)/10000000| ≤ 2/10000000 := by
  have b := h.1 62
  rw [Newton.m62,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound63 (h : Root x) : |x 63 - (-6736313)/10000000| ≤ 2/10000000 := by
  have b := h.1 63
  rw [Newton.m63,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound64 (h : Root x) : |x 64 - (6131257)/10000000| ≤ 2/10000000 := by
  have b := h.1 64
  rw [Newton.m64,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound65 (h : Root x) : |x 65 - (3407615)/10000000| ≤ 2/10000000 := by
  have b := h.1 65
  rw [Newton.m65,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound66 (h : Root x) : |x 66 - (410604)/10000000| ≤ 2/10000000 := by
  have b := h.1 66
  rw [Newton.m66,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound67 (h : Root x) : |x 67 - (7005938)/10000000| ≤ 2/10000000 := by
  have b := h.1 67
  rw [Newton.m67,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound68 (h : Root x) : |x 68 - (1903922)/10000000| ≤ 2/10000000 := by
  have b := h.1 68
  rw [Newton.m68,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound69 (h : Root x) : |x 69 - (5518730)/10000000| ≤ 2/10000000 := by
  have b := h.1 69
  rw [Newton.m69,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound70 (h : Root x) : |x 70 - (-3170085)/10000000| ≤ 2/10000000 := by
  have b := h.1 70
  rw [Newton.m70,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound71 (h : Root x) : |x 71 - (4595821)/10000000| ≤ 2/10000000 := by
  have b := h.1 71
  rw [Newton.m71,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound72 (h : Root x) : |x 72 - (-6661699)/10000000| ≤ 2/10000000 := by
  have b := h.1 72
  rw [Newton.m72,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound73 (h : Root x) : |x 73 - (2113141)/10000000| ≤ 2/10000000 := by
  have b := h.1 73
  rw [Newton.m73,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound74 (h : Root x) : |x 74 - (-5596383)/10000000| ≤ 2/10000000 := by
  have b := h.1 74
  rw [Newton.m74,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound75 (h : Root x) : |x 75 - (0)/10000000| ≤ 2/10000000 := by
  have b := h.1 75
  rw [Newton.m75,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound76 (h : Root x) : |x 76 - (-6661699)/10000000| ≤ 2/10000000 := by
  have b := h.1 76
  rw [Newton.m76,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound77 (h : Root x) : |x 77 - (-2113141)/10000000| ≤ 2/10000000 := by
  have b := h.1 77
  rw [Newton.m77,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound78 (h : Root x) : |x 78 - (410604)/10000000| ≤ 2/10000000 := by
  have b := h.1 78
  rw [Newton.m78,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound79 (h : Root x) : |x 79 - (-7005938)/10000000| ≤ 2/10000000 := by
  have b := h.1 79
  rw [Newton.m79,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound80 (h : Root x) : |x 80 - (1903922)/10000000| ≤ 2/10000000 := by
  have b := h.1 80
  rw [Newton.m80,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound81 (h : Root x) : |x 81 - (-5518730)/10000000| ≤ 2/10000000 := by
  have b := h.1 81
  rw [Newton.m81,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound82 (h : Root x) : |x 82 - (6131257)/10000000| ≤ 2/10000000 := by
  have b := h.1 82
  rw [Newton.m82,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound83 (h : Root x) : |x 83 - (-3407615)/10000000| ≤ 2/10000000 := by
  have b := h.1 83
  rw [Newton.m83,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound84 (h : Root x) : |x 84 - (-2470114)/10000000| ≤ 2/10000000 := by
  have b := h.1 84
  rw [Newton.m84,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound85 (h : Root x) : |x 85 - (0)/10000000| ≤ 2/10000000 := by
  have b := h.1 85
  rw [Newton.m85,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound86 (h : Root x) : |x 86 - (1057070)/10000000| ≤ 2/10000000 := by
  have b := h.1 86
  rw [Newton.m86,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound87 (h : Root x) : |x 87 - (-2470027)/10000000| ≤ 2/10000000 := by
  have b := h.1 87
  rw [Newton.m87,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound88 (h : Root x) : |x 88 - (-3170085)/10000000| ≤ 2/10000000 := by
  have b := h.1 88
  rw [Newton.m88,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound89 (h : Root x) : |x 89 - (-4595821)/10000000| ≤ 2/10000000 := by
  have b := h.1 89
  rw [Newton.m89,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound90 (h : Root x) : |x 90 - (1057070)/10000000| ≤ 2/10000000 := by
  have b := h.1 90
  rw [Newton.m90,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound91 (h : Root x) : |x 91 - (2470027)/10000000| ≤ 2/10000000 := by
  have b := h.1 91
  rw [Newton.m91,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem rangeSq (h : Root x) : 69/1000 ≤ x 92 ∧ x 92 ≤ 1 := by
  have b := h.1 92
  rw [Newton.m92,abs_le] at b
  constructor <;> linarith only [b.1,b.2]
end
end Cover21
