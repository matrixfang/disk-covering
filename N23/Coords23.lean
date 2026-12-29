import E23Mid
import Arc21

namespace Cover23
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {x : Z}

def centers (x : Z) : Fin 23 → P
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
  | 14 => (x 28, x 29)
  | 15 => (x 30, x 31)
  | 16 => (x 32, x 33)
  | 17 => (x 34, x 35)
  | 18 => (x 36, x 37)
  | 19 => (x 38, x 39)
  | 20 => (x 40, x 41)
  | 21 => (x 42, x 43)
  | _ => (x 44, x 45)
def corners (x : Z) : Fin 15 → P
  | 0 => (1, 0)
  | 1 => (x 46, x 47)
  | 2 => (x 48, x 49)
  | 3 => (x 50, x 51)
  | 4 => (x 52, x 53)
  | 5 => (x 54, x 55)
  | 6 => (x 56, x 57)
  | 7 => (x 58, x 59)
  | 8 => (x 60, x 61)
  | 9 => (x 62, x 63)
  | 10 => (x 64, x 65)
  | 11 => (x 66, x 67)
  | 12 => (x 68, x 69)
  | 13 => (x 70, x 71)
  | _ => (x 72, x 73)
def faces (x : Z) : Fin 29 → P
  | 0 => (x 112, x 113)
  | 1 => (x 114, x 115)
  | 2 => (x 116, x 117)
  | 3 => (x 118, x 119)
  | 4 => (x 110, x 111)
  | 5 => (x 108, x 109)
  | 6 => (x 106, x 107)
  | 7 => (x 88, x 89)
  | 8 => (x 94, x 95)
  | 9 => (x 100, x 101)
  | 10 => (x 82, x 83)
  | 11 => (x 104, x 105)
  | 12 => (x 78, x 79)
  | 13 => (x 74, x 75)
  | 14 => ((6735143/10000000), (-990201/10000000))
  | 15 => (x 102, x 103)
  | 16 => ((3944133/10000000), (-5612799/10000000))
  | 17 => (x 98, x 99)
  | 18 => (x 96, x 97)
  | 19 => (x 92, x 93)
  | 20 => (x 90, x 91)
  | 21 => (x 86, x 87)
  | 22 => (x 84, x 85)
  | 23 => ((-5065704/10000000), (4625834/10000000))
  | 24 => (x 80, x 81)
  | 25 => ((-125728/10000000), (6806382/10000000))
  | 26 => ((3220676/10000000), (5364462/10000000))
  | 27 => (x 76, x 77)
  | _ => ((5730454/10000000), (2512391/10000000))
theorem bound0 (h : Root x) : |x 0 - (7728241)/10000000| ≤ 2/10000000 := by
  have b := h.1 0
  rw [Newton.m0,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound1 (h : Root x) : |x 1 - (1042496)/10000000| ≤ 2/10000000 := by
  have b := h.1 1
  rw [Newton.m1,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound2 (h : Root x) : |x 2 - (7613222)/10000000| ≤ 2/10000000 := by
  have b := h.1 2
  rw [Newton.m2,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound3 (h : Root x) : |x 3 - (4108925)/10000000| ≤ 2/10000000 := by
  have b := h.1 3
  rw [Newton.m3,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound4 (h : Root x) : |x 4 - (5043660)/10000000| ≤ 2/10000000 := by
  have b := h.1 4
  rw [Newton.m4,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound5 (h : Root x) : |x 5 - (7028933)/10000000| ≤ 2/10000000 := by
  have b := h.1 5
  rw [Newton.m5,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound6 (h : Root x) : |x 6 - (2016750)/10000000| ≤ 2/10000000 := by
  have b := h.1 6
  rw [Newton.m6,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound7 (h : Root x) : |x 7 - (7532942)/10000000| ≤ 2/10000000 := by
  have b := h.1 7
  rw [Newton.m7,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound8 (h : Root x) : |x 8 - (-1046339)/10000000| ≤ 2/10000000 := by
  have b := h.1 8
  rw [Newton.m8,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound9 (h : Root x) : |x 9 - (8983469)/10000000| ≤ 2/10000000 := by
  have b := h.1 9
  rw [Newton.m9,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound10 (h : Root x) : |x 10 - (-4203381)/10000000| ≤ 2/10000000 := by
  have b := h.1 10
  rw [Newton.m10,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound11 (h : Root x) : |x 11 - (6957551)/10000000| ≤ 2/10000000 := by
  have b := h.1 11
  rw [Newton.m11,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound12 (h : Root x) : |x 12 - (-7503121)/10000000| ≤ 2/10000000 := by
  have b := h.1 12
  rw [Newton.m12,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound13 (h : Root x) : |x 13 - (5118758)/10000000| ≤ 2/10000000 := by
  have b := h.1 13
  rw [Newton.m13,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound14 (h : Root x) : |x 14 - (-8117720)/10000000| ≤ 2/10000000 := by
  have b := h.1 14
  rw [Newton.m14,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound15 (h : Root x) : |x 15 - (1309868)/10000000| ≤ 2/10000000 := by
  have b := h.1 15
  rw [Newton.m15,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound16 (h : Root x) : |x 16 - (-8724487)/10000000| ≤ 2/10000000 := by
  have b := h.1 16
  rw [Newton.m16,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound17 (h : Root x) : |x 17 - (-2494422)/10000000| ≤ 2/10000000 := by
  have b := h.1 17
  rw [Newton.m17,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound18 (h : Root x) : |x 18 - (-6209385)/10000000| ≤ 2/10000000 := by
  have b := h.1 18
  rw [Newton.m18,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound19 (h : Root x) : |x 19 - (-5464161)/10000000| ≤ 2/10000000 := by
  have b := h.1 19
  rw [Newton.m19,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound20 (h : Root x) : |x 20 - (-3583571)/10000000| ≤ 2/10000000 := by
  have b := h.1 20
  rw [Newton.m20,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound21 (h : Root x) : |x 21 - (-8336476)/10000000| ≤ 2/10000000 := by
  have b := h.1 21
  rw [Newton.m21,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound22 (h : Root x) : |x 22 - (266993)/10000000| ≤ 2/10000000 := by
  have b := h.1 22
  rw [Newton.m22,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound23 (h : Root x) : |x 23 - (-8218385)/10000000| ≤ 2/10000000 := by
  have b := h.1 23
  rw [Newton.m23,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound24 (h : Root x) : |x 24 - (4123115)/10000000| ≤ 2/10000000 := by
  have b := h.1 24
  rw [Newton.m24,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound25 (h : Root x) : |x 25 - (-8093110)/10000000| ≤ 2/10000000 := by
  have b := h.1 25
  rw [Newton.m25,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound26 (h : Root x) : |x 26 - (6366573)/10000000| ≤ 2/10000000 := by
  have b := h.1 26
  rw [Newton.m26,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound27 (h : Root x) : |x 27 - (-5053976)/10000000| ≤ 2/10000000 := by
  have b := h.1 27
  rw [Newton.m27,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound28 (h : Root x) : |x 28 - (8777493)/10000000| ≤ 2/10000000 := by
  have b := h.1 28
  rw [Newton.m28,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound29 (h : Root x) : |x 29 - (-2180176)/10000000| ≤ 2/10000000 := by
  have b := h.1 29
  rw [Newton.m29,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound30 (h : Root x) : |x 30 - (3273237)/10000000| ≤ 2/10000000 := by
  have b := h.1 30
  rw [Newton.m30,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound31 (h : Root x) : |x 31 - (2880397)/10000000| ≤ 2/10000000 := by
  have b := h.1 31
  rw [Newton.m31,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound32 (h : Root x) : |x 32 - (-426625)/10000000| ≤ 2/10000000 := by
  have b := h.1 32
  rw [Newton.m32,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound33 (h : Root x) : |x 33 - (4448696)/10000000| ≤ 2/10000000 := by
  have b := h.1 33
  rw [Newton.m33,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound34 (h : Root x) : |x 34 - (-3786495)/10000000| ≤ 2/10000000 := by
  have b := h.1 34
  rw [Newton.m34,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound35 (h : Root x) : |x 35 - (2490187)/10000000| ≤ 2/10000000 := by
  have b := h.1 35
  rw [Newton.m35,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound36 (h : Root x) : |x 36 - (-4393262)/10000000| ≤ 2/10000000 := by
  have b := h.1 36
  rw [Newton.m36,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound37 (h : Root x) : |x 37 - (-1314104)/10000000| ≤ 2/10000000 := by
  have b := h.1 37
  rw [Newton.m37,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound38 (h : Root x) : |x 38 - (-1862079)/10000000| ≤ 2/10000000 := by
  have b := h.1 38
  rw [Newton.m38,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound39 (h : Root x) : |x 39 - (-4190499)/10000000| ≤ 2/10000000 := by
  have b := h.1 39
  rw [Newton.m39,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound40 (h : Root x) : |x 40 - (1988485)/10000000| ≤ 2/10000000 := by
  have b := h.1 40
  rw [Newton.m40,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound41 (h : Root x) : |x 41 - (-4072407)/10000000| ≤ 2/10000000 := by
  have b := h.1 41
  rw [Newton.m41,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound42 (h : Root x) : |x 42 - (4358334)/10000000| ≤ 2/10000000 := by
  have b := h.1 42
  rw [Newton.m42,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound43 (h : Root x) : |x 43 - (-988854)/10000000| ≤ 2/10000000 := by
  have b := h.1 43
  rw [Newton.m43,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound44 (h : Root x) : |x 44 - (-45957)/10000000| ≤ 2/10000000 := by
  have b := h.1 44
  rw [Newton.m44,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound45 (h : Root x) : |x 45 - (-40441)/10000000| ≤ 2/10000000 := by
  have b := h.1 45
  rw [Newton.m45,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound46 (h : Root x) : |x 46 - (9642574)/10000000| ≤ 2/10000000 := by
  have b := h.1 46
  rw [Newton.m46,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound47 (h : Root x) : |x 47 - (2649672)/10000000| ≤ 2/10000000 := by
  have b := h.1 47
  rw [Newton.m47,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound48 (h : Root x) : |x 48 - (7507194)/10000000| ≤ 2/10000000 := by
  have b := h.1 48
  rw [Newton.m48,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound49 (h : Root x) : |x 49 - (6606212)/10000000| ≤ 2/10000000 := by
  have b := h.1 49
  rw [Newton.m49,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound50 (h : Root x) : |x 50 - (3854305)/10000000| ≤ 2/10000000 := by
  have b := h.1 50
  rw [Newton.m50,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound51 (h : Root x) : |x 51 - (9227369)/10000000| ≤ 2/10000000 := by
  have b := h.1 51
  rw [Newton.m51,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound52 (h : Root x) : |x 52 - (1271591)/10000000| ≤ 2/10000000 := by
  have b := h.1 52
  rw [Newton.m52,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound53 (h : Root x) : |x 53 - (9918823)/10000000| ≤ 2/10000000 := by
  have b := h.1 53
  rw [Newton.m53,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound54 (h : Root x) : |x 54 - (-3517193)/10000000| ≤ 2/10000000 := by
  have b := h.1 54
  rw [Newton.m54,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound55 (h : Root x) : |x 55 - (9361055)/10000000| ≤ 2/10000000 := by
  have b := h.1 55
  rw [Newton.m55,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound56 (h : Root x) : |x 56 - (-6650187)/10000000| ≤ 2/10000000 := by
  have b := h.1 56
  rw [Newton.m56,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound57 (h : Root x) : |x 57 - (7468267)/10000000| ≤ 2/10000000 := by
  have b := h.1 57
  rw [Newton.m57,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound58 (h : Root x) : |x 58 - (-9379572)/10000000| ≤ 2/10000000 := by
  have b := h.1 58
  rw [Newton.m58,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound59 (h : Root x) : |x 59 - (3467510)/10000000| ≤ 2/10000000 := by
  have b := h.1 59
  rw [Newton.m59,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound60 (h : Root x) : |x 60 - (-9994171)/10000000| ≤ 2/10000000 := by
  have b := h.1 60
  rw [Newton.m60,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound61 (h : Root x) : |x 61 - (-341379)/10000000| ≤ 2/10000000 := by
  have b := h.1 61
  rw [Newton.m61,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound62 (h : Root x) : |x 62 - (-8664158)/10000000| ≤ 2/10000000 := by
  have b := h.1 62
  rw [Newton.m62,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound63 (h : Root x) : |x 63 - (-4993231)/10000000| ≤ 2/10000000 := by
  have b := h.1 63
  rw [Newton.m63,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound64 (h : Root x) : |x 64 - (-6054425)/10000000| ≤ 2/10000000 := by
  have b := h.1 64
  rw [Newton.m64,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound65 (h : Root x) : |x 65 - (-7958891)/10000000| ≤ 2/10000000 := by
  have b := h.1 65
  rw [Newton.m65,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound66 (h : Root x) : |x 66 - (-1609458)/10000000| ≤ 2/10000000 := by
  have b := h.1 66
  rw [Newton.m66,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound67 (h : Root x) : |x 67 - (-9869632)/10000000| ≤ 2/10000000 := by
  have b := h.1 67
  rw [Newton.m67,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound68 (h : Root x) : |x 68 - (2246664)/10000000| ≤ 2/10000000 := by
  have b := h.1 68
  rw [Newton.m68,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound69 (h : Root x) : |x 69 - (-9744357)/10000000| ≤ 2/10000000 := by
  have b := h.1 69
  rw [Newton.m69,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound70 (h : Root x) : |x 70 - (6562010)/10000000| ≤ 2/10000000 := by
  have b := h.1 70
  rw [Newton.m70,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound71 (h : Root x) : |x 71 - (-7545861)/10000000| ≤ 2/10000000 := by
  have b := h.1 71
  rw [Newton.m71,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound72 (h : Root x) : |x 72 - (8837822)/10000000| ≤ 2/10000000 := by
  have b := h.1 72
  rw [Newton.m72,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound73 (h : Root x) : |x 73 - (-4678985)/10000000| ≤ 2/10000000 := by
  have b := h.1 73
  rw [Newton.m73,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound74 (h : Root x) : |x 74 - (5247350)/10000000| ≤ 2/10000000 := by
  have b := h.1 74
  rw [Newton.m74,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound75 (h : Root x) : |x 75 - (1347241)/10000000| ≤ 2/10000000 := by
  have b := h.1 75
  rw [Newton.m75,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound76 (h : Root x) : |x 76 - (5149688)/10000000| ≤ 2/10000000 := by
  have b := h.1 76
  rw [Newton.m76,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound77 (h : Root x) : |x 77 - (4531645)/10000000| ≤ 2/10000000 := by
  have b := h.1 77
  rw [Newton.m77,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound78 (h : Root x) : |x 78 - (2003553)/10000000| ≤ 2/10000000 := by
  have b := h.1 78
  rw [Newton.m78,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound79 (h : Root x) : |x 79 - (5033439)/10000000| ≤ 2/10000000 := by
  have b := h.1 79
  rw [Newton.m79,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound80 (h : Root x) : |x 80 - (-1732528)/10000000| ≤ 2/10000000 := by
  have b := h.1 80
  rw [Newton.m80,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound81 (h : Root x) : |x 81 - (6579965)/10000000| ≤ 2/10000000 := by
  have b := h.1 81
  rw [Newton.m81,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound82 (h : Root x) : |x 82 - (-2897479)/10000000| ≤ 2/10000000 := by
  have b := h.1 82
  rw [Newton.m82,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound83 (h : Root x) : |x 83 - (4826282)/10000000| ≤ 2/10000000 := by
  have b := h.1 83
  rw [Newton.m83,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound84 (h : Root x) : |x 84 - (-6241268)/10000000| ≤ 2/10000000 := by
  have b := h.1 84
  rw [Newton.m84,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound85 (h : Root x) : |x 85 - (2961116)/10000000| ≤ 2/10000000 := by
  have b := h.1 85
  rw [Newton.m85,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound86 (h : Root x) : |x 86 - (-6848036)/10000000| ≤ 2/10000000 := by
  have b := h.1 86
  rw [Newton.m86,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound87 (h : Root x) : |x 87 - (-843174)/10000000| ≤ 2/10000000 := by
  have b := h.1 87
  rw [Newton.m87,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound88 (h : Root x) : |x 88 - (-5662946)/10000000| ≤ 2/10000000 := by
  have b := h.1 88
  rw [Newton.m88,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound89 (h : Root x) : |x 89 - (838939)/10000000| ≤ 2/10000000 := by
  have b := h.1 89
  rw [Newton.m89,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound90 (h : Root x) : |x 90 - (-6269714)/10000000| ≤ 2/10000000 := by
  have b := h.1 90
  rw [Newton.m90,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound91 (h : Root x) : |x 91 - (-2965351)/10000000| ≤ 2/10000000 := by
  have b := h.1 91
  rw [Newton.m91,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound92 (h : Root x) : |x 92 - (-3738531)/10000000| ≤ 2/10000000 := by
  have b := h.1 92
  rw [Newton.m92,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound93 (h : Root x) : |x 93 - (-5841747)/10000000| ≤ 2/10000000 := by
  have b := h.1 93
  rw [Newton.m93,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound94 (h : Root x) : |x 94 - (-4332933)/10000000| ≤ 2/10000000 := by
  have b := h.1 94
  rw [Newton.m94,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound95 (h : Root x) : |x 95 - (-3812913)/10000000| ≤ 2/10000000 := by
  have b := h.1 95
  rw [Newton.m95,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound96 (h : Root x) : |x 96 - (-1707120)/10000000| ≤ 2/10000000 := by
  have b := h.1 96
  rw [Newton.m96,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound97 (h : Root x) : |x 97 - (-6685229)/10000000| ≤ 2/10000000 := by
  have b := h.1 97
  rw [Newton.m97,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound98 (h : Root x) : |x 98 - (2143445)/10000000| ≤ 2/10000000 := by
  have b := h.1 98
  rw [Newton.m98,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound99 (h : Root x) : |x 99 - (-6567137)/10000000| ≤ 2/10000000 := by
  have b := h.1 99
  rw [Newton.m99,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound100 (h : Root x) : |x 100 - (112033)/10000000| ≤ 2/10000000 := by
  have b := h.1 100
  rw [Newton.m100,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound101 (h : Root x) : |x 101 - (-5723655)/10000000| ≤ 2/10000000 := by
  have b := h.1 101
  rw [Newton.m101,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound102 (h : Root x) : |x 102 - (6306244)/10000000| ≤ 2/10000000 := by
  have b := h.1 102
  rw [Newton.m102,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound103 (h : Root x) : |x 103 - (-2555166)/10000000| ≤ 2/10000000 := by
  have b := h.1 103
  rw [Newton.m103,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound104 (h : Root x) : |x 104 - (4418663)/10000000| ≤ 2/10000000 := by
  have b := h.1 104
  rw [Newton.m104,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound105 (h : Root x) : |x 105 - (-3487664)/10000000| ≤ 2/10000000 := by
  have b := h.1 105
  rw [Newton.m105,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound106 (h : Root x) : |x 106 - (843059)/10000000| ≤ 2/10000000 := by
  have b := h.1 106
  rw [Newton.m106,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound107 (h : Root x) : |x 107 - (2295653)/10000000| ≤ 2/10000000 := by
  have b := h.1 107
  rw [Newton.m107,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound108 (h : Root x) : |x 108 - (2384221)/10000000| ≤ 2/10000000 := by
  have b := h.1 108
  rw [Newton.m108,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound109 (h : Root x) : |x 109 - (544302)/10000000| ≤ 2/10000000 := by
  have b := h.1 109
  rw [Newton.m109,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound110 (h : Root x) : |x 110 - (-1315641)/10000000| ≤ 2/10000000 := by
  have b := h.1 110
  rw [Newton.m110,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound111 (h : Root x) : |x 111 - (2112601)/10000000| ≤ 2/10000000 := by
  have b := h.1 111
  rw [Newton.m111,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound112 (h : Root x) : |x 112 - (-2516811)/10000000| ≤ 2/10000000 := by
  have b := h.1 112
  rw [Newton.m112,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound113 (h : Root x) : |x 113 - (337144)/10000000| ≤ 2/10000000 := by
  have b := h.1 113
  rw [Newton.m113,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound114 (h : Root x) : |x 114 - (-1922408)/10000000| ≤ 2/10000000 := by
  have b := h.1 114
  rw [Newton.m114,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound115 (h : Root x) : |x 115 - (-1691689)/10000000| ≤ 2/10000000 := by
  have b := h.1 115
  rw [Newton.m115,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound116 (h : Root x) : |x 116 - (14372)/10000000| ≤ 2/10000000 := by
  have b := h.1 116
  rw [Newton.m116,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound117 (h : Root x) : |x 117 - (-2539251)/10000000| ≤ 2/10000000 := by
  have b := h.1 117
  rw [Newton.m117,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound118 (h : Root x) : |x 118 - (1928156)/10000000| ≤ 2/10000000 := by
  have b := h.1 118
  rw [Newton.m118,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem bound119 (h : Root x) : |x 119 - (-1573598)/10000000| ≤ 2/10000000 := by
  have b := h.1 119
  rw [Newton.m119,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]
theorem rangeSq (h : Root x) : 624/10000 ≤ x 120 ∧ x 120 ≤ 1 := by
  have b := h.1 120
  rw [Newton.m120,abs_le] at b
  constructor <;> linarith only [b.1,b.2]
end
end Cover23
