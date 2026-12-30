import E24Polys
import Arc21

namespace Cover24
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {x : Z}

def centers (x : Z) : Fin 24 → P
  | 0 => (x 16, x 17)
  | 1 => (x 18, x 19)
  | 2 => (x 20, x 21)
  | 3 => (x 22, x 23)
  | 4 => (x 24, x 25)
  | 5 => (x 26, x 27)
  | 6 => (x 28, x 29)
  | 7 => (x 0, x 1)
  | 8 => (x 2, x 3)
  | 9 => (x 4, x 5)
  | 10 => (x 6, x 7)
  | 11 => (x 8, x 9)
  | 12 => (x 10, x 11)
  | 13 => (x 12, x 13)
  | 14 => (x 14, x 15)
  | 15 => (x 30, x 31)
  | 16 => (x 32, x 33)
  | 17 => (x 34, x 35)
  | 18 => (x 36, x 37)
  | 19 => ((4474914/10000000), (0/10000000))
  | 20 => (x 38, x 39)
  | 21 => (x 40, x 41)
  | 22 => (x 42, x 43)
  | _ => (x 44, x 45)
def corners (x : Z) : Fin 15 → P
  | 0 => (1, 0)
  | 1 => (x 62, x 63)
  | 2 => (x 64, x 65)
  | 3 => (x 66, x 67)
  | 4 => (x 68, x 69)
  | 5 => (x 70, x 71)
  | 6 => (x 72, x 73)
  | 7 => (x 48, x 49)
  | 8 => (x 46, x 47)
  | 9 => (x 50, x 51)
  | 10 => (x 52, x 53)
  | 11 => (x 54, x 55)
  | 12 => (x 56, x 57)
  | 13 => (x 58, x 59)
  | _ => (x 60, x 61)
def faces (x : Z) : Fin 31 → P
  | 0 => (x 102, x 103)
  | 1 => (x 106, x 107)
  | 2 => (x 108, x 109)
  | 3 => ((2260660/10000000), (-904206/10000000))
  | 4 => ((2260660/10000000), (904206/10000000))
  | 5 => (x 110, x 111)
  | 6 => (x 112, x 113)
  | 7 => (x 104, x 105)
  | 8 => (x 74, x 75)
  | 9 => (x 80, x 81)
  | 10 => (x 78, x 79)
  | 11 => ((-3868787/10000000), (-5647059/10000000))
  | 12 => (x 82, x 83)
  | 13 => ((-432942/10000000), (-6631018/10000000))
  | 14 => (x 84, x 85)
  | 15 => (x 86, x 87)
  | 16 => ((4606850/10000000), (-4986518/10000000))
  | 17 => (x 88, x 89)
  | 18 => ((5914290/10000000), (-1925757/10000000))
  | 19 => ((6808111/10000000), (0/10000000))
  | 20 => ((5914290/10000000), (1925757/10000000))
  | 21 => (x 90, x 91)
  | 22 => ((4606850/10000000), (4986518/10000000))
  | 23 => (x 94, x 95)
  | 24 => (x 92, x 93)
  | 25 => ((-432942/10000000), (6631018/10000000))
  | 26 => (x 96, x 97)
  | 27 => ((-3868787/10000000), (5647059/10000000))
  | 28 => (x 98, x 99)
  | 29 => (x 100, x 101)
  | _ => (x 76, x 77)
private theorem near_mid (h : Root x) (i : Fin 219) (a : ℤ)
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

theorem bound0 (h : Root x) : |x 0 - (-8881396)/10000000| ≤ 2/10000000 :=
  near_mid h 0 (-8881396) (by decide +kernel)
theorem bound1 (h : Root x) : |x 1 - (0)/10000000| ≤ 2/10000000 :=
  near_mid h 1 (0) (by decide +kernel)
theorem bound2 (h : Root x) : |x 2 - (-7476983)/10000000| ≤ 2/10000000 :=
  near_mid h 2 (-7476983) (by decide +kernel)
theorem bound3 (h : Root x) : |x 3 - (-3267167)/10000000| ≤ 2/10000000 :=
  near_mid h 3 (-3267167) (by decide +kernel)
theorem bound4 (h : Root x) : |x 4 - (-6090482)/10000000| ≤ 2/10000000 :=
  near_mid h 4 (-6090482) (by decide +kernel)
theorem bound5 (h : Root x) : |x 5 - (-6644288)/10000000| ≤ 2/10000000 :=
  near_mid h 5 (-6644288) (by decide +kernel)
theorem bound6 (h : Root x) : |x 6 - (-2606904)/10000000| ≤ 2/10000000 :=
  near_mid h 6 (-2606904) (by decide +kernel)
theorem bound7 (h : Root x) : |x 7 - (-7729855)/10000000| ≤ 2/10000000 :=
  near_mid h 7 (-7729855) (by decide +kernel)
theorem bound8 (h : Root x) : |x 8 - (729218)/10000000| ≤ 2/10000000 :=
  near_mid h 8 (729218) (by decide +kernel)
theorem bound9 (h : Root x) : |x 9 - (-8771797)/10000000| ≤ 2/10000000 :=
  near_mid h 9 (-8771797) (by decide +kernel)
theorem bound10 (h : Root x) : |x 10 - (4035882)/10000000| ≤ 2/10000000 :=
  near_mid h 10 (4035882) (by decide +kernel)
theorem bound11 (h : Root x) : |x 11 - (-7265366)/10000000| ≤ 2/10000000 :=
  near_mid h 11 (-7265366) (by decide +kernel)
theorem bound12 (h : Root x) : |x 12 - (6943779)/10000000| ≤ 2/10000000 :=
  near_mid h 12 (6943779) (by decide +kernel)
theorem bound13 (h : Root x) : |x 13 - (-5227170)/10000000| ≤ 2/10000000 :=
  near_mid h 13 (-5227170) (by decide +kernel)
theorem bound14 (h : Root x) : |x 14 - (8314221)/10000000| ≤ 2/10000000 :=
  near_mid h 14 (8314221) (by decide +kernel)
theorem bound15 (h : Root x) : |x 15 - (-1781976)/10000000| ≤ 2/10000000 :=
  near_mid h 15 (-1781976) (by decide +kernel)
theorem bound16 (h : Root x) : |x 16 - (8314221)/10000000| ≤ 2/10000000 :=
  near_mid h 16 (8314221) (by decide +kernel)
theorem bound17 (h : Root x) : |x 17 - (1781976)/10000000| ≤ 2/10000000 :=
  near_mid h 17 (1781976) (by decide +kernel)
theorem bound18 (h : Root x) : |x 18 - (6943779)/10000000| ≤ 2/10000000 :=
  near_mid h 18 (6943779) (by decide +kernel)
theorem bound19 (h : Root x) : |x 19 - (5227170)/10000000| ≤ 2/10000000 :=
  near_mid h 19 (5227170) (by decide +kernel)
theorem bound20 (h : Root x) : |x 20 - (4035882)/10000000| ≤ 2/10000000 :=
  near_mid h 20 (4035882) (by decide +kernel)
theorem bound21 (h : Root x) : |x 21 - (7265366)/10000000| ≤ 2/10000000 :=
  near_mid h 21 (7265366) (by decide +kernel)
theorem bound22 (h : Root x) : |x 22 - (729218)/10000000| ≤ 2/10000000 :=
  near_mid h 22 (729218) (by decide +kernel)
theorem bound23 (h : Root x) : |x 23 - (8771797)/10000000| ≤ 2/10000000 :=
  near_mid h 23 (8771797) (by decide +kernel)
theorem bound24 (h : Root x) : |x 24 - (-2606904)/10000000| ≤ 2/10000000 :=
  near_mid h 24 (-2606904) (by decide +kernel)
theorem bound25 (h : Root x) : |x 25 - (7729855)/10000000| ≤ 2/10000000 :=
  near_mid h 25 (7729855) (by decide +kernel)
theorem bound26 (h : Root x) : |x 26 - (-6090482)/10000000| ≤ 2/10000000 :=
  near_mid h 26 (-6090482) (by decide +kernel)
theorem bound27 (h : Root x) : |x 27 - (6644288)/10000000| ≤ 2/10000000 :=
  near_mid h 27 (6644288) (by decide +kernel)
theorem bound28 (h : Root x) : |x 28 - (-7476983)/10000000| ≤ 2/10000000 :=
  near_mid h 28 (-7476983) (by decide +kernel)
theorem bound29 (h : Root x) : |x 29 - (3267167)/10000000| ≤ 2/10000000 :=
  near_mid h 29 (3267167) (by decide +kernel)
theorem bound30 (h : Root x) : |x 30 - (-4371991)/10000000| ≤ 2/10000000 :=
  near_mid h 30 (-4371991) (by decide +kernel)
theorem bound31 (h : Root x) : |x 31 - (0)/10000000| ≤ 2/10000000 :=
  near_mid h 31 (0) (by decide +kernel)
theorem bound32 (h : Root x) : |x 32 - (-3013082)/10000000| ≤ 2/10000000 :=
  near_mid h 32 (-3013082) (by decide +kernel)
theorem bound33 (h : Root x) : |x 33 - (-3367111)/10000000| ≤ 2/10000000 :=
  near_mid h 33 (-3367111) (by decide +kernel)
theorem bound34 (h : Root x) : |x 34 - (497930)/10000000| ≤ 2/10000000 :=
  near_mid h 34 (497930) (by decide +kernel)
theorem bound35 (h : Root x) : |x 35 - (-4380013)/10000000| ≤ 2/10000000 :=
  near_mid h 35 (-4380013) (by decide +kernel)
theorem bound36 (h : Root x) : |x 36 - (3684846)/10000000| ≤ 2/10000000 :=
  near_mid h 36 (3684846) (by decide +kernel)
theorem bound37 (h : Root x) : |x 37 - (-2825716)/10000000| ≤ 2/10000000 :=
  near_mid h 37 (-2825716) (by decide +kernel)
theorem bound38 (h : Root x) : |x 38 - (3684846)/10000000| ≤ 2/10000000 :=
  near_mid h 38 (3684846) (by decide +kernel)
theorem bound39 (h : Root x) : |x 39 - (2825716)/10000000| ≤ 2/10000000 :=
  near_mid h 39 (2825716) (by decide +kernel)
theorem bound40 (h : Root x) : |x 40 - (497930)/10000000| ≤ 2/10000000 :=
  near_mid h 40 (497930) (by decide +kernel)
theorem bound41 (h : Root x) : |x 41 - (4380013)/10000000| ≤ 2/10000000 :=
  near_mid h 41 (4380013) (by decide +kernel)
theorem bound42 (h : Root x) : |x 42 - (-3013082)/10000000| ≤ 2/10000000 :=
  near_mid h 42 (-3013082) (by decide +kernel)
theorem bound43 (h : Root x) : |x 43 - (3367111)/10000000| ≤ 2/10000000 :=
  near_mid h 43 (3367111) (by decide +kernel)
theorem bound44 (h : Root x) : |x 44 - (46405)/10000000| ≤ 2/10000000 :=
  near_mid h 44 (46405) (by decide +kernel)
theorem bound45 (h : Root x) : |x 45 - (0)/10000000| ≤ 2/10000000 :=
  near_mid h 45 (0) (by decide +kernel)
theorem bound46 (h : Root x) : |x 46 - (-9731686)/10000000| ≤ 2/10000000 :=
  near_mid h 46 (-9731686) (by decide +kernel)
theorem bound47 (h : Root x) : |x 47 - (-2300934)/10000000| ≤ 2/10000000 :=
  near_mid h 47 (-2300934) (by decide +kernel)
theorem bound48 (h : Root x) : |x 48 - (-9731686)/10000000| ≤ 2/10000000 :=
  near_mid h 48 (-9731686) (by decide +kernel)
theorem bound49 (h : Root x) : |x 49 - (2300934)/10000000| ≤ 2/10000000 :=
  near_mid h 49 (2300934) (by decide +kernel)
theorem bound50 (h : Root x) : |x 50 - (-8299680)/10000000| ≤ 2/10000000 :=
  near_mid h 50 (-8299680) (by decide +kernel)
theorem bound51 (h : Root x) : |x 51 - (-5578111)/10000000| ≤ 2/10000000 :=
  near_mid h 51 (-5578111) (by decide +kernel)
theorem bound52 (h : Root x) : |x 52 - (-4836546)/10000000| ≤ 2/10000000 :=
  near_mid h 52 (-4836546) (by decide +kernel)
theorem bound53 (h : Root x) : |x 53 - (-8752590)/10000000| ≤ 2/10000000 :=
  near_mid h 53 (-8752590) (by decide +kernel)
theorem bound54 (h : Root x) : |x 54 - (-1452046)/10000000| ≤ 2/10000000 :=
  near_mid h 54 (-1452046) (by decide +kernel)
theorem bound55 (h : Root x) : |x 55 - (-9894016)/10000000| ≤ 2/10000000 :=
  near_mid h 55 (-9894016) (by decide +kernel)
theorem bound56 (h : Root x) : |x 56 - (3065844)/10000000| ≤ 2/10000000 :=
  near_mid h 56 (3065844) (by decide +kernel)
theorem bound57 (h : Root x) : |x 57 - (-9518435)/10000000| ≤ 2/10000000 :=
  near_mid h 57 (-9518435) (by decide +kernel)
theorem bound58 (h : Root x) : |x 58 - (6461304)/10000000| ≤ 2/10000000 :=
  near_mid h 58 (6461304) (by decide +kernel)
theorem bound59 (h : Root x) : |x 59 - (-7632270)/10000000| ≤ 2/10000000 :=
  near_mid h 59 (-7632270) (by decide +kernel)
theorem bound60 (h : Root x) : |x 60 - (9121615)/10000000| ≤ 2/10000000 :=
  near_mid h 60 (9121615) (by decide +kernel)
theorem bound61 (h : Root x) : |x 61 - (-4098310)/10000000| ≤ 2/10000000 :=
  near_mid h 61 (-4098310) (by decide +kernel)
theorem bound62 (h : Root x) : |x 62 - (9121615)/10000000| ≤ 2/10000000 :=
  near_mid h 62 (9121615) (by decide +kernel)
theorem bound63 (h : Root x) : |x 63 - (4098310)/10000000| ≤ 2/10000000 :=
  near_mid h 63 (4098310) (by decide +kernel)
theorem bound64 (h : Root x) : |x 64 - (6461304)/10000000| ≤ 2/10000000 :=
  near_mid h 64 (6461304) (by decide +kernel)
theorem bound65 (h : Root x) : |x 65 - (7632270)/10000000| ≤ 2/10000000 :=
  near_mid h 65 (7632270) (by decide +kernel)
theorem bound66 (h : Root x) : |x 66 - (3065844)/10000000| ≤ 2/10000000 :=
  near_mid h 66 (3065844) (by decide +kernel)
theorem bound67 (h : Root x) : |x 67 - (9518435)/10000000| ≤ 2/10000000 :=
  near_mid h 67 (9518435) (by decide +kernel)
theorem bound68 (h : Root x) : |x 68 - (-1452046)/10000000| ≤ 2/10000000 :=
  near_mid h 68 (-1452046) (by decide +kernel)
theorem bound69 (h : Root x) : |x 69 - (9894016)/10000000| ≤ 2/10000000 :=
  near_mid h 69 (9894016) (by decide +kernel)
theorem bound70 (h : Root x) : |x 70 - (-4836546)/10000000| ≤ 2/10000000 :=
  near_mid h 70 (-4836546) (by decide +kernel)
theorem bound71 (h : Root x) : |x 71 - (8752590)/10000000| ≤ 2/10000000 :=
  near_mid h 71 (8752590) (by decide +kernel)
theorem bound72 (h : Root x) : |x 72 - (-8299680)/10000000| ≤ 2/10000000 :=
  near_mid h 72 (-8299680) (by decide +kernel)
theorem bound73 (h : Root x) : |x 73 - (5578111)/10000000| ≤ 2/10000000 :=
  near_mid h 73 (5578111) (by decide +kernel)
theorem bound74 (h : Root x) : |x 74 - (-6626693)/10000000| ≤ 2/10000000 :=
  near_mid h 74 (-6626693) (by decide +kernel)
theorem bound75 (h : Root x) : |x 75 - (-966233)/10000000| ≤ 2/10000000 :=
  near_mid h 75 (-966233) (by decide +kernel)
theorem bound76 (h : Root x) : |x 76 - (-6626693)/10000000| ≤ 2/10000000 :=
  near_mid h 76 (-6626693) (by decide +kernel)
theorem bound77 (h : Root x) : |x 77 - (966233)/10000000| ≤ 2/10000000 :=
  near_mid h 77 (966233) (by decide +kernel)
theorem bound78 (h : Root x) : |x 78 - (-5267785)/10000000| ≤ 2/10000000 :=
  near_mid h 78 (-5267785) (by decide +kernel)
theorem bound79 (h : Root x) : |x 79 - (-4333344)/10000000| ≤ 2/10000000 :=
  near_mid h 79 (-4333344) (by decide +kernel)
theorem bound80 (h : Root x) : |x 80 - (-5222280)/10000000| ≤ 2/10000000 :=
  near_mid h 80 (-5222280) (by decide +kernel)
theorem bound81 (h : Root x) : |x 81 - (-2300934)/10000000| ≤ 2/10000000 :=
  near_mid h 81 (-2300934) (by decide +kernel)
theorem bound82 (h : Root x) : |x 82 - (-1711268)/10000000| ≤ 2/10000000 :=
  near_mid h 82 (-1711268) (by decide +kernel)
theorem bound83 (h : Root x) : |x 83 - (-5446190)/10000000| ≤ 2/10000000 :=
  near_mid h 83 (-5446190) (by decide +kernel)
theorem bound84 (h : Root x) : |x 84 - (1699256)/10000000| ≤ 2/10000000 :=
  near_mid h 84 (1699256) (by decide +kernel)
theorem bound85 (h : Root x) : |x 85 - (-6518729)/10000000| ≤ 2/10000000 :=
  near_mid h 85 (-6518729) (by decide +kernel)
theorem bound86 (h : Root x) : |x 86 - (2834557)/10000000| ≤ 2/10000000 :=
  near_mid h 86 (2834557) (by decide +kernel)
theorem bound87 (h : Root x) : |x 87 - (-5126650)/10000000| ≤ 2/10000000 :=
  near_mid h 87 (-5126650) (by decide +kernel)
theorem bound88 (h : Root x) : |x 88 - (6136386)/10000000| ≤ 2/10000000 :=
  near_mid h 88 (6136386) (by decide +kernel)
theorem bound89 (h : Root x) : |x 89 - (-2910836)/10000000| ≤ 2/10000000 :=
  near_mid h 89 (-2910836) (by decide +kernel)
theorem bound90 (h : Root x) : |x 90 - (6136386)/10000000| ≤ 2/10000000 :=
  near_mid h 90 (6136386) (by decide +kernel)
theorem bound91 (h : Root x) : |x 91 - (2910836)/10000000| ≤ 2/10000000 :=
  near_mid h 91 (2910836) (by decide +kernel)
theorem bound92 (h : Root x) : |x 92 - (1699256)/10000000| ≤ 2/10000000 :=
  near_mid h 92 (1699256) (by decide +kernel)
theorem bound93 (h : Root x) : |x 93 - (6518729)/10000000| ≤ 2/10000000 :=
  near_mid h 93 (6518729) (by decide +kernel)
theorem bound94 (h : Root x) : |x 94 - (2834557)/10000000| ≤ 2/10000000 :=
  near_mid h 94 (2834557) (by decide +kernel)
theorem bound95 (h : Root x) : |x 95 - (5126650)/10000000| ≤ 2/10000000 :=
  near_mid h 95 (5126650) (by decide +kernel)
theorem bound96 (h : Root x) : |x 96 - (-1711268)/10000000| ≤ 2/10000000 :=
  near_mid h 96 (-1711268) (by decide +kernel)
theorem bound97 (h : Root x) : |x 97 - (5446190)/10000000| ≤ 2/10000000 :=
  near_mid h 97 (5446190) (by decide +kernel)
theorem bound98 (h : Root x) : |x 98 - (-5267785)/10000000| ≤ 2/10000000 :=
  near_mid h 98 (-5267785) (by decide +kernel)
theorem bound99 (h : Root x) : |x 99 - (4333344)/10000000| ≤ 2/10000000 :=
  near_mid h 99 (4333344) (by decide +kernel)
theorem bound100 (h : Root x) : |x 100 - (-5222280)/10000000| ≤ 2/10000000 :=
  near_mid h 100 (-5222280) (by decide +kernel)
theorem bound101 (h : Root x) : |x 101 - (2300934)/10000000| ≤ 2/10000000 :=
  near_mid h 101 (2300934) (by decide +kernel)
theorem bound102 (h : Root x) : |x 102 - (-2162793)/10000000| ≤ 2/10000000 :=
  near_mid h 102 (-2162793) (by decide +kernel)
theorem bound103 (h : Root x) : |x 103 - (-1066177)/10000000| ≤ 2/10000000 :=
  near_mid h 103 (-1066177) (by decide +kernel)
theorem bound104 (h : Root x) : |x 104 - (-2162793)/10000000| ≤ 2/10000000 :=
  near_mid h 104 (-2162793) (by decide +kernel)
theorem bound105 (h : Root x) : |x 105 - (1066177)/10000000| ≤ 2/10000000 :=
  near_mid h 105 (1066177) (by decide +kernel)
theorem bound106 (h : Root x) : |x 106 - (-803884)/10000000| ≤ 2/10000000 :=
  near_mid h 106 (-803884) (by decide +kernel)
theorem bound107 (h : Root x) : |x 107 - (-2300934)/10000000| ≤ 2/10000000 :=
  near_mid h 107 (-2300934) (by decide +kernel)
theorem bound108 (h : Root x) : |x 108 - (1348220)/10000000| ≤ 2/10000000 :=
  near_mid h 108 (1348220) (by decide +kernel)
theorem bound109 (h : Root x) : |x 109 - (-2079079)/10000000| ≤ 2/10000000 :=
  near_mid h 109 (-2079079) (by decide +kernel)
theorem bound110 (h : Root x) : |x 110 - (1348220)/10000000| ≤ 2/10000000 :=
  near_mid h 110 (1348220) (by decide +kernel)
theorem bound111 (h : Root x) : |x 111 - (2079079)/10000000| ≤ 2/10000000 :=
  near_mid h 111 (2079079) (by decide +kernel)
theorem bound112 (h : Root x) : |x 112 - (-803884)/10000000| ≤ 2/10000000 :=
  near_mid h 112 (-803884) (by decide +kernel)
theorem bound113 (h : Root x) : |x 113 - (2300934)/10000000| ≤ 2/10000000 :=
  near_mid h 113 (2300934) (by decide +kernel)
theorem rangeSq (h : Root x) : 60172/1000000 ≤ x 114 ∧ x 114 ≤ 1 := by
  have b := h.1 114
  rw [mid, show numerator 114 = 601728995754008863790583220168667137014527024604146031762044789413206046564972385417382 by rfl,abs_le] at b
  constructor <;> linarith only [b.1,b.2]
end
end Cover24
