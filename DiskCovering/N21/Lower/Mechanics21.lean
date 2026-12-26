import DiskCovering.N21.Lower.Weights21
import DiskCovering.N21.Lower.BlockBound
import DiskCovering.N21.Upper.Rods21
namespace Cover21
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
abbrev Frame := ℕ → P
def X : Frame
  | 0 => (solution 0,solution 1)
  | 1 => (solution 2,solution 3)
  | 2 => (solution 4,solution 5)
  | 3 => (solution 6,solution 7)
  | 4 => (solution 8,solution 9)
  | 5 => (solution 10,solution 11)
  | 6 => (solution 12,solution 13)
  | 7 => (solution 14,solution 15)
  | 8 => (solution 16,solution 17)
  | 9 => (solution 18,solution 19)
  | 10 => (solution 20,solution 21)
  | 11 => (solution 22,solution 23)
  | 12 => (solution 24,solution 25)
  | 13 => (solution 26,solution 27)
  | 14 => (solution 28,solution 29)
  | 15 => (solution 30,solution 31)
  | 16 => (solution 32,solution 33)
  | 17 => (solution 34,solution 35)
  | 18 => (solution 36,solution 37)
  | 19 => (solution 38,solution 39)
  | 20 => (solution 40,solution 41)
  | 21 => (solution 42,solution 43)
  | 22 => (solution 44,solution 45)
  | 23 => (solution 46,solution 47)
  | 24 => (solution 48,solution 49)
  | 25 => (solution 50,solution 51)
  | 26 => (solution 52,solution 53)
  | 27 => (solution 54,solution 55)
  | 28 => (solution 56,solution 57)
  | 29 => (solution 58,solution 59)
  | 30 => (solution 60,solution 61)
  | 31 => (solution 62,solution 63)
  | 32 => (solution 64,solution 65)
  | 33 => (solution 66,solution 67)
  | 34 => (solution 68,solution 69)
  | 35 => (solution 70,solution 71)
  | 36 => (solution 72,solution 73)
  | 37 => (solution 74,solution 75)
  | 38 => (solution 76,solution 77)
  | 39 => (solution 78,solution 79)
  | 40 => (solution 80,solution 81)
  | 41 => (solution 82,solution 83)
  | 42 => (solution 84,solution 85)
  | 43 => (solution 86,solution 87)
  | 44 => (solution 88,solution 89)
  | 45 => (solution 90,solution 91)
  | _ => (1,0)
def ends (i : Fin 68) := ([(20, 0), (20, 1), (46, 0), (46, 10), (21, 1), (21, 2), (22, 2), (22, 3), (23, 3), (23, 4), (24, 4), (24, 5), (25, 5), (25, 6), (26, 6), (26, 19), (27, 7), (27, 8), (28, 7), (28, 18), (29, 8), (29, 9), (30, 9), (30, 10), (31, 18), (31, 19), (32, 0), (32, 1), (32, 14), (33, 2), (33, 3), (33, 15), (34, 2), (34, 14), (34, 15), (35, 4), (35, 11), (35, 15), (36, 5), (36, 6), (36, 11), (37, 6), (37, 11), (37, 17), (38, 6), (38, 17), (38, 19), (39, 7), (39, 8), (39, 12), (40, 8), (40, 12), (40, 13), (41, 9), (41, 10), (41, 13), (42, 11), (42, 16), (42, 17), (43, 12), (43, 13), (43, 16), (44, 12), (44, 17), (44, 18), (45, 14), (45, 15), (45, 16)] : List (ℕ × ℕ))[i.val]?.getD (0,0)
def vec (Y : Frame) (i : Fin 68) := Y (ends i).1 - Y (ends i).2
def arc (Y : Frame) (i : Fin 12) := Y (20+i.val)
theorem activeR (i : Fin 68) : DiskCover.sq (vec X i) = solution 92 := by
  fin_cases i
  · exact rod0 root
  · exact rod1 root
  · exact rod2 root
  · exact rod3 root
  · exact rod4 root
  · exact rod5 root
  · exact rod6 root
  · exact rod7 root
  · exact rod8 root
  · exact rod9 root
  · exact rod10 root
  · exact rod11 root
  · exact rod12 root
  · exact rod13 root
  · exact rod14 root
  · exact rod15 root
  · exact rod16 root
  · exact rod17 root
  · exact rod18 root
  · exact rod19 root
  · exact rod20 root
  · exact rod21 root
  · exact rod22 root
  · exact rod23 root
  · exact rod24 root
  · exact rod25 root
  · exact rod26 root
  · exact rod27 root
  · exact rod28 root
  · exact rod29 root
  · exact rod30 root
  · exact rod31 root
  · exact rod32 root
  · exact rod33 root
  · exact rod34 root
  · exact rod35 root
  · exact rod36 root
  · exact rod37 root
  · exact rod38 root
  · exact rod39 root
  · exact rod40 root
  · exact rod41 root
  · exact rod42 root
  · exact rod43 root
  · exact rod44 root
  · exact rod45 root
  · exact rod46 root
  · exact rod47 root
  · exact rod48 root
  · exact rod49 root
  · exact rod50 root
  · exact rod51 root
  · exact rod52 root
  · exact rod53 root
  · exact rod54 root
  · exact rod55 root
  · exact rod56 root
  · exact rod57 root
  · exact rod58 root
  · exact rod59 root
  · exact rod60 root
  · exact rod61 root
  · exact rod62 root
  · exact rod63 root
  · exact rod64 root
  · exact rod65 root
  · exact rod66 root
  · exact rod67 root
theorem activeA (i : Fin 12) : DiskCover.sq (arc X i) = 1 := by
  fin_cases i
  · exact sphere1 root
  · exact sphere2 root
  · exact sphere3 root
  · exact sphere4 root
  · exact sphere5 root
  · exact sphere6 root
  · exact sphere7 root
  · exact sphere10 root
  · exact sphere9 root
  · exact sphere11 root
  · exact sphere12 root
  · exact sphere8 root
theorem expand68 (f : Fin 68 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [← add_assoc]
  rfl
theorem expand12 (f : Fin 12 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [← add_assoc]
  rfl
theorem narrow {i : Fin 173} {a : ℤ} (h : numerator i = a) :
    |solution i - (a:ℝ)/10^88| ≤ 1/10^65 := by
  have u := root.1 i
  rw [mid,h] at u
  exact u
theorem subClose {x y a b : ℝ} (h : |x-a| ≤ 1/10^65) (g : |y-b| ≤ 1/10^65)
    (q : |a-b| ≤ 2) : Close (x-y) (a-b) := by
  refine ⟨abs_le.mpr ?_,q⟩
  constructor <;> linarith [abs_le.mp h, abs_le.mp g]
theorem oneClose {x a : ℝ} (h : |x-a| ≤ 1/10^65) (q : |a| ≤ 2) : Close x a :=
  ⟨h.trans (by norm_num),q⟩
#print axioms activeR
#print axioms activeA
end
end Cover21
