import Weights23
import Block23
import Rods23
namespace Cover23
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 72000000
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
  | 46 => (solution 92,solution 93)
  | 47 => (solution 94,solution 95)
  | 48 => (solution 96,solution 97)
  | 49 => (solution 98,solution 99)
  | 50 => (solution 100,solution 101)
  | 51 => (solution 102,solution 103)
  | 52 => (solution 104,solution 105)
  | 53 => (solution 106,solution 107)
  | 54 => (solution 108,solution 109)
  | 55 => (solution 110,solution 111)
  | 56 => (solution 112,solution 113)
  | 57 => (solution 114,solution 115)
  | 58 => (solution 116,solution 117)
  | 59 => (solution 118,solution 119)
  | _ => (1,0)
def ends (i : Fin 99) := ([(23, 0), (23, 1), (60, 0), (60, 14), (24, 1), (24, 2), (25, 2), (25, 3), (26, 3), (26, 4), (27, 4), (27, 5), (28, 5), (28, 6), (29, 6), (29, 7), (30, 7), (30, 8), (31, 8), (31, 9), (32, 9), (32, 10), (33, 10), (33, 11), (34, 11), (34, 12), (35, 12), (35, 13), (36, 13), (36, 14), (37, 0), (37, 15), (37, 21), (38, 1), (38, 2), (38, 15), (39, 3), (39, 15), (39, 16), (40, 4), (40, 5), (40, 16), (41, 5), (41, 16), (41, 17), (42, 6), (42, 7), (42, 17), (43, 7), (43, 8), (43, 18), (44, 7), (44, 17), (44, 18), (45, 8), (45, 9), (45, 18), (46, 9), (46, 10), (46, 19), (47, 9), (47, 18), (47, 19), (48, 10), (48, 11), (48, 19), (49, 11), (49, 12), (49, 20), (50, 11), (50, 19), (50, 20), (51, 13), (51, 14), (51, 21), (52, 13), (52, 20), (52, 21), (53, 15), (53, 16), (53, 22), (54, 15), (54, 21), (54, 22), (55, 16), (55, 17), (55, 22), (56, 17), (56, 18), (56, 22), (57, 18), (57, 19), (57, 22), (58, 19), (58, 20), (58, 22), (59, 20), (59, 21), (59, 22)] : List (ℕ × ℕ))[i.val]?.getD (0,0)
def vec (Y : Frame) (i : Fin 99) := Y (ends i).1 - Y (ends i).2
def arc (Y : Frame) (i : Fin 14) := Y (23+i.val)
theorem activeR (i : Fin 99) : DiskCover.sq (vec X i) = solution 120 := by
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
  · exact rod68 root
  · exact rod69 root
  · exact rod70 root
  · exact rod71 root
  · exact rod72 root
  · exact rod73 root
  · exact rod74 root
  · exact rod75 root
  · exact rod76 root
  · exact rod77 root
  · exact rod78 root
  · exact rod79 root
  · exact rod80 root
  · exact rod81 root
  · exact rod82 root
  · exact rod83 root
  · exact rod84 root
  · exact rod85 root
  · exact rod86 root
  · exact rod87 root
  · exact rod88 root
  · exact rod89 root
  · exact rod90 root
  · exact rod91 root
  · exact rod92 root
  · exact rod93 root
  · exact rod94 root
  · exact rod95 root
  · exact rod96 root
  · exact rod97 root
  · exact rod98 root
theorem activeA (i : Fin 14) : DiskCover.sq (arc X i) = 1 := by
  fin_cases i
  · exact sphere0 root
  · exact sphere1 root
  · exact sphere2 root
  · exact sphere3 root
  · exact sphere4 root
  · exact sphere5 root
  · exact sphere6 root
  · exact sphere7 root
  · exact sphere8 root
  · exact sphere9 root
  · exact sphere10 root
  · exact sphere11 root
  · exact sphere12 root
  · exact sphere13 root
theorem expand99 (f : Fin 99 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [← add_assoc]
  rfl
theorem expand14 (f : Fin 14 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [← add_assoc]
  rfl
theorem narrow {i : Fin 234} {a : ℤ} (h : numerator i = a) :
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
theorem rodClose {w t : ℝ} (h : |w-t| ≤ 1/10^65) (q : |t| ≤ 1/20) :
    Close (w-4*Independent23.Stress.budget) (t-4*Independent23.Stress.budget) ∧ Close (16*w) (16*t) := by
  unfold Close Independent23.Stress.budget
  simp only [abs_le] at *
  constructor <;> constructor <;> constructor <;> linarith
theorem rimClose {w t : ℝ} (h : |w-t| ≤ 1/10^65) (q : |t| ≤ 1/20) :
    Close (-(w+(6/125:ℝ)^2/40)) (-(t+(6/125:ℝ)^2/40)) ∧ Close (1/10) (1/10) := by
  unfold Close
  simp only [abs_le] at *
  constructor <;> constructor <;> constructor <;> linarith
#print axioms activeR
#print axioms activeA
end
end Cover23
