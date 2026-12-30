import Weights24
import Block24
import Rods24
namespace Cover24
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
  | _ => (1,0)
def ends (i : Fin 90) := ([(23, 0), (23, 1), (24, 0), (24, 14), (25, 1), (25, 2), (26, 2), (26, 3), (27, 3), (27, 4), (28, 4), (28, 5), (29, 5), (29, 6), (30, 6), (30, 7), (57, 7), (57, 8), (31, 8), (31, 9), (32, 9), (32, 10), (33, 10), (33, 11), (34, 11), (34, 12), (35, 12), (35, 13), (36, 13), (36, 14), (37, 0), (37, 1), (37, 15), (38, 0), (38, 14), (38, 15), (39, 1), (39, 2), (39, 16), (40, 1), (40, 15), (40, 16), (41, 3), (41, 16), (41, 17), (42, 4), (42, 5), (42, 17), (43, 5), (43, 17), (43, 18), (44, 6), (44, 7), (44, 18), (45, 8), (45, 9), (45, 19), (46, 10), (46, 11), (46, 20), (47, 10), (47, 19), (47, 20), (48, 12), (48, 20), (48, 21), (49, 13), (49, 14), (49, 21), (50, 14), (50, 15), (50, 21), (51, 15), (51, 16), (51, 22), (52, 15), (52, 21), (52, 22), (53, 16), (53, 17), (53, 22), (54, 17), (54, 18), (54, 22), (55, 19), (55, 20), (55, 22), (56, 20), (56, 21), (56, 22)] : List (ℕ × ℕ))[i.val]?.getD (0,0)
def vec (Y : Frame) (i : Fin 90) := Y (ends i).1 - Y (ends i).2
def arc (Y : Frame) (i : Fin 14) := Y (23+i.val)
theorem activeR (i : Fin 90) : DiskCover.sq (vec X i) = solution 114 := by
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
end
end Cover24
