import E23Input
namespace Cover23
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 72000000
set_option maxRecDepth 20000
variable {z : Z}
theorem rod0 (h : Root z) : d (z 46,z 47) (z 0,z 1) = z 120 := by
  have e : F z 0 = 0 := congrFun h.2 (0 : Fin 234)
  change (-1) * z 120 + (1) * z 0 * z 0 + (-2) * z 0 * z 46 + (1) * z 46 * z 46 + (1) * z 1 * z 1 + (-2) * z 1 * z 47 + (1) * z 47 * z 47 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod1 (h : Root z) : d (z 46,z 47) (z 2,z 3) = z 120 := by
  have e : F z 1 = 0 := congrFun h.2 (1 : Fin 234)
  change (-1) * z 120 + (1) * z 2 * z 2 + (-2) * z 2 * z 46 + (1) * z 46 * z 46 + (1) * z 3 * z 3 + (-2) * z 3 * z 47 + (1) * z 47 * z 47 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod2 (h : Root z) : d ((1,0) : P) (z 0,z 1) = z 120 := by
  have e : F z 2 = 0 := congrFun h.2 (2 : Fin 234)
  change (-1) * z 120 + (1) * z 0 * z 0 + (-2) * z 0 + (1) + (1) * z 1 * z 1 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod3 (h : Root z) : d ((1,0) : P) (z 28,z 29) = z 120 := by
  have e : F z 3 = 0 := congrFun h.2 (3 : Fin 234)
  change (-1) * z 120 + (1) * z 28 * z 28 + (-2) * z 28 + (1) + (1) * z 29 * z 29 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod4 (h : Root z) : d (z 48,z 49) (z 2,z 3) = z 120 := by
  have e : F z 4 = 0 := congrFun h.2 (4 : Fin 234)
  change (-1) * z 120 + (1) * z 2 * z 2 + (-2) * z 2 * z 48 + (1) * z 48 * z 48 + (1) * z 3 * z 3 + (-2) * z 3 * z 49 + (1) * z 49 * z 49 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod5 (h : Root z) : d (z 48,z 49) (z 4,z 5) = z 120 := by
  have e : F z 5 = 0 := congrFun h.2 (5 : Fin 234)
  change (-1) * z 120 + (1) * z 4 * z 4 + (-2) * z 4 * z 48 + (1) * z 48 * z 48 + (1) * z 5 * z 5 + (-2) * z 5 * z 49 + (1) * z 49 * z 49 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod6 (h : Root z) : d (z 50,z 51) (z 4,z 5) = z 120 := by
  have e : F z 6 = 0 := congrFun h.2 (6 : Fin 234)
  change (-1) * z 120 + (1) * z 4 * z 4 + (-2) * z 4 * z 50 + (1) * z 50 * z 50 + (1) * z 5 * z 5 + (-2) * z 5 * z 51 + (1) * z 51 * z 51 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod7 (h : Root z) : d (z 50,z 51) (z 6,z 7) = z 120 := by
  have e : F z 7 = 0 := congrFun h.2 (7 : Fin 234)
  change (-1) * z 120 + (1) * z 6 * z 6 + (-2) * z 6 * z 50 + (1) * z 50 * z 50 + (1) * z 7 * z 7 + (-2) * z 7 * z 51 + (1) * z 51 * z 51 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod8 (h : Root z) : d (z 52,z 53) (z 6,z 7) = z 120 := by
  have e : F z 8 = 0 := congrFun h.2 (8 : Fin 234)
  change (-1) * z 120 + (1) * z 6 * z 6 + (-2) * z 6 * z 52 + (1) * z 52 * z 52 + (1) * z 7 * z 7 + (-2) * z 7 * z 53 + (1) * z 53 * z 53 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod9 (h : Root z) : d (z 52,z 53) (z 8,z 9) = z 120 := by
  have e : F z 9 = 0 := congrFun h.2 (9 : Fin 234)
  change (-1) * z 120 + (1) * z 8 * z 8 + (-2) * z 8 * z 52 + (1) * z 52 * z 52 + (1) * z 9 * z 9 + (-2) * z 9 * z 53 + (1) * z 53 * z 53 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod10 (h : Root z) : d (z 54,z 55) (z 8,z 9) = z 120 := by
  have e : F z 10 = 0 := congrFun h.2 (10 : Fin 234)
  change (-1) * z 120 + (1) * z 8 * z 8 + (-2) * z 8 * z 54 + (1) * z 54 * z 54 + (1) * z 9 * z 9 + (-2) * z 9 * z 55 + (1) * z 55 * z 55 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod11 (h : Root z) : d (z 54,z 55) (z 10,z 11) = z 120 := by
  have e : F z 11 = 0 := congrFun h.2 (11 : Fin 234)
  change (-1) * z 120 + (1) * z 10 * z 10 + (-2) * z 10 * z 54 + (1) * z 54 * z 54 + (1) * z 11 * z 11 + (-2) * z 11 * z 55 + (1) * z 55 * z 55 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod12 (h : Root z) : d (z 56,z 57) (z 10,z 11) = z 120 := by
  have e : F z 12 = 0 := congrFun h.2 (12 : Fin 234)
  change (-1) * z 120 + (1) * z 10 * z 10 + (-2) * z 10 * z 56 + (1) * z 56 * z 56 + (1) * z 11 * z 11 + (-2) * z 11 * z 57 + (1) * z 57 * z 57 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod13 (h : Root z) : d (z 56,z 57) (z 12,z 13) = z 120 := by
  have e : F z 13 = 0 := congrFun h.2 (13 : Fin 234)
  change (-1) * z 120 + (1) * z 12 * z 12 + (-2) * z 12 * z 56 + (1) * z 56 * z 56 + (1) * z 13 * z 13 + (-2) * z 13 * z 57 + (1) * z 57 * z 57 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod14 (h : Root z) : d (z 58,z 59) (z 12,z 13) = z 120 := by
  have e : F z 14 = 0 := congrFun h.2 (14 : Fin 234)
  change (-1) * z 120 + (1) * z 12 * z 12 + (-2) * z 12 * z 58 + (1) * z 58 * z 58 + (1) * z 13 * z 13 + (-2) * z 13 * z 59 + (1) * z 59 * z 59 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod15 (h : Root z) : d (z 58,z 59) (z 14,z 15) = z 120 := by
  have e : F z 15 = 0 := congrFun h.2 (15 : Fin 234)
  change (-1) * z 120 + (1) * z 14 * z 14 + (-2) * z 14 * z 58 + (1) * z 58 * z 58 + (1) * z 15 * z 15 + (-2) * z 15 * z 59 + (1) * z 59 * z 59 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod16 (h : Root z) : d (z 60,z 61) (z 14,z 15) = z 120 := by
  have e : F z 16 = 0 := congrFun h.2 (16 : Fin 234)
  change (-1) * z 120 + (1) * z 14 * z 14 + (-2) * z 14 * z 60 + (1) * z 60 * z 60 + (1) * z 15 * z 15 + (-2) * z 15 * z 61 + (1) * z 61 * z 61 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod17 (h : Root z) : d (z 60,z 61) (z 16,z 17) = z 120 := by
  have e : F z 17 = 0 := congrFun h.2 (17 : Fin 234)
  change (-1) * z 120 + (1) * z 16 * z 16 + (-2) * z 16 * z 60 + (1) * z 60 * z 60 + (1) * z 17 * z 17 + (-2) * z 17 * z 61 + (1) * z 61 * z 61 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod18 (h : Root z) : d (z 62,z 63) (z 16,z 17) = z 120 := by
  have e : F z 18 = 0 := congrFun h.2 (18 : Fin 234)
  change (-1) * z 120 + (1) * z 16 * z 16 + (-2) * z 16 * z 62 + (1) * z 62 * z 62 + (1) * z 17 * z 17 + (-2) * z 17 * z 63 + (1) * z 63 * z 63 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod19 (h : Root z) : d (z 62,z 63) (z 18,z 19) = z 120 := by
  have e : F z 19 = 0 := congrFun h.2 (19 : Fin 234)
  change (-1) * z 120 + (1) * z 18 * z 18 + (-2) * z 18 * z 62 + (1) * z 62 * z 62 + (1) * z 19 * z 19 + (-2) * z 19 * z 63 + (1) * z 63 * z 63 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod20 (h : Root z) : d (z 64,z 65) (z 18,z 19) = z 120 := by
  have e : F z 20 = 0 := congrFun h.2 (20 : Fin 234)
  change (-1) * z 120 + (1) * z 18 * z 18 + (-2) * z 18 * z 64 + (1) * z 64 * z 64 + (1) * z 19 * z 19 + (-2) * z 19 * z 65 + (1) * z 65 * z 65 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod21 (h : Root z) : d (z 64,z 65) (z 20,z 21) = z 120 := by
  have e : F z 21 = 0 := congrFun h.2 (21 : Fin 234)
  change (-1) * z 120 + (1) * z 20 * z 20 + (-2) * z 20 * z 64 + (1) * z 64 * z 64 + (1) * z 21 * z 21 + (-2) * z 21 * z 65 + (1) * z 65 * z 65 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod22 (h : Root z) : d (z 66,z 67) (z 20,z 21) = z 120 := by
  have e : F z 22 = 0 := congrFun h.2 (22 : Fin 234)
  change (-1) * z 120 + (1) * z 20 * z 20 + (-2) * z 20 * z 66 + (1) * z 66 * z 66 + (1) * z 21 * z 21 + (-2) * z 21 * z 67 + (1) * z 67 * z 67 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod23 (h : Root z) : d (z 66,z 67) (z 22,z 23) = z 120 := by
  have e : F z 23 = 0 := congrFun h.2 (23 : Fin 234)
  change (-1) * z 120 + (1) * z 22 * z 22 + (-2) * z 22 * z 66 + (1) * z 66 * z 66 + (1) * z 23 * z 23 + (-2) * z 23 * z 67 + (1) * z 67 * z 67 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod24 (h : Root z) : d (z 68,z 69) (z 22,z 23) = z 120 := by
  have e : F z 24 = 0 := congrFun h.2 (24 : Fin 234)
  change (-1) * z 120 + (1) * z 22 * z 22 + (-2) * z 22 * z 68 + (1) * z 68 * z 68 + (1) * z 23 * z 23 + (-2) * z 23 * z 69 + (1) * z 69 * z 69 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod25 (h : Root z) : d (z 68,z 69) (z 24,z 25) = z 120 := by
  have e : F z 25 = 0 := congrFun h.2 (25 : Fin 234)
  change (-1) * z 120 + (1) * z 24 * z 24 + (-2) * z 24 * z 68 + (1) * z 68 * z 68 + (1) * z 25 * z 25 + (-2) * z 25 * z 69 + (1) * z 69 * z 69 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod26 (h : Root z) : d (z 70,z 71) (z 24,z 25) = z 120 := by
  have e : F z 26 = 0 := congrFun h.2 (26 : Fin 234)
  change (-1) * z 120 + (1) * z 24 * z 24 + (-2) * z 24 * z 70 + (1) * z 70 * z 70 + (1) * z 25 * z 25 + (-2) * z 25 * z 71 + (1) * z 71 * z 71 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod27 (h : Root z) : d (z 70,z 71) (z 26,z 27) = z 120 := by
  have e : F z 27 = 0 := congrFun h.2 (27 : Fin 234)
  change (-1) * z 120 + (1) * z 26 * z 26 + (-2) * z 26 * z 70 + (1) * z 70 * z 70 + (1) * z 27 * z 27 + (-2) * z 27 * z 71 + (1) * z 71 * z 71 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod28 (h : Root z) : d (z 72,z 73) (z 26,z 27) = z 120 := by
  have e : F z 28 = 0 := congrFun h.2 (28 : Fin 234)
  change (-1) * z 120 + (1) * z 26 * z 26 + (-2) * z 26 * z 72 + (1) * z 72 * z 72 + (1) * z 27 * z 27 + (-2) * z 27 * z 73 + (1) * z 73 * z 73 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod29 (h : Root z) : d (z 72,z 73) (z 28,z 29) = z 120 := by
  have e : F z 29 = 0 := congrFun h.2 (29 : Fin 234)
  change (-1) * z 120 + (1) * z 28 * z 28 + (-2) * z 28 * z 72 + (1) * z 72 * z 72 + (1) * z 29 * z 29 + (-2) * z 29 * z 73 + (1) * z 73 * z 73 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod30 (h : Root z) : d (z 74,z 75) (z 0,z 1) = z 120 := by
  have e : F z 30 = 0 := congrFun h.2 (30 : Fin 234)
  change (-1) * z 120 + (1) * z 0 * z 0 + (-2) * z 0 * z 74 + (1) * z 74 * z 74 + (1) * z 1 * z 1 + (-2) * z 1 * z 75 + (1) * z 75 * z 75 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod31 (h : Root z) : d (z 74,z 75) (z 30,z 31) = z 120 := by
  have e : F z 31 = 0 := congrFun h.2 (31 : Fin 234)
  change (-1) * z 120 + (1) * z 30 * z 30 + (-2) * z 30 * z 74 + (1) * z 74 * z 74 + (1) * z 31 * z 31 + (-2) * z 31 * z 75 + (1) * z 75 * z 75 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod32 (h : Root z) : d (z 74,z 75) (z 42,z 43) = z 120 := by
  have e : F z 32 = 0 := congrFun h.2 (32 : Fin 234)
  change (-1) * z 120 + (1) * z 42 * z 42 + (-2) * z 42 * z 74 + (1) * z 74 * z 74 + (1) * z 43 * z 43 + (-2) * z 43 * z 75 + (1) * z 75 * z 75 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod33 (h : Root z) : d (z 76,z 77) (z 2,z 3) = z 120 := by
  have e : F z 33 = 0 := congrFun h.2 (33 : Fin 234)
  change (-1) * z 120 + (1) * z 2 * z 2 + (-2) * z 2 * z 76 + (1) * z 76 * z 76 + (1) * z 3 * z 3 + (-2) * z 3 * z 77 + (1) * z 77 * z 77 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod34 (h : Root z) : d (z 76,z 77) (z 4,z 5) = z 120 := by
  have e : F z 34 = 0 := congrFun h.2 (34 : Fin 234)
  change (-1) * z 120 + (1) * z 4 * z 4 + (-2) * z 4 * z 76 + (1) * z 76 * z 76 + (1) * z 5 * z 5 + (-2) * z 5 * z 77 + (1) * z 77 * z 77 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod35 (h : Root z) : d (z 76,z 77) (z 30,z 31) = z 120 := by
  have e : F z 35 = 0 := congrFun h.2 (35 : Fin 234)
  change (-1) * z 120 + (1) * z 30 * z 30 + (-2) * z 30 * z 76 + (1) * z 76 * z 76 + (1) * z 31 * z 31 + (-2) * z 31 * z 77 + (1) * z 77 * z 77 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod36 (h : Root z) : d (z 78,z 79) (z 6,z 7) = z 120 := by
  have e : F z 36 = 0 := congrFun h.2 (36 : Fin 234)
  change (-1) * z 120 + (1) * z 6 * z 6 + (-2) * z 6 * z 78 + (1) * z 78 * z 78 + (1) * z 7 * z 7 + (-2) * z 7 * z 79 + (1) * z 79 * z 79 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod37 (h : Root z) : d (z 78,z 79) (z 30,z 31) = z 120 := by
  have e : F z 37 = 0 := congrFun h.2 (37 : Fin 234)
  change (-1) * z 120 + (1) * z 30 * z 30 + (-2) * z 30 * z 78 + (1) * z 78 * z 78 + (1) * z 31 * z 31 + (-2) * z 31 * z 79 + (1) * z 79 * z 79 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod38 (h : Root z) : d (z 78,z 79) (z 32,z 33) = z 120 := by
  have e : F z 38 = 0 := congrFun h.2 (38 : Fin 234)
  change (-1) * z 120 + (1) * z 32 * z 32 + (-2) * z 32 * z 78 + (1) * z 78 * z 78 + (1) * z 33 * z 33 + (-2) * z 33 * z 79 + (1) * z 79 * z 79 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod39 (h : Root z) : d (z 80,z 81) (z 8,z 9) = z 120 := by
  have e : F z 39 = 0 := congrFun h.2 (39 : Fin 234)
  change (-1) * z 120 + (1) * z 8 * z 8 + (-2) * z 8 * z 80 + (1) * z 80 * z 80 + (1) * z 9 * z 9 + (-2) * z 9 * z 81 + (1) * z 81 * z 81 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod40 (h : Root z) : d (z 80,z 81) (z 10,z 11) = z 120 := by
  have e : F z 40 = 0 := congrFun h.2 (40 : Fin 234)
  change (-1) * z 120 + (1) * z 10 * z 10 + (-2) * z 10 * z 80 + (1) * z 80 * z 80 + (1) * z 11 * z 11 + (-2) * z 11 * z 81 + (1) * z 81 * z 81 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod41 (h : Root z) : d (z 80,z 81) (z 32,z 33) = z 120 := by
  have e : F z 41 = 0 := congrFun h.2 (41 : Fin 234)
  change (-1) * z 120 + (1) * z 32 * z 32 + (-2) * z 32 * z 80 + (1) * z 80 * z 80 + (1) * z 33 * z 33 + (-2) * z 33 * z 81 + (1) * z 81 * z 81 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod42 (h : Root z) : d (z 82,z 83) (z 10,z 11) = z 120 := by
  have e : F z 42 = 0 := congrFun h.2 (42 : Fin 234)
  change (-1) * z 120 + (1) * z 10 * z 10 + (-2) * z 10 * z 82 + (1) * z 82 * z 82 + (1) * z 11 * z 11 + (-2) * z 11 * z 83 + (1) * z 83 * z 83 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod43 (h : Root z) : d (z 82,z 83) (z 32,z 33) = z 120 := by
  have e : F z 43 = 0 := congrFun h.2 (43 : Fin 234)
  change (-1) * z 120 + (1) * z 32 * z 32 + (-2) * z 32 * z 82 + (1) * z 82 * z 82 + (1) * z 33 * z 33 + (-2) * z 33 * z 83 + (1) * z 83 * z 83 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod44 (h : Root z) : d (z 82,z 83) (z 34,z 35) = z 120 := by
  have e : F z 44 = 0 := congrFun h.2 (44 : Fin 234)
  change (-1) * z 120 + (1) * z 34 * z 34 + (-2) * z 34 * z 82 + (1) * z 82 * z 82 + (1) * z 35 * z 35 + (-2) * z 35 * z 83 + (1) * z 83 * z 83 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod45 (h : Root z) : d (z 84,z 85) (z 12,z 13) = z 120 := by
  have e : F z 45 = 0 := congrFun h.2 (45 : Fin 234)
  change (-1) * z 120 + (1) * z 12 * z 12 + (-2) * z 12 * z 84 + (1) * z 84 * z 84 + (1) * z 13 * z 13 + (-2) * z 13 * z 85 + (1) * z 85 * z 85 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod46 (h : Root z) : d (z 84,z 85) (z 14,z 15) = z 120 := by
  have e : F z 46 = 0 := congrFun h.2 (46 : Fin 234)
  change (-1) * z 120 + (1) * z 14 * z 14 + (-2) * z 14 * z 84 + (1) * z 84 * z 84 + (1) * z 15 * z 15 + (-2) * z 15 * z 85 + (1) * z 85 * z 85 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod47 (h : Root z) : d (z 84,z 85) (z 34,z 35) = z 120 := by
  have e : F z 47 = 0 := congrFun h.2 (47 : Fin 234)
  change (-1) * z 120 + (1) * z 34 * z 34 + (-2) * z 34 * z 84 + (1) * z 84 * z 84 + (1) * z 35 * z 35 + (-2) * z 35 * z 85 + (1) * z 85 * z 85 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod48 (h : Root z) : d (z 86,z 87) (z 14,z 15) = z 120 := by
  have e : F z 48 = 0 := congrFun h.2 (48 : Fin 234)
  change (-1) * z 120 + (1) * z 14 * z 14 + (-2) * z 14 * z 86 + (1) * z 86 * z 86 + (1) * z 15 * z 15 + (-2) * z 15 * z 87 + (1) * z 87 * z 87 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod49 (h : Root z) : d (z 86,z 87) (z 16,z 17) = z 120 := by
  have e : F z 49 = 0 := congrFun h.2 (49 : Fin 234)
  change (-1) * z 120 + (1) * z 16 * z 16 + (-2) * z 16 * z 86 + (1) * z 86 * z 86 + (1) * z 17 * z 17 + (-2) * z 17 * z 87 + (1) * z 87 * z 87 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod50 (h : Root z) : d (z 86,z 87) (z 36,z 37) = z 120 := by
  have e : F z 50 = 0 := congrFun h.2 (50 : Fin 234)
  change (-1) * z 120 + (1) * z 36 * z 36 + (-2) * z 36 * z 86 + (1) * z 86 * z 86 + (1) * z 37 * z 37 + (-2) * z 37 * z 87 + (1) * z 87 * z 87 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod51 (h : Root z) : d (z 88,z 89) (z 14,z 15) = z 120 := by
  have e : F z 51 = 0 := congrFun h.2 (51 : Fin 234)
  change (-1) * z 120 + (1) * z 14 * z 14 + (-2) * z 14 * z 88 + (1) * z 88 * z 88 + (1) * z 15 * z 15 + (-2) * z 15 * z 89 + (1) * z 89 * z 89 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod52 (h : Root z) : d (z 88,z 89) (z 34,z 35) = z 120 := by
  have e : F z 52 = 0 := congrFun h.2 (52 : Fin 234)
  change (-1) * z 120 + (1) * z 34 * z 34 + (-2) * z 34 * z 88 + (1) * z 88 * z 88 + (1) * z 35 * z 35 + (-2) * z 35 * z 89 + (1) * z 89 * z 89 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod53 (h : Root z) : d (z 88,z 89) (z 36,z 37) = z 120 := by
  have e : F z 53 = 0 := congrFun h.2 (53 : Fin 234)
  change (-1) * z 120 + (1) * z 36 * z 36 + (-2) * z 36 * z 88 + (1) * z 88 * z 88 + (1) * z 37 * z 37 + (-2) * z 37 * z 89 + (1) * z 89 * z 89 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod54 (h : Root z) : d (z 90,z 91) (z 16,z 17) = z 120 := by
  have e : F z 54 = 0 := congrFun h.2 (54 : Fin 234)
  change (-1) * z 120 + (1) * z 16 * z 16 + (-2) * z 16 * z 90 + (1) * z 90 * z 90 + (1) * z 17 * z 17 + (-2) * z 17 * z 91 + (1) * z 91 * z 91 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod55 (h : Root z) : d (z 90,z 91) (z 18,z 19) = z 120 := by
  have e : F z 55 = 0 := congrFun h.2 (55 : Fin 234)
  change (-1) * z 120 + (1) * z 18 * z 18 + (-2) * z 18 * z 90 + (1) * z 90 * z 90 + (1) * z 19 * z 19 + (-2) * z 19 * z 91 + (1) * z 91 * z 91 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod56 (h : Root z) : d (z 90,z 91) (z 36,z 37) = z 120 := by
  have e : F z 56 = 0 := congrFun h.2 (56 : Fin 234)
  change (-1) * z 120 + (1) * z 36 * z 36 + (-2) * z 36 * z 90 + (1) * z 90 * z 90 + (1) * z 37 * z 37 + (-2) * z 37 * z 91 + (1) * z 91 * z 91 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod57 (h : Root z) : d (z 92,z 93) (z 18,z 19) = z 120 := by
  have e : F z 57 = 0 := congrFun h.2 (57 : Fin 234)
  change (-1) * z 120 + (1) * z 18 * z 18 + (-2) * z 18 * z 92 + (1) * z 92 * z 92 + (1) * z 19 * z 19 + (-2) * z 19 * z 93 + (1) * z 93 * z 93 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod58 (h : Root z) : d (z 92,z 93) (z 20,z 21) = z 120 := by
  have e : F z 58 = 0 := congrFun h.2 (58 : Fin 234)
  change (-1) * z 120 + (1) * z 20 * z 20 + (-2) * z 20 * z 92 + (1) * z 92 * z 92 + (1) * z 21 * z 21 + (-2) * z 21 * z 93 + (1) * z 93 * z 93 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod59 (h : Root z) : d (z 92,z 93) (z 38,z 39) = z 120 := by
  have e : F z 59 = 0 := congrFun h.2 (59 : Fin 234)
  change (-1) * z 120 + (1) * z 38 * z 38 + (-2) * z 38 * z 92 + (1) * z 92 * z 92 + (1) * z 39 * z 39 + (-2) * z 39 * z 93 + (1) * z 93 * z 93 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod60 (h : Root z) : d (z 94,z 95) (z 18,z 19) = z 120 := by
  have e : F z 60 = 0 := congrFun h.2 (60 : Fin 234)
  change (-1) * z 120 + (1) * z 18 * z 18 + (-2) * z 18 * z 94 + (1) * z 94 * z 94 + (1) * z 19 * z 19 + (-2) * z 19 * z 95 + (1) * z 95 * z 95 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod61 (h : Root z) : d (z 94,z 95) (z 36,z 37) = z 120 := by
  have e : F z 61 = 0 := congrFun h.2 (61 : Fin 234)
  change (-1) * z 120 + (1) * z 36 * z 36 + (-2) * z 36 * z 94 + (1) * z 94 * z 94 + (1) * z 37 * z 37 + (-2) * z 37 * z 95 + (1) * z 95 * z 95 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod62 (h : Root z) : d (z 94,z 95) (z 38,z 39) = z 120 := by
  have e : F z 62 = 0 := congrFun h.2 (62 : Fin 234)
  change (-1) * z 120 + (1) * z 38 * z 38 + (-2) * z 38 * z 94 + (1) * z 94 * z 94 + (1) * z 39 * z 39 + (-2) * z 39 * z 95 + (1) * z 95 * z 95 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod63 (h : Root z) : d (z 96,z 97) (z 20,z 21) = z 120 := by
  have e : F z 63 = 0 := congrFun h.2 (63 : Fin 234)
  change (-1) * z 120 + (1) * z 20 * z 20 + (-2) * z 20 * z 96 + (1) * z 96 * z 96 + (1) * z 21 * z 21 + (-2) * z 21 * z 97 + (1) * z 97 * z 97 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod64 (h : Root z) : d (z 96,z 97) (z 22,z 23) = z 120 := by
  have e : F z 64 = 0 := congrFun h.2 (64 : Fin 234)
  change (-1) * z 120 + (1) * z 22 * z 22 + (-2) * z 22 * z 96 + (1) * z 96 * z 96 + (1) * z 23 * z 23 + (-2) * z 23 * z 97 + (1) * z 97 * z 97 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod65 (h : Root z) : d (z 96,z 97) (z 38,z 39) = z 120 := by
  have e : F z 65 = 0 := congrFun h.2 (65 : Fin 234)
  change (-1) * z 120 + (1) * z 38 * z 38 + (-2) * z 38 * z 96 + (1) * z 96 * z 96 + (1) * z 39 * z 39 + (-2) * z 39 * z 97 + (1) * z 97 * z 97 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod66 (h : Root z) : d (z 98,z 99) (z 22,z 23) = z 120 := by
  have e : F z 66 = 0 := congrFun h.2 (66 : Fin 234)
  change (-1) * z 120 + (1) * z 22 * z 22 + (-2) * z 22 * z 98 + (1) * z 98 * z 98 + (1) * z 23 * z 23 + (-2) * z 23 * z 99 + (1) * z 99 * z 99 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod67 (h : Root z) : d (z 98,z 99) (z 24,z 25) = z 120 := by
  have e : F z 67 = 0 := congrFun h.2 (67 : Fin 234)
  change (-1) * z 120 + (1) * z 24 * z 24 + (-2) * z 24 * z 98 + (1) * z 98 * z 98 + (1) * z 25 * z 25 + (-2) * z 25 * z 99 + (1) * z 99 * z 99 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod68 (h : Root z) : d (z 98,z 99) (z 40,z 41) = z 120 := by
  have e : F z 68 = 0 := congrFun h.2 (68 : Fin 234)
  change (-1) * z 120 + (1) * z 40 * z 40 + (-2) * z 40 * z 98 + (1) * z 98 * z 98 + (1) * z 41 * z 41 + (-2) * z 41 * z 99 + (1) * z 99 * z 99 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod69 (h : Root z) : d (z 100,z 101) (z 22,z 23) = z 120 := by
  have e : F z 69 = 0 := congrFun h.2 (69 : Fin 234)
  change (-1) * z 120 + (1) * z 22 * z 22 + (-2) * z 22 * z 100 + (1) * z 100 * z 100 + (1) * z 23 * z 23 + (-2) * z 23 * z 101 + (1) * z 101 * z 101 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod70 (h : Root z) : d (z 100,z 101) (z 38,z 39) = z 120 := by
  have e : F z 70 = 0 := congrFun h.2 (70 : Fin 234)
  change (-1) * z 120 + (1) * z 38 * z 38 + (-2) * z 38 * z 100 + (1) * z 100 * z 100 + (1) * z 39 * z 39 + (-2) * z 39 * z 101 + (1) * z 101 * z 101 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod71 (h : Root z) : d (z 100,z 101) (z 40,z 41) = z 120 := by
  have e : F z 71 = 0 := congrFun h.2 (71 : Fin 234)
  change (-1) * z 120 + (1) * z 40 * z 40 + (-2) * z 40 * z 100 + (1) * z 100 * z 100 + (1) * z 41 * z 41 + (-2) * z 41 * z 101 + (1) * z 101 * z 101 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod72 (h : Root z) : d (z 102,z 103) (z 26,z 27) = z 120 := by
  have e : F z 72 = 0 := congrFun h.2 (72 : Fin 234)
  change (-1) * z 120 + (1) * z 26 * z 26 + (-2) * z 26 * z 102 + (1) * z 102 * z 102 + (1) * z 27 * z 27 + (-2) * z 27 * z 103 + (1) * z 103 * z 103 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod73 (h : Root z) : d (z 102,z 103) (z 28,z 29) = z 120 := by
  have e : F z 73 = 0 := congrFun h.2 (73 : Fin 234)
  change (-1) * z 120 + (1) * z 28 * z 28 + (-2) * z 28 * z 102 + (1) * z 102 * z 102 + (1) * z 29 * z 29 + (-2) * z 29 * z 103 + (1) * z 103 * z 103 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod74 (h : Root z) : d (z 102,z 103) (z 42,z 43) = z 120 := by
  have e : F z 74 = 0 := congrFun h.2 (74 : Fin 234)
  change (-1) * z 120 + (1) * z 42 * z 42 + (-2) * z 42 * z 102 + (1) * z 102 * z 102 + (1) * z 43 * z 43 + (-2) * z 43 * z 103 + (1) * z 103 * z 103 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod75 (h : Root z) : d (z 104,z 105) (z 26,z 27) = z 120 := by
  have e : F z 75 = 0 := congrFun h.2 (75 : Fin 234)
  change (-1) * z 120 + (1) * z 26 * z 26 + (-2) * z 26 * z 104 + (1) * z 104 * z 104 + (1) * z 27 * z 27 + (-2) * z 27 * z 105 + (1) * z 105 * z 105 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod76 (h : Root z) : d (z 104,z 105) (z 40,z 41) = z 120 := by
  have e : F z 76 = 0 := congrFun h.2 (76 : Fin 234)
  change (-1) * z 120 + (1) * z 40 * z 40 + (-2) * z 40 * z 104 + (1) * z 104 * z 104 + (1) * z 41 * z 41 + (-2) * z 41 * z 105 + (1) * z 105 * z 105 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod77 (h : Root z) : d (z 104,z 105) (z 42,z 43) = z 120 := by
  have e : F z 77 = 0 := congrFun h.2 (77 : Fin 234)
  change (-1) * z 120 + (1) * z 42 * z 42 + (-2) * z 42 * z 104 + (1) * z 104 * z 104 + (1) * z 43 * z 43 + (-2) * z 43 * z 105 + (1) * z 105 * z 105 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod78 (h : Root z) : d (z 106,z 107) (z 30,z 31) = z 120 := by
  have e : F z 78 = 0 := congrFun h.2 (78 : Fin 234)
  change (-1) * z 120 + (1) * z 30 * z 30 + (-2) * z 30 * z 106 + (1) * z 106 * z 106 + (1) * z 31 * z 31 + (-2) * z 31 * z 107 + (1) * z 107 * z 107 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod79 (h : Root z) : d (z 106,z 107) (z 32,z 33) = z 120 := by
  have e : F z 79 = 0 := congrFun h.2 (79 : Fin 234)
  change (-1) * z 120 + (1) * z 32 * z 32 + (-2) * z 32 * z 106 + (1) * z 106 * z 106 + (1) * z 33 * z 33 + (-2) * z 33 * z 107 + (1) * z 107 * z 107 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod80 (h : Root z) : d (z 106,z 107) (z 44,z 45) = z 120 := by
  have e : F z 80 = 0 := congrFun h.2 (80 : Fin 234)
  change (-1) * z 120 + (1) * z 44 * z 44 + (-2) * z 44 * z 106 + (1) * z 106 * z 106 + (1) * z 45 * z 45 + (-2) * z 45 * z 107 + (1) * z 107 * z 107 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod81 (h : Root z) : d (z 108,z 109) (z 30,z 31) = z 120 := by
  have e : F z 81 = 0 := congrFun h.2 (81 : Fin 234)
  change (-1) * z 120 + (1) * z 30 * z 30 + (-2) * z 30 * z 108 + (1) * z 108 * z 108 + (1) * z 31 * z 31 + (-2) * z 31 * z 109 + (1) * z 109 * z 109 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod82 (h : Root z) : d (z 108,z 109) (z 42,z 43) = z 120 := by
  have e : F z 82 = 0 := congrFun h.2 (82 : Fin 234)
  change (-1) * z 120 + (1) * z 42 * z 42 + (-2) * z 42 * z 108 + (1) * z 108 * z 108 + (1) * z 43 * z 43 + (-2) * z 43 * z 109 + (1) * z 109 * z 109 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod83 (h : Root z) : d (z 108,z 109) (z 44,z 45) = z 120 := by
  have e : F z 83 = 0 := congrFun h.2 (83 : Fin 234)
  change (-1) * z 120 + (1) * z 44 * z 44 + (-2) * z 44 * z 108 + (1) * z 108 * z 108 + (1) * z 45 * z 45 + (-2) * z 45 * z 109 + (1) * z 109 * z 109 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod84 (h : Root z) : d (z 110,z 111) (z 32,z 33) = z 120 := by
  have e : F z 84 = 0 := congrFun h.2 (84 : Fin 234)
  change (-1) * z 120 + (1) * z 32 * z 32 + (-2) * z 32 * z 110 + (1) * z 110 * z 110 + (1) * z 33 * z 33 + (-2) * z 33 * z 111 + (1) * z 111 * z 111 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod85 (h : Root z) : d (z 110,z 111) (z 34,z 35) = z 120 := by
  have e : F z 85 = 0 := congrFun h.2 (85 : Fin 234)
  change (-1) * z 120 + (1) * z 34 * z 34 + (-2) * z 34 * z 110 + (1) * z 110 * z 110 + (1) * z 35 * z 35 + (-2) * z 35 * z 111 + (1) * z 111 * z 111 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod86 (h : Root z) : d (z 110,z 111) (z 44,z 45) = z 120 := by
  have e : F z 86 = 0 := congrFun h.2 (86 : Fin 234)
  change (-1) * z 120 + (1) * z 44 * z 44 + (-2) * z 44 * z 110 + (1) * z 110 * z 110 + (1) * z 45 * z 45 + (-2) * z 45 * z 111 + (1) * z 111 * z 111 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod87 (h : Root z) : d (z 112,z 113) (z 34,z 35) = z 120 := by
  have e : F z 87 = 0 := congrFun h.2 (87 : Fin 234)
  change (-1) * z 120 + (1) * z 34 * z 34 + (-2) * z 34 * z 112 + (1) * z 112 * z 112 + (1) * z 35 * z 35 + (-2) * z 35 * z 113 + (1) * z 113 * z 113 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod88 (h : Root z) : d (z 112,z 113) (z 36,z 37) = z 120 := by
  have e : F z 88 = 0 := congrFun h.2 (88 : Fin 234)
  change (-1) * z 120 + (1) * z 36 * z 36 + (-2) * z 36 * z 112 + (1) * z 112 * z 112 + (1) * z 37 * z 37 + (-2) * z 37 * z 113 + (1) * z 113 * z 113 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod89 (h : Root z) : d (z 112,z 113) (z 44,z 45) = z 120 := by
  have e : F z 89 = 0 := congrFun h.2 (89 : Fin 234)
  change (-1) * z 120 + (1) * z 44 * z 44 + (-2) * z 44 * z 112 + (1) * z 112 * z 112 + (1) * z 45 * z 45 + (-2) * z 45 * z 113 + (1) * z 113 * z 113 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod90 (h : Root z) : d (z 114,z 115) (z 36,z 37) = z 120 := by
  have e : F z 90 = 0 := congrFun h.2 (90 : Fin 234)
  change (-1) * z 120 + (1) * z 36 * z 36 + (-2) * z 36 * z 114 + (1) * z 114 * z 114 + (1) * z 37 * z 37 + (-2) * z 37 * z 115 + (1) * z 115 * z 115 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod91 (h : Root z) : d (z 114,z 115) (z 38,z 39) = z 120 := by
  have e : F z 91 = 0 := congrFun h.2 (91 : Fin 234)
  change (-1) * z 120 + (1) * z 38 * z 38 + (-2) * z 38 * z 114 + (1) * z 114 * z 114 + (1) * z 39 * z 39 + (-2) * z 39 * z 115 + (1) * z 115 * z 115 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod92 (h : Root z) : d (z 114,z 115) (z 44,z 45) = z 120 := by
  have e : F z 92 = 0 := congrFun h.2 (92 : Fin 234)
  change (-1) * z 120 + (1) * z 44 * z 44 + (-2) * z 44 * z 114 + (1) * z 114 * z 114 + (1) * z 45 * z 45 + (-2) * z 45 * z 115 + (1) * z 115 * z 115 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod93 (h : Root z) : d (z 116,z 117) (z 38,z 39) = z 120 := by
  have e : F z 93 = 0 := congrFun h.2 (93 : Fin 234)
  change (-1) * z 120 + (1) * z 38 * z 38 + (-2) * z 38 * z 116 + (1) * z 116 * z 116 + (1) * z 39 * z 39 + (-2) * z 39 * z 117 + (1) * z 117 * z 117 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod94 (h : Root z) : d (z 116,z 117) (z 40,z 41) = z 120 := by
  have e : F z 94 = 0 := congrFun h.2 (94 : Fin 234)
  change (-1) * z 120 + (1) * z 40 * z 40 + (-2) * z 40 * z 116 + (1) * z 116 * z 116 + (1) * z 41 * z 41 + (-2) * z 41 * z 117 + (1) * z 117 * z 117 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod95 (h : Root z) : d (z 116,z 117) (z 44,z 45) = z 120 := by
  have e : F z 95 = 0 := congrFun h.2 (95 : Fin 234)
  change (-1) * z 120 + (1) * z 44 * z 44 + (-2) * z 44 * z 116 + (1) * z 116 * z 116 + (1) * z 45 * z 45 + (-2) * z 45 * z 117 + (1) * z 117 * z 117 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod96 (h : Root z) : d (z 118,z 119) (z 40,z 41) = z 120 := by
  have e : F z 96 = 0 := congrFun h.2 (96 : Fin 234)
  change (-1) * z 120 + (1) * z 40 * z 40 + (-2) * z 40 * z 118 + (1) * z 118 * z 118 + (1) * z 41 * z 41 + (-2) * z 41 * z 119 + (1) * z 119 * z 119 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod97 (h : Root z) : d (z 118,z 119) (z 42,z 43) = z 120 := by
  have e : F z 97 = 0 := congrFun h.2 (97 : Fin 234)
  change (-1) * z 120 + (1) * z 42 * z 42 + (-2) * z 42 * z 118 + (1) * z 118 * z 118 + (1) * z 43 * z 43 + (-2) * z 43 * z 119 + (1) * z 119 * z 119 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem rod98 (h : Root z) : d (z 118,z 119) (z 44,z 45) = z 120 := by
  have e : F z 98 = 0 := congrFun h.2 (98 : Fin 234)
  change (-1) * z 120 + (1) * z 44 * z 44 + (-2) * z 44 * z 118 + (1) * z 118 * z 118 + (1) * z 45 * z 45 + (-2) * z 45 * z 119 + (1) * z 119 * z 119 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere0 (h : Root z) : DiskCover.sq (z 46,z 47) = 1 := by
  have e : F z 99 = 0 := congrFun h.2 (99 : Fin 234)
  change (-1) + (1) * z 46 * z 46 + (1) * z 47 * z 47 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere1 (h : Root z) : DiskCover.sq (z 48,z 49) = 1 := by
  have e : F z 100 = 0 := congrFun h.2 (100 : Fin 234)
  change (-1) + (1) * z 48 * z 48 + (1) * z 49 * z 49 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere2 (h : Root z) : DiskCover.sq (z 50,z 51) = 1 := by
  have e : F z 101 = 0 := congrFun h.2 (101 : Fin 234)
  change (-1) + (1) * z 50 * z 50 + (1) * z 51 * z 51 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere3 (h : Root z) : DiskCover.sq (z 52,z 53) = 1 := by
  have e : F z 102 = 0 := congrFun h.2 (102 : Fin 234)
  change (-1) + (1) * z 52 * z 52 + (1) * z 53 * z 53 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere4 (h : Root z) : DiskCover.sq (z 54,z 55) = 1 := by
  have e : F z 103 = 0 := congrFun h.2 (103 : Fin 234)
  change (-1) + (1) * z 54 * z 54 + (1) * z 55 * z 55 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere5 (h : Root z) : DiskCover.sq (z 56,z 57) = 1 := by
  have e : F z 104 = 0 := congrFun h.2 (104 : Fin 234)
  change (-1) + (1) * z 56 * z 56 + (1) * z 57 * z 57 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere6 (h : Root z) : DiskCover.sq (z 58,z 59) = 1 := by
  have e : F z 105 = 0 := congrFun h.2 (105 : Fin 234)
  change (-1) + (1) * z 58 * z 58 + (1) * z 59 * z 59 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere7 (h : Root z) : DiskCover.sq (z 60,z 61) = 1 := by
  have e : F z 106 = 0 := congrFun h.2 (106 : Fin 234)
  change (-1) + (1) * z 60 * z 60 + (1) * z 61 * z 61 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere8 (h : Root z) : DiskCover.sq (z 62,z 63) = 1 := by
  have e : F z 107 = 0 := congrFun h.2 (107 : Fin 234)
  change (-1) + (1) * z 62 * z 62 + (1) * z 63 * z 63 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere9 (h : Root z) : DiskCover.sq (z 64,z 65) = 1 := by
  have e : F z 108 = 0 := congrFun h.2 (108 : Fin 234)
  change (-1) + (1) * z 64 * z 64 + (1) * z 65 * z 65 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere10 (h : Root z) : DiskCover.sq (z 66,z 67) = 1 := by
  have e : F z 109 = 0 := congrFun h.2 (109 : Fin 234)
  change (-1) + (1) * z 66 * z 66 + (1) * z 67 * z 67 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere11 (h : Root z) : DiskCover.sq (z 68,z 69) = 1 := by
  have e : F z 110 = 0 := congrFun h.2 (110 : Fin 234)
  change (-1) + (1) * z 68 * z 68 + (1) * z 69 * z 69 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere12 (h : Root z) : DiskCover.sq (z 70,z 71) = 1 := by
  have e : F z 111 = 0 := congrFun h.2 (111 : Fin 234)
  change (-1) + (1) * z 70 * z 70 + (1) * z 71 * z 71 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
theorem sphere13 (h : Root z) : DiskCover.sq (z 72,z 73) = 1 := by
  have e : F z 112 = 0 := congrFun h.2 (112 : Fin 234)
  change (-1) + (1) * z 72 * z 72 + (1) * z 73 * z 73 = 0 at e
  simp only [d,DiskCover.sq]
  linarith only [e]
end
end Cover23
