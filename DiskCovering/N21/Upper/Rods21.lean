import DiskCovering.N21.Exact.Coords21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {x : Z}

theorem rod0 (h : Root x) : d (x 40, x 41) (x 0, x 1) = x 92 := by
  unfold d
  have e : F x 0 = 0 := congrFun h.2 (0 : Fin 173)
  change (-1) * x 92 + (1) * x 0 * x 0 + (-2) * x 0 * x 40 + (1) * x 40 * x 40 + (1) * x 1 * x 1 + (-2) * x 1 * x 41 + (1) * x 41 * x 41 = 0 at e
  linarith only [e]
theorem rod1 (h : Root x) : d (x 40, x 41) (x 2, x 3) = x 92 := by
  unfold d
  have e : F x 1 = 0 := congrFun h.2 (1 : Fin 173)
  change (-1) * x 92 + (1) * x 2 * x 2 + (-2) * x 2 * x 40 + (1) * x 40 * x 40 + (1) * x 3 * x 3 + (-2) * x 3 * x 41 + (1) * x 41 * x 41 = 0 at e
  linarith only [e]
theorem rod2 (h : Root x) : d (1, 0) (x 0, x 1) = x 92 := by
  unfold d
  have e : F x 2 = 0 := congrFun h.2 (2 : Fin 173)
  change (-1) * x 92 + (1) * x 0 * x 0 + (-2) * x 0 + (1) + (1) * x 1 * x 1 = 0 at e
  linarith only [e]
theorem rod3 (h : Root x) : d (1, 0) (x 20, x 21) = x 92 := by
  unfold d
  have e : F x 3 = 0 := congrFun h.2 (3 : Fin 173)
  change (-1) * x 92 + (1) * x 20 * x 20 + (-2) * x 20 + (1) + (1) * x 21 * x 21 = 0 at e
  linarith only [e]
theorem rod4 (h : Root x) : d (x 42, x 43) (x 2, x 3) = x 92 := by
  unfold d
  have e : F x 4 = 0 := congrFun h.2 (4 : Fin 173)
  change (-1) * x 92 + (1) * x 2 * x 2 + (-2) * x 2 * x 42 + (1) * x 42 * x 42 + (1) * x 3 * x 3 + (-2) * x 3 * x 43 + (1) * x 43 * x 43 = 0 at e
  linarith only [e]
theorem rod5 (h : Root x) : d (x 42, x 43) (x 4, x 5) = x 92 := by
  unfold d
  have e : F x 5 = 0 := congrFun h.2 (5 : Fin 173)
  change (-1) * x 92 + (1) * x 4 * x 4 + (-2) * x 4 * x 42 + (1) * x 42 * x 42 + (1) * x 5 * x 5 + (-2) * x 5 * x 43 + (1) * x 43 * x 43 = 0 at e
  linarith only [e]
theorem rod6 (h : Root x) : d (x 44, x 45) (x 4, x 5) = x 92 := by
  unfold d
  have e : F x 6 = 0 := congrFun h.2 (6 : Fin 173)
  change (-1) * x 92 + (1) * x 4 * x 4 + (-2) * x 4 * x 44 + (1) * x 44 * x 44 + (1) * x 5 * x 5 + (-2) * x 5 * x 45 + (1) * x 45 * x 45 = 0 at e
  linarith only [e]
theorem rod7 (h : Root x) : d (x 44, x 45) (x 6, x 7) = x 92 := by
  unfold d
  have e : F x 7 = 0 := congrFun h.2 (7 : Fin 173)
  change (-1) * x 92 + (1) * x 6 * x 6 + (-2) * x 6 * x 44 + (1) * x 44 * x 44 + (1) * x 7 * x 7 + (-2) * x 7 * x 45 + (1) * x 45 * x 45 = 0 at e
  linarith only [e]
theorem rod8 (h : Root x) : d (x 46, x 47) (x 6, x 7) = x 92 := by
  unfold d
  have e : F x 8 = 0 := congrFun h.2 (8 : Fin 173)
  change (-1) * x 92 + (1) * x 6 * x 6 + (-2) * x 6 * x 46 + (1) * x 46 * x 46 + (1) * x 7 * x 7 + (-2) * x 7 * x 47 + (1) * x 47 * x 47 = 0 at e
  linarith only [e]
theorem rod9 (h : Root x) : d (x 46, x 47) (x 8, x 9) = x 92 := by
  unfold d
  have e : F x 9 = 0 := congrFun h.2 (9 : Fin 173)
  change (-1) * x 92 + (1) * x 8 * x 8 + (-2) * x 8 * x 46 + (1) * x 46 * x 46 + (1) * x 9 * x 9 + (-2) * x 9 * x 47 + (1) * x 47 * x 47 = 0 at e
  linarith only [e]
theorem rod10 (h : Root x) : d (x 48, x 49) (x 8, x 9) = x 92 := by
  unfold d
  have e : F x 10 = 0 := congrFun h.2 (10 : Fin 173)
  change (-1) * x 92 + (1) * x 8 * x 8 + (-2) * x 8 * x 48 + (1) * x 48 * x 48 + (1) * x 9 * x 9 + (-2) * x 9 * x 49 + (1) * x 49 * x 49 = 0 at e
  linarith only [e]
theorem rod11 (h : Root x) : d (x 48, x 49) (x 10, x 11) = x 92 := by
  unfold d
  have e : F x 11 = 0 := congrFun h.2 (11 : Fin 173)
  change (-1) * x 92 + (1) * x 10 * x 10 + (-2) * x 10 * x 48 + (1) * x 48 * x 48 + (1) * x 11 * x 11 + (-2) * x 11 * x 49 + (1) * x 49 * x 49 = 0 at e
  linarith only [e]
theorem rod12 (h : Root x) : d (x 50, x 51) (x 10, x 11) = x 92 := by
  unfold d
  have e : F x 12 = 0 := congrFun h.2 (12 : Fin 173)
  change (-1) * x 92 + (1) * x 10 * x 10 + (-2) * x 10 * x 50 + (1) * x 50 * x 50 + (1) * x 11 * x 11 + (-2) * x 11 * x 51 + (1) * x 51 * x 51 = 0 at e
  linarith only [e]
theorem rod13 (h : Root x) : d (x 50, x 51) (x 12, x 13) = x 92 := by
  unfold d
  have e : F x 13 = 0 := congrFun h.2 (13 : Fin 173)
  change (-1) * x 92 + (1) * x 12 * x 12 + (-2) * x 12 * x 50 + (1) * x 50 * x 50 + (1) * x 13 * x 13 + (-2) * x 13 * x 51 + (1) * x 51 * x 51 = 0 at e
  linarith only [e]
theorem rod14 (h : Root x) : d (x 52, x 53) (x 12, x 13) = x 92 := by
  unfold d
  have e : F x 14 = 0 := congrFun h.2 (14 : Fin 173)
  change (-1) * x 92 + (1) * x 12 * x 12 + (-2) * x 12 * x 52 + (1) * x 52 * x 52 + (1) * x 13 * x 13 + (-2) * x 13 * x 53 + (1) * x 53 * x 53 = 0 at e
  linarith only [e]
theorem rod15 (h : Root x) : d (x 52, x 53) (x 38, x 39) = x 92 := by
  unfold d
  have e : F x 15 = 0 := congrFun h.2 (15 : Fin 173)
  change (-1) * x 92 + (1) * x 38 * x 38 + (-2) * x 38 * x 52 + (1) * x 52 * x 52 + (1) * x 39 * x 39 + (-2) * x 39 * x 53 + (1) * x 53 * x 53 = 0 at e
  linarith only [e]
theorem rod16 (h : Root x) : d (x 54, x 55) (x 14, x 15) = x 92 := by
  unfold d
  have e : F x 16 = 0 := congrFun h.2 (16 : Fin 173)
  change (-1) * x 92 + (1) * x 14 * x 14 + (-2) * x 14 * x 54 + (1) * x 54 * x 54 + (1) * x 15 * x 15 + (-2) * x 15 * x 55 + (1) * x 55 * x 55 = 0 at e
  linarith only [e]
theorem rod17 (h : Root x) : d (x 54, x 55) (x 16, x 17) = x 92 := by
  unfold d
  have e : F x 17 = 0 := congrFun h.2 (17 : Fin 173)
  change (-1) * x 92 + (1) * x 16 * x 16 + (-2) * x 16 * x 54 + (1) * x 54 * x 54 + (1) * x 17 * x 17 + (-2) * x 17 * x 55 + (1) * x 55 * x 55 = 0 at e
  linarith only [e]
theorem rod18 (h : Root x) : d (x 56, x 57) (x 14, x 15) = x 92 := by
  unfold d
  have e : F x 18 = 0 := congrFun h.2 (18 : Fin 173)
  change (-1) * x 92 + (1) * x 14 * x 14 + (-2) * x 14 * x 56 + (1) * x 56 * x 56 + (1) * x 15 * x 15 + (-2) * x 15 * x 57 + (1) * x 57 * x 57 = 0 at e
  linarith only [e]
theorem rod19 (h : Root x) : d (x 56, x 57) (x 36, x 37) = x 92 := by
  unfold d
  have e : F x 19 = 0 := congrFun h.2 (19 : Fin 173)
  change (-1) * x 92 + (1) * x 36 * x 36 + (-2) * x 36 * x 56 + (1) * x 56 * x 56 + (1) * x 37 * x 37 + (-2) * x 37 * x 57 + (1) * x 57 * x 57 = 0 at e
  linarith only [e]
theorem rod20 (h : Root x) : d (x 58, x 59) (x 16, x 17) = x 92 := by
  unfold d
  have e : F x 20 = 0 := congrFun h.2 (20 : Fin 173)
  change (-1) * x 92 + (1) * x 16 * x 16 + (-2) * x 16 * x 58 + (1) * x 58 * x 58 + (1) * x 17 * x 17 + (-2) * x 17 * x 59 + (1) * x 59 * x 59 = 0 at e
  linarith only [e]
theorem rod21 (h : Root x) : d (x 58, x 59) (x 18, x 19) = x 92 := by
  unfold d
  have e : F x 21 = 0 := congrFun h.2 (21 : Fin 173)
  change (-1) * x 92 + (1) * x 18 * x 18 + (-2) * x 18 * x 58 + (1) * x 58 * x 58 + (1) * x 19 * x 19 + (-2) * x 19 * x 59 + (1) * x 59 * x 59 = 0 at e
  linarith only [e]
theorem rod22 (h : Root x) : d (x 60, x 61) (x 18, x 19) = x 92 := by
  unfold d
  have e : F x 22 = 0 := congrFun h.2 (22 : Fin 173)
  change (-1) * x 92 + (1) * x 18 * x 18 + (-2) * x 18 * x 60 + (1) * x 60 * x 60 + (1) * x 19 * x 19 + (-2) * x 19 * x 61 + (1) * x 61 * x 61 = 0 at e
  linarith only [e]
theorem rod23 (h : Root x) : d (x 60, x 61) (x 20, x 21) = x 92 := by
  unfold d
  have e : F x 23 = 0 := congrFun h.2 (23 : Fin 173)
  change (-1) * x 92 + (1) * x 20 * x 20 + (-2) * x 20 * x 60 + (1) * x 60 * x 60 + (1) * x 21 * x 21 + (-2) * x 21 * x 61 + (1) * x 61 * x 61 = 0 at e
  linarith only [e]
theorem rod24 (h : Root x) : d (x 62, x 63) (x 36, x 37) = x 92 := by
  unfold d
  have e : F x 24 = 0 := congrFun h.2 (24 : Fin 173)
  change (-1) * x 92 + (1) * x 36 * x 36 + (-2) * x 36 * x 62 + (1) * x 62 * x 62 + (1) * x 37 * x 37 + (-2) * x 37 * x 63 + (1) * x 63 * x 63 = 0 at e
  linarith only [e]
theorem rod25 (h : Root x) : d (x 62, x 63) (x 38, x 39) = x 92 := by
  unfold d
  have e : F x 25 = 0 := congrFun h.2 (25 : Fin 173)
  change (-1) * x 92 + (1) * x 38 * x 38 + (-2) * x 38 * x 62 + (1) * x 62 * x 62 + (1) * x 39 * x 39 + (-2) * x 39 * x 63 + (1) * x 63 * x 63 = 0 at e
  linarith only [e]
theorem rod26 (h : Root x) : d (x 64, x 65) (x 0, x 1) = x 92 := by
  unfold d
  have e : F x 26 = 0 := congrFun h.2 (26 : Fin 173)
  change (-1) * x 92 + (1) * x 0 * x 0 + (-2) * x 0 * x 64 + (1) * x 64 * x 64 + (1) * x 1 * x 1 + (-2) * x 1 * x 65 + (1) * x 65 * x 65 = 0 at e
  linarith only [e]
theorem rod27 (h : Root x) : d (x 64, x 65) (x 2, x 3) = x 92 := by
  unfold d
  have e : F x 27 = 0 := congrFun h.2 (27 : Fin 173)
  change (-1) * x 92 + (1) * x 2 * x 2 + (-2) * x 2 * x 64 + (1) * x 64 * x 64 + (1) * x 3 * x 3 + (-2) * x 3 * x 65 + (1) * x 65 * x 65 = 0 at e
  linarith only [e]
theorem rod28 (h : Root x) : d (x 64, x 65) (x 28, x 29) = x 92 := by
  unfold d
  have e : F x 28 = 0 := congrFun h.2 (28 : Fin 173)
  change (-1) * x 92 + (1) * x 28 * x 28 + (-2) * x 28 * x 64 + (1) * x 64 * x 64 + (1) * x 29 * x 29 + (-2) * x 29 * x 65 + (1) * x 65 * x 65 = 0 at e
  linarith only [e]
theorem rod29 (h : Root x) : d (x 66, x 67) (x 4, x 5) = x 92 := by
  unfold d
  have e : F x 29 = 0 := congrFun h.2 (29 : Fin 173)
  change (-1) * x 92 + (1) * x 4 * x 4 + (-2) * x 4 * x 66 + (1) * x 66 * x 66 + (1) * x 5 * x 5 + (-2) * x 5 * x 67 + (1) * x 67 * x 67 = 0 at e
  linarith only [e]
theorem rod30 (h : Root x) : d (x 66, x 67) (x 6, x 7) = x 92 := by
  unfold d
  have e : F x 30 = 0 := congrFun h.2 (30 : Fin 173)
  change (-1) * x 92 + (1) * x 6 * x 6 + (-2) * x 6 * x 66 + (1) * x 66 * x 66 + (1) * x 7 * x 7 + (-2) * x 7 * x 67 + (1) * x 67 * x 67 = 0 at e
  linarith only [e]
theorem rod31 (h : Root x) : d (x 66, x 67) (x 30, x 31) = x 92 := by
  unfold d
  have e : F x 31 = 0 := congrFun h.2 (31 : Fin 173)
  change (-1) * x 92 + (1) * x 30 * x 30 + (-2) * x 30 * x 66 + (1) * x 66 * x 66 + (1) * x 31 * x 31 + (-2) * x 31 * x 67 + (1) * x 67 * x 67 = 0 at e
  linarith only [e]
theorem rod32 (h : Root x) : d (x 68, x 69) (x 4, x 5) = x 92 := by
  unfold d
  have e : F x 32 = 0 := congrFun h.2 (32 : Fin 173)
  change (-1) * x 92 + (1) * x 4 * x 4 + (-2) * x 4 * x 68 + (1) * x 68 * x 68 + (1) * x 5 * x 5 + (-2) * x 5 * x 69 + (1) * x 69 * x 69 = 0 at e
  linarith only [e]
theorem rod33 (h : Root x) : d (x 68, x 69) (x 28, x 29) = x 92 := by
  unfold d
  have e : F x 33 = 0 := congrFun h.2 (33 : Fin 173)
  change (-1) * x 92 + (1) * x 28 * x 28 + (-2) * x 28 * x 68 + (1) * x 68 * x 68 + (1) * x 29 * x 29 + (-2) * x 29 * x 69 + (1) * x 69 * x 69 = 0 at e
  linarith only [e]
theorem rod34 (h : Root x) : d (x 68, x 69) (x 30, x 31) = x 92 := by
  unfold d
  have e : F x 34 = 0 := congrFun h.2 (34 : Fin 173)
  change (-1) * x 92 + (1) * x 30 * x 30 + (-2) * x 30 * x 68 + (1) * x 68 * x 68 + (1) * x 31 * x 31 + (-2) * x 31 * x 69 + (1) * x 69 * x 69 = 0 at e
  linarith only [e]
theorem rod35 (h : Root x) : d (x 70, x 71) (x 8, x 9) = x 92 := by
  unfold d
  have e : F x 35 = 0 := congrFun h.2 (35 : Fin 173)
  change (-1) * x 92 + (1) * x 8 * x 8 + (-2) * x 8 * x 70 + (1) * x 70 * x 70 + (1) * x 9 * x 9 + (-2) * x 9 * x 71 + (1) * x 71 * x 71 = 0 at e
  linarith only [e]
theorem rod36 (h : Root x) : d (x 70, x 71) (x 22, x 23) = x 92 := by
  unfold d
  have e : F x 36 = 0 := congrFun h.2 (36 : Fin 173)
  change (-1) * x 92 + (1) * x 22 * x 22 + (-2) * x 22 * x 70 + (1) * x 70 * x 70 + (1) * x 23 * x 23 + (-2) * x 23 * x 71 + (1) * x 71 * x 71 = 0 at e
  linarith only [e]
theorem rod37 (h : Root x) : d (x 70, x 71) (x 30, x 31) = x 92 := by
  unfold d
  have e : F x 37 = 0 := congrFun h.2 (37 : Fin 173)
  change (-1) * x 92 + (1) * x 30 * x 30 + (-2) * x 30 * x 70 + (1) * x 70 * x 70 + (1) * x 31 * x 31 + (-2) * x 31 * x 71 + (1) * x 71 * x 71 = 0 at e
  linarith only [e]
theorem rod38 (h : Root x) : d (x 72, x 73) (x 10, x 11) = x 92 := by
  unfold d
  have e : F x 38 = 0 := congrFun h.2 (38 : Fin 173)
  change (-1) * x 92 + (1) * x 10 * x 10 + (-2) * x 10 * x 72 + (1) * x 72 * x 72 + (1) * x 11 * x 11 + (-2) * x 11 * x 73 + (1) * x 73 * x 73 = 0 at e
  linarith only [e]
theorem rod39 (h : Root x) : d (x 72, x 73) (x 12, x 13) = x 92 := by
  unfold d
  have e : F x 39 = 0 := congrFun h.2 (39 : Fin 173)
  change (-1) * x 92 + (1) * x 12 * x 12 + (-2) * x 12 * x 72 + (1) * x 72 * x 72 + (1) * x 13 * x 13 + (-2) * x 13 * x 73 + (1) * x 73 * x 73 = 0 at e
  linarith only [e]
theorem rod40 (h : Root x) : d (x 72, x 73) (x 22, x 23) = x 92 := by
  unfold d
  have e : F x 40 = 0 := congrFun h.2 (40 : Fin 173)
  change (-1) * x 92 + (1) * x 22 * x 22 + (-2) * x 22 * x 72 + (1) * x 72 * x 72 + (1) * x 23 * x 23 + (-2) * x 23 * x 73 + (1) * x 73 * x 73 = 0 at e
  linarith only [e]
theorem rod41 (h : Root x) : d (x 74, x 75) (x 12, x 13) = x 92 := by
  unfold d
  have e : F x 41 = 0 := congrFun h.2 (41 : Fin 173)
  change (-1) * x 92 + (1) * x 12 * x 12 + (-2) * x 12 * x 74 + (1) * x 74 * x 74 + (1) * x 13 * x 13 + (-2) * x 13 * x 75 + (1) * x 75 * x 75 = 0 at e
  linarith only [e]
theorem rod42 (h : Root x) : d (x 74, x 75) (x 22, x 23) = x 92 := by
  unfold d
  have e : F x 42 = 0 := congrFun h.2 (42 : Fin 173)
  change (-1) * x 92 + (1) * x 22 * x 22 + (-2) * x 22 * x 74 + (1) * x 74 * x 74 + (1) * x 23 * x 23 + (-2) * x 23 * x 75 + (1) * x 75 * x 75 = 0 at e
  linarith only [e]
theorem rod43 (h : Root x) : d (x 74, x 75) (x 34, x 35) = x 92 := by
  unfold d
  have e : F x 43 = 0 := congrFun h.2 (43 : Fin 173)
  change (-1) * x 92 + (1) * x 34 * x 34 + (-2) * x 34 * x 74 + (1) * x 74 * x 74 + (1) * x 35 * x 35 + (-2) * x 35 * x 75 + (1) * x 75 * x 75 = 0 at e
  linarith only [e]
theorem rod44 (h : Root x) : d (x 76, x 77) (x 12, x 13) = x 92 := by
  unfold d
  have e : F x 44 = 0 := congrFun h.2 (44 : Fin 173)
  change (-1) * x 92 + (1) * x 12 * x 12 + (-2) * x 12 * x 76 + (1) * x 76 * x 76 + (1) * x 13 * x 13 + (-2) * x 13 * x 77 + (1) * x 77 * x 77 = 0 at e
  linarith only [e]
theorem rod45 (h : Root x) : d (x 76, x 77) (x 34, x 35) = x 92 := by
  unfold d
  have e : F x 45 = 0 := congrFun h.2 (45 : Fin 173)
  change (-1) * x 92 + (1) * x 34 * x 34 + (-2) * x 34 * x 76 + (1) * x 76 * x 76 + (1) * x 35 * x 35 + (-2) * x 35 * x 77 + (1) * x 77 * x 77 = 0 at e
  linarith only [e]
theorem rod46 (h : Root x) : d (x 76, x 77) (x 38, x 39) = x 92 := by
  unfold d
  have e : F x 46 = 0 := congrFun h.2 (46 : Fin 173)
  change (-1) * x 92 + (1) * x 38 * x 38 + (-2) * x 38 * x 76 + (1) * x 76 * x 76 + (1) * x 39 * x 39 + (-2) * x 39 * x 77 + (1) * x 77 * x 77 = 0 at e
  linarith only [e]
theorem rod47 (h : Root x) : d (x 78, x 79) (x 14, x 15) = x 92 := by
  unfold d
  have e : F x 47 = 0 := congrFun h.2 (47 : Fin 173)
  change (-1) * x 92 + (1) * x 14 * x 14 + (-2) * x 14 * x 78 + (1) * x 78 * x 78 + (1) * x 15 * x 15 + (-2) * x 15 * x 79 + (1) * x 79 * x 79 = 0 at e
  linarith only [e]
theorem rod48 (h : Root x) : d (x 78, x 79) (x 16, x 17) = x 92 := by
  unfold d
  have e : F x 48 = 0 := congrFun h.2 (48 : Fin 173)
  change (-1) * x 92 + (1) * x 16 * x 16 + (-2) * x 16 * x 78 + (1) * x 78 * x 78 + (1) * x 17 * x 17 + (-2) * x 17 * x 79 + (1) * x 79 * x 79 = 0 at e
  linarith only [e]
theorem rod49 (h : Root x) : d (x 78, x 79) (x 24, x 25) = x 92 := by
  unfold d
  have e : F x 49 = 0 := congrFun h.2 (49 : Fin 173)
  change (-1) * x 92 + (1) * x 24 * x 24 + (-2) * x 24 * x 78 + (1) * x 78 * x 78 + (1) * x 25 * x 25 + (-2) * x 25 * x 79 + (1) * x 79 * x 79 = 0 at e
  linarith only [e]
theorem rod50 (h : Root x) : d (x 80, x 81) (x 16, x 17) = x 92 := by
  unfold d
  have e : F x 50 = 0 := congrFun h.2 (50 : Fin 173)
  change (-1) * x 92 + (1) * x 16 * x 16 + (-2) * x 16 * x 80 + (1) * x 80 * x 80 + (1) * x 17 * x 17 + (-2) * x 17 * x 81 + (1) * x 81 * x 81 = 0 at e
  linarith only [e]
theorem rod51 (h : Root x) : d (x 80, x 81) (x 24, x 25) = x 92 := by
  unfold d
  have e : F x 51 = 0 := congrFun h.2 (51 : Fin 173)
  change (-1) * x 92 + (1) * x 24 * x 24 + (-2) * x 24 * x 80 + (1) * x 80 * x 80 + (1) * x 25 * x 25 + (-2) * x 25 * x 81 + (1) * x 81 * x 81 = 0 at e
  linarith only [e]
theorem rod52 (h : Root x) : d (x 80, x 81) (x 26, x 27) = x 92 := by
  unfold d
  have e : F x 52 = 0 := congrFun h.2 (52 : Fin 173)
  change (-1) * x 92 + (1) * x 26 * x 26 + (-2) * x 26 * x 80 + (1) * x 80 * x 80 + (1) * x 27 * x 27 + (-2) * x 27 * x 81 + (1) * x 81 * x 81 = 0 at e
  linarith only [e]
theorem rod53 (h : Root x) : d (x 82, x 83) (x 18, x 19) = x 92 := by
  unfold d
  have e : F x 53 = 0 := congrFun h.2 (53 : Fin 173)
  change (-1) * x 92 + (1) * x 18 * x 18 + (-2) * x 18 * x 82 + (1) * x 82 * x 82 + (1) * x 19 * x 19 + (-2) * x 19 * x 83 + (1) * x 83 * x 83 = 0 at e
  linarith only [e]
theorem rod54 (h : Root x) : d (x 82, x 83) (x 20, x 21) = x 92 := by
  unfold d
  have e : F x 54 = 0 := congrFun h.2 (54 : Fin 173)
  change (-1) * x 92 + (1) * x 20 * x 20 + (-2) * x 20 * x 82 + (1) * x 82 * x 82 + (1) * x 21 * x 21 + (-2) * x 21 * x 83 + (1) * x 83 * x 83 = 0 at e
  linarith only [e]
theorem rod55 (h : Root x) : d (x 82, x 83) (x 26, x 27) = x 92 := by
  unfold d
  have e : F x 55 = 0 := congrFun h.2 (55 : Fin 173)
  change (-1) * x 92 + (1) * x 26 * x 26 + (-2) * x 26 * x 82 + (1) * x 82 * x 82 + (1) * x 27 * x 27 + (-2) * x 27 * x 83 + (1) * x 83 * x 83 = 0 at e
  linarith only [e]
theorem rod56 (h : Root x) : d (x 84, x 85) (x 22, x 23) = x 92 := by
  unfold d
  have e : F x 56 = 0 := congrFun h.2 (56 : Fin 173)
  change (-1) * x 92 + (1) * x 22 * x 22 + (-2) * x 22 * x 84 + (1) * x 84 * x 84 + (1) * x 23 * x 23 + (-2) * x 23 * x 85 + (1) * x 85 * x 85 = 0 at e
  linarith only [e]
theorem rod57 (h : Root x) : d (x 84, x 85) (x 32, x 33) = x 92 := by
  unfold d
  have e : F x 57 = 0 := congrFun h.2 (57 : Fin 173)
  change (-1) * x 92 + (1) * x 32 * x 32 + (-2) * x 32 * x 84 + (1) * x 84 * x 84 + (1) * x 33 * x 33 + (-2) * x 33 * x 85 + (1) * x 85 * x 85 = 0 at e
  linarith only [e]
theorem rod58 (h : Root x) : d (x 84, x 85) (x 34, x 35) = x 92 := by
  unfold d
  have e : F x 58 = 0 := congrFun h.2 (58 : Fin 173)
  change (-1) * x 92 + (1) * x 34 * x 34 + (-2) * x 34 * x 84 + (1) * x 84 * x 84 + (1) * x 35 * x 35 + (-2) * x 35 * x 85 + (1) * x 85 * x 85 = 0 at e
  linarith only [e]
theorem rod59 (h : Root x) : d (x 86, x 87) (x 24, x 25) = x 92 := by
  unfold d
  have e : F x 59 = 0 := congrFun h.2 (59 : Fin 173)
  change (-1) * x 92 + (1) * x 24 * x 24 + (-2) * x 24 * x 86 + (1) * x 86 * x 86 + (1) * x 25 * x 25 + (-2) * x 25 * x 87 + (1) * x 87 * x 87 = 0 at e
  linarith only [e]
theorem rod60 (h : Root x) : d (x 86, x 87) (x 26, x 27) = x 92 := by
  unfold d
  have e : F x 60 = 0 := congrFun h.2 (60 : Fin 173)
  change (-1) * x 92 + (1) * x 26 * x 26 + (-2) * x 26 * x 86 + (1) * x 86 * x 86 + (1) * x 27 * x 27 + (-2) * x 27 * x 87 + (1) * x 87 * x 87 = 0 at e
  linarith only [e]
theorem rod61 (h : Root x) : d (x 86, x 87) (x 32, x 33) = x 92 := by
  unfold d
  have e : F x 61 = 0 := congrFun h.2 (61 : Fin 173)
  change (-1) * x 92 + (1) * x 32 * x 32 + (-2) * x 32 * x 86 + (1) * x 86 * x 86 + (1) * x 33 * x 33 + (-2) * x 33 * x 87 + (1) * x 87 * x 87 = 0 at e
  linarith only [e]
theorem rod62 (h : Root x) : d (x 88, x 89) (x 24, x 25) = x 92 := by
  unfold d
  have e : F x 62 = 0 := congrFun h.2 (62 : Fin 173)
  change (-1) * x 92 + (1) * x 24 * x 24 + (-2) * x 24 * x 88 + (1) * x 88 * x 88 + (1) * x 25 * x 25 + (-2) * x 25 * x 89 + (1) * x 89 * x 89 = 0 at e
  linarith only [e]
theorem rod63 (h : Root x) : d (x 88, x 89) (x 34, x 35) = x 92 := by
  unfold d
  have e : F x 63 = 0 := congrFun h.2 (63 : Fin 173)
  change (-1) * x 92 + (1) * x 34 * x 34 + (-2) * x 34 * x 88 + (1) * x 88 * x 88 + (1) * x 35 * x 35 + (-2) * x 35 * x 89 + (1) * x 89 * x 89 = 0 at e
  linarith only [e]
theorem rod64 (h : Root x) : d (x 88, x 89) (x 36, x 37) = x 92 := by
  unfold d
  have e : F x 64 = 0 := congrFun h.2 (64 : Fin 173)
  change (-1) * x 92 + (1) * x 36 * x 36 + (-2) * x 36 * x 88 + (1) * x 88 * x 88 + (1) * x 37 * x 37 + (-2) * x 37 * x 89 + (1) * x 89 * x 89 = 0 at e
  linarith only [e]
theorem rod65 (h : Root x) : d (x 90, x 91) (x 28, x 29) = x 92 := by
  unfold d
  have e : F x 65 = 0 := congrFun h.2 (65 : Fin 173)
  change (-1) * x 92 + (1) * x 28 * x 28 + (-2) * x 28 * x 90 + (1) * x 90 * x 90 + (1) * x 29 * x 29 + (-2) * x 29 * x 91 + (1) * x 91 * x 91 = 0 at e
  linarith only [e]
theorem rod66 (h : Root x) : d (x 90, x 91) (x 30, x 31) = x 92 := by
  unfold d
  have e : F x 66 = 0 := congrFun h.2 (66 : Fin 173)
  change (-1) * x 92 + (1) * x 30 * x 30 + (-2) * x 30 * x 90 + (1) * x 90 * x 90 + (1) * x 31 * x 31 + (-2) * x 31 * x 91 + (1) * x 91 * x 91 = 0 at e
  linarith only [e]
theorem rod67 (h : Root x) : d (x 90, x 91) (x 32, x 33) = x 92 := by
  unfold d
  have e : F x 67 = 0 := congrFun h.2 (67 : Fin 173)
  change (-1) * x 92 + (1) * x 32 * x 32 + (-2) * x 32 * x 90 + (1) * x 90 * x 90 + (1) * x 33 * x 33 + (-2) * x 33 * x 91 + (1) * x 91 * x 91 = 0 at e
  linarith only [e]
theorem sphere1 (h : Root x) : DiskCover.sq (x 40, x 41) = 1 := by
  unfold DiskCover.sq
  have e : F x 68 = 0 := congrFun h.2 (68 : Fin 173)
  change (-1) + (1) * x 40 * x 40 + (1) * x 41 * x 41 = 0 at e
  linarith only [e]
theorem sphere2 (h : Root x) : DiskCover.sq (x 42, x 43) = 1 := by
  unfold DiskCover.sq
  have e : F x 69 = 0 := congrFun h.2 (69 : Fin 173)
  change (-1) + (1) * x 42 * x 42 + (1) * x 43 * x 43 = 0 at e
  linarith only [e]
theorem sphere3 (h : Root x) : DiskCover.sq (x 44, x 45) = 1 := by
  unfold DiskCover.sq
  have e : F x 70 = 0 := congrFun h.2 (70 : Fin 173)
  change (-1) + (1) * x 44 * x 44 + (1) * x 45 * x 45 = 0 at e
  linarith only [e]
theorem sphere4 (h : Root x) : DiskCover.sq (x 46, x 47) = 1 := by
  unfold DiskCover.sq
  have e : F x 71 = 0 := congrFun h.2 (71 : Fin 173)
  change (-1) + (1) * x 46 * x 46 + (1) * x 47 * x 47 = 0 at e
  linarith only [e]
theorem sphere5 (h : Root x) : DiskCover.sq (x 48, x 49) = 1 := by
  unfold DiskCover.sq
  have e : F x 72 = 0 := congrFun h.2 (72 : Fin 173)
  change (-1) + (1) * x 48 * x 48 + (1) * x 49 * x 49 = 0 at e
  linarith only [e]
theorem sphere6 (h : Root x) : DiskCover.sq (x 50, x 51) = 1 := by
  unfold DiskCover.sq
  have e : F x 73 = 0 := congrFun h.2 (73 : Fin 173)
  change (-1) + (1) * x 50 * x 50 + (1) * x 51 * x 51 = 0 at e
  linarith only [e]
theorem sphere7 (h : Root x) : DiskCover.sq (x 52, x 53) = 1 := by
  unfold DiskCover.sq
  have e : F x 74 = 0 := congrFun h.2 (74 : Fin 173)
  change (-1) + (1) * x 52 * x 52 + (1) * x 53 * x 53 = 0 at e
  linarith only [e]
theorem sphere10 (h : Root x) : DiskCover.sq (x 54, x 55) = 1 := by
  unfold DiskCover.sq
  have e : F x 75 = 0 := congrFun h.2 (75 : Fin 173)
  change (-1) + (1) * x 54 * x 54 + (1) * x 55 * x 55 = 0 at e
  linarith only [e]
theorem sphere9 (h : Root x) : DiskCover.sq (x 56, x 57) = 1 := by
  unfold DiskCover.sq
  have e : F x 76 = 0 := congrFun h.2 (76 : Fin 173)
  change (-1) + (1) * x 56 * x 56 + (1) * x 57 * x 57 = 0 at e
  linarith only [e]
theorem sphere11 (h : Root x) : DiskCover.sq (x 58, x 59) = 1 := by
  unfold DiskCover.sq
  have e : F x 77 = 0 := congrFun h.2 (77 : Fin 173)
  change (-1) + (1) * x 58 * x 58 + (1) * x 59 * x 59 = 0 at e
  linarith only [e]
theorem sphere12 (h : Root x) : DiskCover.sq (x 60, x 61) = 1 := by
  unfold DiskCover.sq
  have e : F x 78 = 0 := congrFun h.2 (78 : Fin 173)
  change (-1) + (1) * x 60 * x 60 + (1) * x 61 * x 61 = 0 at e
  linarith only [e]
theorem sphere8 (h : Root x) : DiskCover.sq (x 62, x 63) = 1 := by
  unfold DiskCover.sq
  have e : F x 79 = 0 := congrFun h.2 (79 : Fin 173)
  change (-1) + (1) * x 62 * x 62 + (1) * x 63 * x 63 = 0 at e
  linarith only [e]
end
end Cover21
