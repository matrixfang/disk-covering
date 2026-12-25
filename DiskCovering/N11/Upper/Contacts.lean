import DiskCovering.N11.Exact.Frame
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
open Cover11 Finset

variable {z : Z}
theorem pinned_unit (h : Root z) : UnitRim (candidate z) := by
  intro i; fin_cases i
  · have e : (-1) + (1) * z 0 * z 0 + (1) * z 1 * z 1 = 0 := congrFun h.2 45
    change (z 0)^2+(z 1)^2=1; linarith only [e]
  · have e : (-1) + (1) * z 2 * z 2 + (1) * z 3 * z 3 = 0 := congrFun h.2 46
    change (z 2)^2+(z 3)^2=1; linarith only [e]
  · have e : (-1) + (1) * z 4 * z 4 + (1) * z 5 * z 5 = 0 := congrFun h.2 47
    change (z 4)^2+(z 5)^2=1; linarith only [e]
  · have e : (-1) + (1) * z 6 * z 6 + (1) * z 7 * z 7 = 0 := congrFun h.2 48
    change (z 6)^2+(z 7)^2=1; linarith only [e]
  · have e : (-1) + (1) * z 8 * z 8 + (1) * z 9 * z 9 = 0 := congrFun h.2 49
    change (z 8)^2+(z 9)^2=1; linarith only [e]
  · have e : (-1) + (1) * z 10 * z 10 + (1) * z 11 * z 11 = 0 := congrFun h.2 50
    change (z 10)^2+(z 11)^2=1; linarith only [e]
  · change (1:ℝ)^2+0^2=1; norm_num
  · have e : (-1) + (1) * z 12 * z 12 + (1) * z 13 * z 13 = 0 := congrFun h.2 51
    change (z 12)^2+(z 13)^2=1; linarith only [e]
  · have e : (-1) + (1) * z 14 * z 14 + (1) * z 15 * z 15 = 0 := congrFun h.2 52
    change (z 14)^2+(z 15)^2=1; linarith only [e]
theorem contacts (h : Root z) (i : Fin 51) (pos : 0 < wt z i) : sq ((candidate z).vec i) = z 56 := by
  fin_cases i
  · have a : (-1) * z 56 + (1) * z 0 * z 0 + (-2) * z 0 * z 34 + (1) * z 34 * z 34 + (1) * z 1 * z 1 + (-2) * z 1 * z 35 + (1) * z 35 * z 35 = 0 := congrFun h.2 0
    change (z 0-(z 34))^2+(z 1-(z 35))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 0 * z 0 + (-2) * z 0 * z 40 + (1) * z 40 * z 40 + (1) * z 1 * z 1 + (-2) * z 1 * z 41 + (1) * z 41 * z 41 = 0 := congrFun h.2 1
    change (z 0-(z 40))^2+(z 1-(z 41))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 2 * z 2 + (-2) * z 2 * z 36 + (1) * z 36 * z 36 + (1) * z 3 * z 3 + (-2) * z 3 * z 37 + (1) * z 37 * z 37 = 0 := congrFun h.2 2
    change (z 2-(z 36))^2+(z 3-(z 37))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 2 * z 2 + (-2) * z 2 * z 34 + (1) * z 34 * z 34 + (1) * z 3 * z 3 + (-2) * z 3 * z 35 + (1) * z 35 * z 35 = 0 := congrFun h.2 3
    change (z 2-(z 34))^2+(z 3-(z 35))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 4 * z 4 + (-2) * z 4 * z 42 + (1) * z 42 * z 42 + (1) * z 5 * z 5 + (-2) * z 5 * z 43 + (1) * z 43 * z 43 = 0 := congrFun h.2 4
    change (z 4-(z 42))^2+(z 5-(z 43))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 4 * z 4 + (-2) * z 4 * z 36 + (1) * z 36 * z 36 + (1) * z 5 * z 5 + (-2) * z 5 * z 37 + (1) * z 37 * z 37 = 0 := congrFun h.2 5
    change (z 4-(z 36))^2+(z 5-(z 37))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 6 * z 6 + (-2) * z 6 * z 44 + (1) * z 44 * z 44 + (1) * z 7 * z 7 + (-2) * z 7 * z 45 + (1) * z 45 * z 45 = 0 := congrFun h.2 6
    change (z 6-(z 44))^2+(z 7-(z 45))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 6 * z 6 + (-2) * z 6 * z 42 + (1) * z 42 * z 42 + (1) * z 7 * z 7 + (-2) * z 7 * z 43 + (1) * z 43 * z 43 = 0 := congrFun h.2 7
    change (z 6-(z 42))^2+(z 7-(z 43))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 8 * z 8 + (-2) * z 8 * z 50 + (1) * z 50 * z 50 + (1) * z 9 * z 9 + (-2) * z 9 * z 51 + (1) * z 51 * z 51 = 0 := congrFun h.2 8
    change (z 8-(z 50))^2+(z 9-(z 51))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 8 * z 8 + (-2) * z 8 * z 44 + (1) * z 44 * z 44 + (1) * z 9 * z 9 + (-2) * z 9 * z 45 + (1) * z 45 * z 45 = 0 := congrFun h.2 9
    change (z 8-(z 44))^2+(z 9-(z 45))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 10 * z 10 + (-2) * z 10 * z 52 + (1) * z 52 * z 52 + (1) * z 11 * z 11 + (-2) * z 11 * z 53 + (1) * z 53 * z 53 = 0 := congrFun h.2 10
    change (z 10-(z 52))^2+(z 11-(z 53))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 10 * z 10 + (-2) * z 10 * z 50 + (1) * z 50 * z 50 + (1) * z 11 * z 11 + (-2) * z 11 * z 51 + (1) * z 51 * z 51 = 0 := congrFun h.2 11
    change (z 10-(z 50))^2+(z 11-(z 51))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) + (-2) * z 54 + (1) * z 54 * z 54 + (1) * z 55 * z 55 = 0 := congrFun h.2 12
    change (1-(z 54))^2+(0-(z 55))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) + (-2) * z 52 + (1) * z 52 * z 52 + (1) * z 53 * z 53 = 0 := congrFun h.2 13
    change (1-(z 52))^2+(0-(z 53))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 12 * z 12 + (-2) * z 12 * z 48 + (1) * z 48 * z 48 + (1) * z 13 * z 13 + (-2) * z 13 * z 49 + (1) * z 49 * z 49 = 0 := congrFun h.2 14
    change (z 12-(z 48))^2+(z 13-(z 49))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 12 * z 12 + (-2) * z 12 * z 54 + (1) * z 54 * z 54 + (1) * z 13 * z 13 + (-2) * z 13 * z 55 + (1) * z 55 * z 55 = 0 := congrFun h.2 15
    change (z 12-(z 54))^2+(z 13-(z 55))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 14 * z 14 + (-2) * z 14 * z 40 + (1) * z 40 * z 40 + (1) * z 15 * z 15 + (-2) * z 15 * z 41 + (1) * z 41 * z 41 = 0 := congrFun h.2 16
    change (z 14-(z 40))^2+(z 15-(z 41))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 14 * z 14 + (-2) * z 14 * z 48 + (1) * z 48 * z 48 + (1) * z 15 * z 15 + (-2) * z 15 * z 49 + (1) * z 49 * z 49 = 0 := congrFun h.2 17
    change (z 14-(z 48))^2+(z 15-(z 49))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 16 * z 16 + (-2) * z 16 * z 34 + (1) * z 34 * z 34 + (1) * z 17 * z 17 + (-2) * z 17 * z 35 + (1) * z 35 * z 35 = 0 := congrFun h.2 18
    change (z 16-(z 34))^2+(z 17-(z 35))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 16 * z 16 + (-2) * z 16 * z 36 + (1) * z 36 * z 36 + (1) * z 17 * z 17 + (-2) * z 17 * z 37 + (1) * z 37 * z 37 = 0 := congrFun h.2 19
    change (z 16-(z 36))^2+(z 17-(z 37))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 16 * z 16 + (-2) * z 16 * z 38 + (1) * z 38 * z 38 + (1) * z 17 * z 17 + (-2) * z 17 * z 39 + (1) * z 39 * z 39 = 0 := congrFun h.2 20
    change (z 16-(z 38))^2+(z 17-(z 39))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 18 * z 18 + (-2) * z 18 * z 34 + (1) * z 34 * z 34 + (1) * z 19 * z 19 + (-2) * z 19 * z 35 + (1) * z 35 * z 35 = 0 := congrFun h.2 21
    change (z 18-(z 34))^2+(z 19-(z 35))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 18 * z 18 + (-2) * z 18 * z 38 + (1) * z 38 * z 38 + (1) * z 19 * z 19 + (-2) * z 19 * z 39 + (1) * z 39 * z 39 = 0 := congrFun h.2 22
    change (z 18-(z 38))^2+(z 19-(z 39))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 18 * z 18 + (-2) * z 18 * z 40 + (1) * z 40 * z 40 + (1) * z 19 * z 19 + (-2) * z 19 * z 41 + (1) * z 41 * z 41 = 0 := congrFun h.2 23
    change (z 18-(z 40))^2+(z 19-(z 41))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 20 * z 20 + (-2) * z 20 * z 36 + (1) * z 36 * z 36 + (1) * z 21 * z 21 + (-2) * z 21 * z 37 + (1) * z 37 * z 37 = 0 := congrFun h.2 24
    change (z 20-(z 36))^2+(z 21-(z 37))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 20 * z 20 + (-2) * z 20 * z 42 + (1) * z 42 * z 42 + (1) * z 21 * z 21 + (-2) * z 21 * z 43 + (1) * z 43 * z 43 = 0 := congrFun h.2 25
    change (z 20-(z 42))^2+(z 21-(z 43))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 20 * z 20 + (-2) * z 20 * z 38 + (1) * z 38 * z 38 + (1) * z 21 * z 21 + (-2) * z 21 * z 39 + (1) * z 39 * z 39 = 0 := congrFun h.2 26
    change (z 20-(z 38))^2+(z 21-(z 39))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 22 * z 22 + (-2) * z 22 * z 38 + (1) * z 38 * z 38 + (1) * z 23 * z 23 + (-2) * z 23 * z 39 + (1) * z 39 * z 39 = 0 := congrFun h.2 27
    change (z 22-(z 38))^2+(z 23-(z 39))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 22 * z 22 + (-2) * z 22 * z 46 + (1) * z 46 * z 46 + (1) * z 23 * z 23 + (-2) * z 23 * z 47 + (1) * z 47 * z 47 = 0 := congrFun h.2 28
    change (z 22-(z 46))^2+(z 23-(z 47))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 22 * z 22 + (-2) * z 22 * z 40 + (1) * z 40 * z 40 + (1) * z 23 * z 23 + (-2) * z 23 * z 41 + (1) * z 41 * z 41 = 0 := congrFun h.2 29
    change (z 22-(z 40))^2+(z 23-(z 41))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 24 * z 24 + (-2) * z 24 * z 38 + (1) * z 38 * z 38 + (1) * z 25 * z 25 + (-2) * z 25 * z 39 + (1) * z 39 * z 39 = 0 := congrFun h.2 30
    change (z 24-(z 38))^2+(z 25-(z 39))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 24 * z 24 + (-2) * z 24 * z 42 + (1) * z 42 * z 42 + (1) * z 25 * z 25 + (-2) * z 25 * z 43 + (1) * z 43 * z 43 = 0 := congrFun h.2 31
    change (z 24-(z 42))^2+(z 25-(z 43))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 24 * z 24 + (-2) * z 24 * z 44 + (1) * z 44 * z 44 + (1) * z 25 * z 25 + (-2) * z 25 * z 45 + (1) * z 45 * z 45 = 0 := congrFun h.2 32
    change (z 24-(z 44))^2+(z 25-(z 45))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 26 * z 26 + (-2) * z 26 * z 38 + (1) * z 38 * z 38 + (1) * z 27 * z 27 + (-2) * z 27 * z 39 + (1) * z 39 * z 39 = 0 := congrFun h.2 33
    change (z 26-(z 38))^2+(z 27-(z 39))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 26 * z 26 + (-2) * z 26 * z 44 + (1) * z 44 * z 44 + (1) * z 27 * z 27 + (-2) * z 27 * z 45 + (1) * z 45 * z 45 = 0 := congrFun h.2 34
    change (z 26-(z 44))^2+(z 27-(z 45))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 26 * z 26 + (-2) * z 26 * z 46 + (1) * z 46 * z 46 + (1) * z 27 * z 27 + (-2) * z 27 * z 47 + (1) * z 47 * z 47 = 0 := congrFun h.2 35
    change (z 26-(z 46))^2+(z 27-(z 47))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 28 * z 28 + (-2) * z 28 * z 40 + (1) * z 40 * z 40 + (1) * z 29 * z 29 + (-2) * z 29 * z 41 + (1) * z 41 * z 41 = 0 := congrFun h.2 36
    change (z 28-(z 40))^2+(z 29-(z 41))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 28 * z 28 + (-2) * z 28 * z 46 + (1) * z 46 * z 46 + (1) * z 29 * z 29 + (-2) * z 29 * z 47 + (1) * z 47 * z 47 = 0 := congrFun h.2 37
    change (z 28-(z 46))^2+(z 29-(z 47))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 28 * z 28 + (-2) * z 28 * z 48 + (1) * z 48 * z 48 + (1) * z 29 * z 29 + (-2) * z 29 * z 49 + (1) * z 49 * z 49 = 0 := congrFun h.2 38
    change (z 28-(z 48))^2+(z 29-(z 49))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 30 * z 30 + (-2) * z 30 * z 44 + (1) * z 44 * z 44 + (1) * z 31 * z 31 + (-2) * z 31 * z 45 + (1) * z 45 * z 45 = 0 := congrFun h.2 39
    change (z 30-(z 44))^2+(z 31-(z 45))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 30 * z 30 + (-2) * z 30 * z 50 + (1) * z 50 * z 50 + (1) * z 31 * z 31 + (-2) * z 31 * z 51 + (1) * z 51 * z 51 = 0 := congrFun h.2 40
    change (z 30-(z 50))^2+(z 31-(z 51))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 30 * z 30 + (-2) * z 30 * z 46 + (1) * z 46 * z 46 + (1) * z 31 * z 31 + (-2) * z 31 * z 47 + (1) * z 47 * z 47 = 0 := congrFun h.2 41
    change (z 30-(z 46))^2+(z 31-(z 47))^2=z 56; linarith only [a]
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · have a : (-1) * z 56 + (1) * z 32 * z 32 + (-2) * z 32 * z 46 + (1) * z 46 * z 46 + (1) * z 33 * z 33 + (-2) * z 33 * z 47 + (1) * z 47 * z 47 = 0 := congrFun h.2 42
    change (z 32-(z 46))^2+(z 33-(z 47))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 32 * z 32 + (-2) * z 32 * z 52 + (1) * z 52 * z 52 + (1) * z 33 * z 33 + (-2) * z 33 * z 53 + (1) * z 53 * z 53 = 0 := congrFun h.2 43
    change (z 32-(z 52))^2+(z 33-(z 53))^2=z 56; linarith only [a]
  · have a : (-1) * z 56 + (1) * z 32 * z 32 + (-2) * z 32 * z 54 + (1) * z 54 * z 54 + (1) * z 33 * z 33 + (-2) * z 33 * z 55 + (1) * z 55 * z 55 = 0 := congrFun h.2 44
    change (z 32-(z 54))^2+(z 33-(z 55))^2=z 56; linarith only [a]
theorem positive_weights (hz : z ∈ box) (i : Fin 51) : wt z i = 0 ∨ 1/400 ≤ wt z i := by
  fin_cases i
  · right; change 1/400 ≤ z 57; linarith only [abs_le.mp (tight57 hz)]
  · right; change 1/400 ≤ z 58; linarith only [abs_le.mp (tight58 hz)]
  · right; change 1/400 ≤ z 59; linarith only [abs_le.mp (tight59 hz)]
  · right; change 1/400 ≤ z 60; linarith only [abs_le.mp (tight60 hz)]
  · right; change 1/400 ≤ z 61; linarith only [abs_le.mp (tight61 hz)]
  · right; change 1/400 ≤ z 62; linarith only [abs_le.mp (tight62 hz)]
  · right; change 1/400 ≤ z 63; linarith only [abs_le.mp (tight63 hz)]
  · right; change 1/400 ≤ z 64; linarith only [abs_le.mp (tight64 hz)]
  · right; change 1/400 ≤ z 65; linarith only [abs_le.mp (tight65 hz)]
  · right; change 1/400 ≤ z 66; linarith only [abs_le.mp (tight66 hz)]
  · right; change 1/400 ≤ z 67; linarith only [abs_le.mp (tight67 hz)]
  · right; change 1/400 ≤ z 68; linarith only [abs_le.mp (tight68 hz)]
  · right; change 1/400 ≤ z 69; linarith only [abs_le.mp (tight69 hz)]
  · right; change 1/400 ≤ z 70; linarith only [abs_le.mp (tight70 hz)]
  · right; change 1/400 ≤ z 71; linarith only [abs_le.mp (tight71 hz)]
  · right; change 1/400 ≤ z 72; linarith only [abs_le.mp (tight72 hz)]
  · right; change 1/400 ≤ z 73; linarith only [abs_le.mp (tight73 hz)]
  · right; change 1/400 ≤ z 74; linarith only [abs_le.mp (tight74 hz)]
  · right; change 1/400 ≤ z 75; linarith only [abs_le.mp (tight75 hz)]
  · right; change 1/400 ≤ z 76; linarith only [abs_le.mp (tight76 hz)]
  · right; change 1/400 ≤ z 77; linarith only [abs_le.mp (tight77 hz)]
  · right; change 1/400 ≤ z 78; linarith only [abs_le.mp (tight78 hz)]
  · right; change 1/400 ≤ z 79; linarith only [abs_le.mp (tight79 hz)]
  · right; change 1/400 ≤ z 80; linarith only [abs_le.mp (tight80 hz)]
  · right; change 1/400 ≤ z 81; linarith only [abs_le.mp (tight81 hz)]
  · right; change 1/400 ≤ z 82; linarith only [abs_le.mp (tight82 hz)]
  · right; change 1/400 ≤ z 83; linarith only [abs_le.mp (tight83 hz)]
  · right; change 1/400 ≤ z 84; linarith only [abs_le.mp (tight84 hz)]
  · right; change 1/400 ≤ z 85; linarith only [abs_le.mp (tight85 hz)]
  · right; change 1/400 ≤ z 86; linarith only [abs_le.mp (tight86 hz)]
  · right; change 1/400 ≤ z 87; linarith only [abs_le.mp (tight87 hz)]
  · right; change 1/400 ≤ z 88; linarith only [abs_le.mp (tight88 hz)]
  · right; change 1/400 ≤ z 89; linarith only [abs_le.mp (tight89 hz)]
  · right; change 1/400 ≤ z 90; linarith only [abs_le.mp (tight90 hz)]
  · right; change 1/400 ≤ z 91; linarith only [abs_le.mp (tight91 hz)]
  · right; change 1/400 ≤ z 92; linarith only [abs_le.mp (tight92 hz)]
  · right; change 1/400 ≤ z 93; linarith only [abs_le.mp (tight93 hz)]
  · right; change 1/400 ≤ z 94; linarith only [abs_le.mp (tight94 hz)]
  · right; change 1/400 ≤ z 95; linarith only [abs_le.mp (tight95 hz)]
  · right; change 1/400 ≤ z 96; linarith only [abs_le.mp (tight96 hz)]
  · right; change 1/400 ≤ z 97; linarith only [abs_le.mp (tight97 hz)]
  · right; change 1/400 ≤ z 98; linarith only [abs_le.mp (tight98 hz)]
  · left; rfl
  · left; rfl
  · left; rfl
  · left; rfl
  · left; rfl
  · left; rfl
  · right; change 1/400 ≤ z 99; linarith only [abs_le.mp (tight99 hz)]
  · right; change 1/400 ≤ z 100; linarith only [abs_le.mp (tight100 hz)]
  · right; change 1/400 ≤ z 101; linarith only [abs_le.mp (tight101 hz)]
theorem lambda_pos (hz : z ∈ box) (i : Fin 9) : 0 ≤ lam z i := by
  fin_cases i
  · change 0 ≤ z 102; linarith only [abs_le.mp (tight102 hz)]
  · change 0 ≤ z 103; linarith only [abs_le.mp (tight103 hz)]
  · change 0 ≤ z 104; linarith only [abs_le.mp (tight104 hz)]
  · change 0 ≤ z 105; linarith only [abs_le.mp (tight105 hz)]
  · change 0 ≤ z 106; linarith only [abs_le.mp (tight106 hz)]
  · change 0 ≤ z 107; linarith only [abs_le.mp (tight107 hz)]
  · exact le_rfl
  · change 0 ≤ z 108; linarith only [abs_le.mp (tight108 hz)]
  · change 0 ≤ z 109; linarith only [abs_le.mp (tight109 hz)]
theorem lambda_sum (hz : z ∈ box) : ∑ i, lam z i ≤ 3/20 := by
  rw [unfold9]
  change z 102+z 103+z 104+z 105+z 106+z 107+0+z 108+z 109 ≤ 3/20
  linarith only [abs_le.mp (tight102 hz),abs_le.mp (tight103 hz),abs_le.mp (tight104 hz),abs_le.mp (tight105 hz),abs_le.mp (tight106 hz),abs_le.mp (tight107 hz),abs_le.mp (tight108 hz),abs_le.mp (tight109 hz)]
#print axioms contacts
end DiskCover.Plantri.Grid
