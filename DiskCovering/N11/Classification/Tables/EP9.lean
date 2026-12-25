import DiskCovering.N11.Classification.State
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem pick9_0_1 {t} {s : State 9 t} (h : Need s (0, 1))
    (case0 : Pick s (0, 1, 2) → False) (case1 : Pick s (0, 1, 8) → False) (case2 : Pick s (0, 1, 9) → False) (case3 : Pick s (0, 1, 10) → False) : False := by
  have cases : Pick s (0, 1, 2) ∨ Pick s (0, 1, 8) ∨ Pick s (0, 1, 9) ∨ Pick s (0, 1, 10) ∨ False := choices h [(0, 1, 2), (0, 1, 8), (0, 1, 9), (0, 1, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_0_2 {t} {s : State 9 t} (h : Need s (0, 2))
    (case0 : Pick s (0, 2, 9) → False) (case1 : Pick s (0, 2, 10) → False) : False := by
  have cases : Pick s (0, 2, 9) ∨ Pick s (0, 2, 10) ∨ False := choices h [(0, 2, 9), (0, 2, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_0_7 {t} {s : State 9 t} (h : Need s (0, 7))
    (case0 : Pick s (0, 7, 8) → False) (case1 : Pick s (0, 7, 9) → False) (case2 : Pick s (0, 7, 10) → False) : False := by
  have cases : Pick s (0, 7, 8) ∨ Pick s (0, 7, 9) ∨ Pick s (0, 7, 10) ∨ False := choices h [(0, 7, 8), (0, 7, 9), (0, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_0_9 {t} {s : State 9 t} (h : Need s (0, 9))
    (case0 : Pick s (0, 9, 2) → False) (case1 : Pick s (0, 9, 7) → False) (case2 : Pick s (0, 9, 8) → False) (case3 : Pick s (0, 9, 10) → False) : False := by
  have cases : Pick s (0, 9, 2) ∨ Pick s (0, 9, 7) ∨ Pick s (0, 9, 8) ∨ Pick s (0, 9, 10) ∨ False := choices h [(0, 9, 2), (0, 9, 7), (0, 9, 8), (0, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_0_10 {t} {s : State 9 t} (h : Need s (0, 10))
    (case0 : Pick s (0, 10, 2) → False) (case1 : Pick s (0, 10, 7) → False) (case2 : Pick s (0, 10, 8) → False) (case3 : Pick s (0, 10, 9) → False) : False := by
  have cases : Pick s (0, 10, 2) ∨ Pick s (0, 10, 7) ∨ Pick s (0, 10, 8) ∨ Pick s (0, 10, 9) ∨ False := choices h [(0, 10, 2), (0, 10, 7), (0, 10, 8), (0, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_1_2 {t} {s : State 9 t} (h : Need s (1, 2))
    (case0 : Pick s (0, 1, 2) → False) (case1 : Pick s (1, 2, 3) → False) (case2 : Pick s (1, 2, 9) → False) (case3 : Pick s (1, 2, 10) → False) : False := by
  have cases : Pick s (0, 1, 2) ∨ Pick s (1, 2, 3) ∨ Pick s (1, 2, 9) ∨ Pick s (1, 2, 10) ∨ False := choices h [(0, 1, 2), (1, 2, 3), (1, 2, 9), (1, 2, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_1_3 {t} {s : State 9 t} (h : Need s (1, 3))
    (case0 : Pick s (1, 3, 9) → False) (case1 : Pick s (1, 3, 10) → False) : False := by
  have cases : Pick s (1, 3, 9) ∨ Pick s (1, 3, 10) ∨ False := choices h [(1, 3, 9), (1, 3, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_1_8 {t} {s : State 9 t} (h : Need s (1, 8))
    (case0 : Pick s (0, 1, 8) → False) (case1 : Pick s (1, 8, 9) → False) (case2 : Pick s (1, 8, 10) → False) : False := by
  have cases : Pick s (0, 1, 8) ∨ Pick s (1, 8, 9) ∨ Pick s (1, 8, 10) ∨ False := choices h [(0, 1, 8), (1, 8, 9), (1, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_1_9 {t} {s : State 9 t} (h : Need s (1, 9))
    (case0 : Pick s (0, 1, 9) → False) (case1 : Pick s (1, 9, 3) → False) (case2 : Pick s (1, 9, 8) → False) (case3 : Pick s (1, 9, 10) → False) : False := by
  have cases : Pick s (0, 1, 9) ∨ Pick s (1, 9, 3) ∨ Pick s (1, 9, 8) ∨ Pick s (1, 9, 10) ∨ False := choices h [(0, 1, 9), (1, 9, 3), (1, 9, 8), (1, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_1_10 {t} {s : State 9 t} (h : Need s (1, 10))
    (case0 : Pick s (0, 1, 10) → False) (case1 : Pick s (1, 10, 3) → False) (case2 : Pick s (1, 10, 8) → False) (case3 : Pick s (1, 10, 9) → False) : False := by
  have cases : Pick s (0, 1, 10) ∨ Pick s (1, 10, 3) ∨ Pick s (1, 10, 8) ∨ Pick s (1, 10, 9) ∨ False := choices h [(0, 1, 10), (1, 10, 3), (1, 10, 8), (1, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_2_0 {t} {s : State 9 t} (h : Need s (2, 0))
    (case0 : Pick s (0, 1, 2) → False) (case1 : Pick s (0, 9, 2) → False) (case2 : Pick s (0, 10, 2) → False) : False := by
  have cases : Pick s (0, 1, 2) ∨ Pick s (0, 9, 2) ∨ Pick s (0, 10, 2) ∨ False := choices h [(0, 1, 2), (0, 9, 2), (0, 10, 2)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_2_3 {t} {s : State 9 t} (h : Need s (2, 3))
    (case0 : Pick s (1, 2, 3) → False) (case1 : Pick s (2, 3, 4) → False) (case2 : Pick s (2, 3, 9) → False) (case3 : Pick s (2, 3, 10) → False) : False := by
  have cases : Pick s (1, 2, 3) ∨ Pick s (2, 3, 4) ∨ Pick s (2, 3, 9) ∨ Pick s (2, 3, 10) ∨ False := choices h [(1, 2, 3), (2, 3, 4), (2, 3, 9), (2, 3, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_2_4 {t} {s : State 9 t} (h : Need s (2, 4))
    (case0 : Pick s (2, 4, 9) → False) (case1 : Pick s (2, 4, 10) → False) : False := by
  have cases : Pick s (2, 4, 9) ∨ Pick s (2, 4, 10) ∨ False := choices h [(2, 4, 9), (2, 4, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_2_9 {t} {s : State 9 t} (h : Need s (2, 9))
    (case0 : Pick s (0, 2, 9) → False) (case1 : Pick s (1, 2, 9) → False) (case2 : Pick s (2, 9, 4) → False) (case3 : Pick s (2, 9, 10) → False) : False := by
  have cases : Pick s (0, 2, 9) ∨ Pick s (1, 2, 9) ∨ Pick s (2, 9, 4) ∨ Pick s (2, 9, 10) ∨ False := choices h [(0, 2, 9), (1, 2, 9), (2, 9, 4), (2, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_2_10 {t} {s : State 9 t} (h : Need s (2, 10))
    (case0 : Pick s (0, 2, 10) → False) (case1 : Pick s (1, 2, 10) → False) (case2 : Pick s (2, 10, 4) → False) (case3 : Pick s (2, 10, 9) → False) : False := by
  have cases : Pick s (0, 2, 10) ∨ Pick s (1, 2, 10) ∨ Pick s (2, 10, 4) ∨ Pick s (2, 10, 9) ∨ False := choices h [(0, 2, 10), (1, 2, 10), (2, 10, 4), (2, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_3_1 {t} {s : State 9 t} (h : Need s (3, 1))
    (case0 : Pick s (1, 2, 3) → False) (case1 : Pick s (1, 9, 3) → False) (case2 : Pick s (1, 10, 3) → False) : False := by
  have cases : Pick s (1, 2, 3) ∨ Pick s (1, 9, 3) ∨ Pick s (1, 10, 3) ∨ False := choices h [(1, 2, 3), (1, 9, 3), (1, 10, 3)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_3_4 {t} {s : State 9 t} (h : Need s (3, 4))
    (case0 : Pick s (2, 3, 4) → False) (case1 : Pick s (3, 4, 5) → False) (case2 : Pick s (3, 4, 9) → False) (case3 : Pick s (3, 4, 10) → False) : False := by
  have cases : Pick s (2, 3, 4) ∨ Pick s (3, 4, 5) ∨ Pick s (3, 4, 9) ∨ Pick s (3, 4, 10) ∨ False := choices h [(2, 3, 4), (3, 4, 5), (3, 4, 9), (3, 4, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_3_5 {t} {s : State 9 t} (h : Need s (3, 5))
    (case0 : Pick s (3, 5, 9) → False) (case1 : Pick s (3, 5, 10) → False) : False := by
  have cases : Pick s (3, 5, 9) ∨ Pick s (3, 5, 10) ∨ False := choices h [(3, 5, 9), (3, 5, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_3_9 {t} {s : State 9 t} (h : Need s (3, 9))
    (case0 : Pick s (1, 3, 9) → False) (case1 : Pick s (2, 3, 9) → False) (case2 : Pick s (3, 9, 5) → False) (case3 : Pick s (3, 9, 10) → False) : False := by
  have cases : Pick s (1, 3, 9) ∨ Pick s (2, 3, 9) ∨ Pick s (3, 9, 5) ∨ Pick s (3, 9, 10) ∨ False := choices h [(1, 3, 9), (2, 3, 9), (3, 9, 5), (3, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_3_10 {t} {s : State 9 t} (h : Need s (3, 10))
    (case0 : Pick s (1, 3, 10) → False) (case1 : Pick s (2, 3, 10) → False) (case2 : Pick s (3, 10, 5) → False) (case3 : Pick s (3, 10, 9) → False) : False := by
  have cases : Pick s (1, 3, 10) ∨ Pick s (2, 3, 10) ∨ Pick s (3, 10, 5) ∨ Pick s (3, 10, 9) ∨ False := choices h [(1, 3, 10), (2, 3, 10), (3, 10, 5), (3, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_4_2 {t} {s : State 9 t} (h : Need s (4, 2))
    (case0 : Pick s (2, 3, 4) → False) (case1 : Pick s (2, 9, 4) → False) (case2 : Pick s (2, 10, 4) → False) : False := by
  have cases : Pick s (2, 3, 4) ∨ Pick s (2, 9, 4) ∨ Pick s (2, 10, 4) ∨ False := choices h [(2, 3, 4), (2, 9, 4), (2, 10, 4)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_4_5 {t} {s : State 9 t} (h : Need s (4, 5))
    (case0 : Pick s (3, 4, 5) → False) (case1 : Pick s (4, 5, 6) → False) (case2 : Pick s (4, 5, 9) → False) (case3 : Pick s (4, 5, 10) → False) : False := by
  have cases : Pick s (3, 4, 5) ∨ Pick s (4, 5, 6) ∨ Pick s (4, 5, 9) ∨ Pick s (4, 5, 10) ∨ False := choices h [(3, 4, 5), (4, 5, 6), (4, 5, 9), (4, 5, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_4_6 {t} {s : State 9 t} (h : Need s (4, 6))
    (case0 : Pick s (4, 6, 9) → False) (case1 : Pick s (4, 6, 10) → False) : False := by
  have cases : Pick s (4, 6, 9) ∨ Pick s (4, 6, 10) ∨ False := choices h [(4, 6, 9), (4, 6, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_4_9 {t} {s : State 9 t} (h : Need s (4, 9))
    (case0 : Pick s (2, 4, 9) → False) (case1 : Pick s (3, 4, 9) → False) (case2 : Pick s (4, 9, 6) → False) (case3 : Pick s (4, 9, 10) → False) : False := by
  have cases : Pick s (2, 4, 9) ∨ Pick s (3, 4, 9) ∨ Pick s (4, 9, 6) ∨ Pick s (4, 9, 10) ∨ False := choices h [(2, 4, 9), (3, 4, 9), (4, 9, 6), (4, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_4_10 {t} {s : State 9 t} (h : Need s (4, 10))
    (case0 : Pick s (2, 4, 10) → False) (case1 : Pick s (3, 4, 10) → False) (case2 : Pick s (4, 10, 6) → False) (case3 : Pick s (4, 10, 9) → False) : False := by
  have cases : Pick s (2, 4, 10) ∨ Pick s (3, 4, 10) ∨ Pick s (4, 10, 6) ∨ Pick s (4, 10, 9) ∨ False := choices h [(2, 4, 10), (3, 4, 10), (4, 10, 6), (4, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_5_3 {t} {s : State 9 t} (h : Need s (5, 3))
    (case0 : Pick s (3, 4, 5) → False) (case1 : Pick s (3, 9, 5) → False) (case2 : Pick s (3, 10, 5) → False) : False := by
  have cases : Pick s (3, 4, 5) ∨ Pick s (3, 9, 5) ∨ Pick s (3, 10, 5) ∨ False := choices h [(3, 4, 5), (3, 9, 5), (3, 10, 5)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_5_6 {t} {s : State 9 t} (h : Need s (5, 6))
    (case0 : Pick s (4, 5, 6) → False) (case1 : Pick s (5, 6, 7) → False) (case2 : Pick s (5, 6, 9) → False) (case3 : Pick s (5, 6, 10) → False) : False := by
  have cases : Pick s (4, 5, 6) ∨ Pick s (5, 6, 7) ∨ Pick s (5, 6, 9) ∨ Pick s (5, 6, 10) ∨ False := choices h [(4, 5, 6), (5, 6, 7), (5, 6, 9), (5, 6, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_5_7 {t} {s : State 9 t} (h : Need s (5, 7))
    (case0 : Pick s (5, 7, 9) → False) (case1 : Pick s (5, 7, 10) → False) : False := by
  have cases : Pick s (5, 7, 9) ∨ Pick s (5, 7, 10) ∨ False := choices h [(5, 7, 9), (5, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_5_9 {t} {s : State 9 t} (h : Need s (5, 9))
    (case0 : Pick s (3, 5, 9) → False) (case1 : Pick s (4, 5, 9) → False) (case2 : Pick s (5, 9, 7) → False) (case3 : Pick s (5, 9, 10) → False) : False := by
  have cases : Pick s (3, 5, 9) ∨ Pick s (4, 5, 9) ∨ Pick s (5, 9, 7) ∨ Pick s (5, 9, 10) ∨ False := choices h [(3, 5, 9), (4, 5, 9), (5, 9, 7), (5, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_5_10 {t} {s : State 9 t} (h : Need s (5, 10))
    (case0 : Pick s (3, 5, 10) → False) (case1 : Pick s (4, 5, 10) → False) (case2 : Pick s (5, 10, 7) → False) (case3 : Pick s (5, 10, 9) → False) : False := by
  have cases : Pick s (3, 5, 10) ∨ Pick s (4, 5, 10) ∨ Pick s (5, 10, 7) ∨ Pick s (5, 10, 9) ∨ False := choices h [(3, 5, 10), (4, 5, 10), (5, 10, 7), (5, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_6_4 {t} {s : State 9 t} (h : Need s (6, 4))
    (case0 : Pick s (4, 5, 6) → False) (case1 : Pick s (4, 9, 6) → False) (case2 : Pick s (4, 10, 6) → False) : False := by
  have cases : Pick s (4, 5, 6) ∨ Pick s (4, 9, 6) ∨ Pick s (4, 10, 6) ∨ False := choices h [(4, 5, 6), (4, 9, 6), (4, 10, 6)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_6_7 {t} {s : State 9 t} (h : Need s (6, 7))
    (case0 : Pick s (5, 6, 7) → False) (case1 : Pick s (6, 7, 8) → False) (case2 : Pick s (6, 7, 9) → False) (case3 : Pick s (6, 7, 10) → False) : False := by
  have cases : Pick s (5, 6, 7) ∨ Pick s (6, 7, 8) ∨ Pick s (6, 7, 9) ∨ Pick s (6, 7, 10) ∨ False := choices h [(5, 6, 7), (6, 7, 8), (6, 7, 9), (6, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_6_8 {t} {s : State 9 t} (h : Need s (6, 8))
    (case0 : Pick s (6, 8, 9) → False) (case1 : Pick s (6, 8, 10) → False) : False := by
  have cases : Pick s (6, 8, 9) ∨ Pick s (6, 8, 10) ∨ False := choices h [(6, 8, 9), (6, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_6_9 {t} {s : State 9 t} (h : Need s (6, 9))
    (case0 : Pick s (4, 6, 9) → False) (case1 : Pick s (5, 6, 9) → False) (case2 : Pick s (6, 9, 8) → False) (case3 : Pick s (6, 9, 10) → False) : False := by
  have cases : Pick s (4, 6, 9) ∨ Pick s (5, 6, 9) ∨ Pick s (6, 9, 8) ∨ Pick s (6, 9, 10) ∨ False := choices h [(4, 6, 9), (5, 6, 9), (6, 9, 8), (6, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_6_10 {t} {s : State 9 t} (h : Need s (6, 10))
    (case0 : Pick s (4, 6, 10) → False) (case1 : Pick s (5, 6, 10) → False) (case2 : Pick s (6, 10, 8) → False) (case3 : Pick s (6, 10, 9) → False) : False := by
  have cases : Pick s (4, 6, 10) ∨ Pick s (5, 6, 10) ∨ Pick s (6, 10, 8) ∨ Pick s (6, 10, 9) ∨ False := choices h [(4, 6, 10), (5, 6, 10), (6, 10, 8), (6, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_7_0 {t} {s : State 9 t} (h : Need s (7, 0))
    (case0 : Pick s (0, 9, 7) → False) (case1 : Pick s (0, 10, 7) → False) : False := by
  have cases : Pick s (0, 9, 7) ∨ Pick s (0, 10, 7) ∨ False := choices h [(0, 9, 7), (0, 10, 7)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_7_5 {t} {s : State 9 t} (h : Need s (7, 5))
    (case0 : Pick s (5, 6, 7) → False) (case1 : Pick s (5, 9, 7) → False) (case2 : Pick s (5, 10, 7) → False) : False := by
  have cases : Pick s (5, 6, 7) ∨ Pick s (5, 9, 7) ∨ Pick s (5, 10, 7) ∨ False := choices h [(5, 6, 7), (5, 9, 7), (5, 10, 7)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_7_8 {t} {s : State 9 t} (h : Need s (7, 8))
    (case0 : Pick s (0, 7, 8) → False) (case1 : Pick s (6, 7, 8) → False) (case2 : Pick s (7, 8, 9) → False) (case3 : Pick s (7, 8, 10) → False) : False := by
  have cases : Pick s (0, 7, 8) ∨ Pick s (6, 7, 8) ∨ Pick s (7, 8, 9) ∨ Pick s (7, 8, 10) ∨ False := choices h [(0, 7, 8), (6, 7, 8), (7, 8, 9), (7, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_7_9 {t} {s : State 9 t} (h : Need s (7, 9))
    (case0 : Pick s (0, 7, 9) → False) (case1 : Pick s (5, 7, 9) → False) (case2 : Pick s (6, 7, 9) → False) (case3 : Pick s (7, 9, 10) → False) : False := by
  have cases : Pick s (0, 7, 9) ∨ Pick s (5, 7, 9) ∨ Pick s (6, 7, 9) ∨ Pick s (7, 9, 10) ∨ False := choices h [(0, 7, 9), (5, 7, 9), (6, 7, 9), (7, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_7_10 {t} {s : State 9 t} (h : Need s (7, 10))
    (case0 : Pick s (0, 7, 10) → False) (case1 : Pick s (5, 7, 10) → False) (case2 : Pick s (6, 7, 10) → False) (case3 : Pick s (7, 10, 9) → False) : False := by
  have cases : Pick s (0, 7, 10) ∨ Pick s (5, 7, 10) ∨ Pick s (6, 7, 10) ∨ Pick s (7, 10, 9) ∨ False := choices h [(0, 7, 10), (5, 7, 10), (6, 7, 10), (7, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_8_0 {t} {s : State 9 t} (h : Need s (8, 0))
    (case0 : Pick s (0, 1, 8) → False) (case1 : Pick s (0, 7, 8) → False) (case2 : Pick s (0, 9, 8) → False) (case3 : Pick s (0, 10, 8) → False) : False := by
  have cases : Pick s (0, 1, 8) ∨ Pick s (0, 7, 8) ∨ Pick s (0, 9, 8) ∨ Pick s (0, 10, 8) ∨ False := choices h [(0, 1, 8), (0, 7, 8), (0, 9, 8), (0, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_8_1 {t} {s : State 9 t} (h : Need s (8, 1))
    (case0 : Pick s (1, 9, 8) → False) (case1 : Pick s (1, 10, 8) → False) : False := by
  have cases : Pick s (1, 9, 8) ∨ Pick s (1, 10, 8) ∨ False := choices h [(1, 9, 8), (1, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick9_8_6 {t} {s : State 9 t} (h : Need s (8, 6))
    (case0 : Pick s (6, 7, 8) → False) (case1 : Pick s (6, 9, 8) → False) (case2 : Pick s (6, 10, 8) → False) : False := by
  have cases : Pick s (6, 7, 8) ∨ Pick s (6, 9, 8) ∨ Pick s (6, 10, 8) ∨ False := choices h [(6, 7, 8), (6, 9, 8), (6, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick9_8_9 {t} {s : State 9 t} (h : Need s (8, 9))
    (case0 : Pick s (1, 8, 9) → False) (case1 : Pick s (6, 8, 9) → False) (case2 : Pick s (7, 8, 9) → False) (case3 : Pick s (8, 9, 10) → False) : False := by
  have cases : Pick s (1, 8, 9) ∨ Pick s (6, 8, 9) ∨ Pick s (7, 8, 9) ∨ Pick s (8, 9, 10) ∨ False := choices h [(1, 8, 9), (6, 8, 9), (7, 8, 9), (8, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_8_10 {t} {s : State 9 t} (h : Need s (8, 10))
    (case0 : Pick s (1, 8, 10) → False) (case1 : Pick s (6, 8, 10) → False) (case2 : Pick s (7, 8, 10) → False) (case3 : Pick s (8, 10, 9) → False) : False := by
  have cases : Pick s (1, 8, 10) ∨ Pick s (6, 8, 10) ∨ Pick s (7, 8, 10) ∨ Pick s (8, 10, 9) ∨ False := choices h [(1, 8, 10), (6, 8, 10), (7, 8, 10), (8, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_0 {t} {s : State 9 t} (h : Need s (9, 0))
    (case0 : Pick s (0, 1, 9) → False) (case1 : Pick s (0, 2, 9) → False) (case2 : Pick s (0, 7, 9) → False) (case3 : Pick s (0, 10, 9) → False) : False := by
  have cases : Pick s (0, 1, 9) ∨ Pick s (0, 2, 9) ∨ Pick s (0, 7, 9) ∨ Pick s (0, 10, 9) ∨ False := choices h [(0, 1, 9), (0, 2, 9), (0, 7, 9), (0, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_1 {t} {s : State 9 t} (h : Need s (9, 1))
    (case0 : Pick s (1, 2, 9) → False) (case1 : Pick s (1, 3, 9) → False) (case2 : Pick s (1, 8, 9) → False) (case3 : Pick s (1, 10, 9) → False) : False := by
  have cases : Pick s (1, 2, 9) ∨ Pick s (1, 3, 9) ∨ Pick s (1, 8, 9) ∨ Pick s (1, 10, 9) ∨ False := choices h [(1, 2, 9), (1, 3, 9), (1, 8, 9), (1, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_2 {t} {s : State 9 t} (h : Need s (9, 2))
    (case0 : Pick s (0, 9, 2) → False) (case1 : Pick s (2, 3, 9) → False) (case2 : Pick s (2, 4, 9) → False) (case3 : Pick s (2, 10, 9) → False) : False := by
  have cases : Pick s (0, 9, 2) ∨ Pick s (2, 3, 9) ∨ Pick s (2, 4, 9) ∨ Pick s (2, 10, 9) ∨ False := choices h [(0, 9, 2), (2, 3, 9), (2, 4, 9), (2, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_3 {t} {s : State 9 t} (h : Need s (9, 3))
    (case0 : Pick s (1, 9, 3) → False) (case1 : Pick s (3, 4, 9) → False) (case2 : Pick s (3, 5, 9) → False) (case3 : Pick s (3, 10, 9) → False) : False := by
  have cases : Pick s (1, 9, 3) ∨ Pick s (3, 4, 9) ∨ Pick s (3, 5, 9) ∨ Pick s (3, 10, 9) ∨ False := choices h [(1, 9, 3), (3, 4, 9), (3, 5, 9), (3, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_4 {t} {s : State 9 t} (h : Need s (9, 4))
    (case0 : Pick s (2, 9, 4) → False) (case1 : Pick s (4, 5, 9) → False) (case2 : Pick s (4, 6, 9) → False) (case3 : Pick s (4, 10, 9) → False) : False := by
  have cases : Pick s (2, 9, 4) ∨ Pick s (4, 5, 9) ∨ Pick s (4, 6, 9) ∨ Pick s (4, 10, 9) ∨ False := choices h [(2, 9, 4), (4, 5, 9), (4, 6, 9), (4, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_5 {t} {s : State 9 t} (h : Need s (9, 5))
    (case0 : Pick s (3, 9, 5) → False) (case1 : Pick s (5, 6, 9) → False) (case2 : Pick s (5, 7, 9) → False) (case3 : Pick s (5, 10, 9) → False) : False := by
  have cases : Pick s (3, 9, 5) ∨ Pick s (5, 6, 9) ∨ Pick s (5, 7, 9) ∨ Pick s (5, 10, 9) ∨ False := choices h [(3, 9, 5), (5, 6, 9), (5, 7, 9), (5, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_6 {t} {s : State 9 t} (h : Need s (9, 6))
    (case0 : Pick s (4, 9, 6) → False) (case1 : Pick s (6, 7, 9) → False) (case2 : Pick s (6, 8, 9) → False) (case3 : Pick s (6, 10, 9) → False) : False := by
  have cases : Pick s (4, 9, 6) ∨ Pick s (6, 7, 9) ∨ Pick s (6, 8, 9) ∨ Pick s (6, 10, 9) ∨ False := choices h [(4, 9, 6), (6, 7, 9), (6, 8, 9), (6, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_7 {t} {s : State 9 t} (h : Need s (9, 7))
    (case0 : Pick s (0, 9, 7) → False) (case1 : Pick s (5, 9, 7) → False) (case2 : Pick s (7, 8, 9) → False) (case3 : Pick s (7, 10, 9) → False) : False := by
  have cases : Pick s (0, 9, 7) ∨ Pick s (5, 9, 7) ∨ Pick s (7, 8, 9) ∨ Pick s (7, 10, 9) ∨ False := choices h [(0, 9, 7), (5, 9, 7), (7, 8, 9), (7, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_8 {t} {s : State 9 t} (h : Need s (9, 8))
    (case0 : Pick s (0, 9, 8) → False) (case1 : Pick s (1, 9, 8) → False) (case2 : Pick s (6, 9, 8) → False) (case3 : Pick s (8, 10, 9) → False) : False := by
  have cases : Pick s (0, 9, 8) ∨ Pick s (1, 9, 8) ∨ Pick s (6, 9, 8) ∨ Pick s (8, 10, 9) ∨ False := choices h [(0, 9, 8), (1, 9, 8), (6, 9, 8), (8, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_9_10 {t} {s : State 9 t} (h : Need s (9, 10))
    (case0 : Pick s (0, 9, 10) → False) (case1 : Pick s (1, 9, 10) → False) (case2 : Pick s (2, 9, 10) → False) (case3 : Pick s (3, 9, 10) → False) (case4 : Pick s (4, 9, 10) → False) (case5 : Pick s (5, 9, 10) → False) (case6 : Pick s (6, 9, 10) → False) (case7 : Pick s (7, 9, 10) → False) (case8 : Pick s (8, 9, 10) → False) : False := by
  have cases : Pick s (0, 9, 10) ∨ Pick s (1, 9, 10) ∨ Pick s (2, 9, 10) ∨ Pick s (3, 9, 10) ∨ Pick s (4, 9, 10) ∨ Pick s (5, 9, 10) ∨ Pick s (6, 9, 10) ∨ Pick s (7, 9, 10) ∨ Pick s (8, 9, 10) ∨ False := choices h [(0, 9, 10), (1, 9, 10), (2, 9, 10), (3, 9, 10), (4, 9, 10), (5, 9, 10), (6, 9, 10), (7, 9, 10), (8, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 (fun rest => Or.elim rest case5 (fun rest => Or.elim rest case6 (fun rest => Or.elim rest case7 (fun rest => Or.elim rest case8 id))))))))) cases
theorem pick9_10_0 {t} {s : State 9 t} (h : Need s (10, 0))
    (case0 : Pick s (0, 1, 10) → False) (case1 : Pick s (0, 2, 10) → False) (case2 : Pick s (0, 7, 10) → False) (case3 : Pick s (0, 9, 10) → False) : False := by
  have cases : Pick s (0, 1, 10) ∨ Pick s (0, 2, 10) ∨ Pick s (0, 7, 10) ∨ Pick s (0, 9, 10) ∨ False := choices h [(0, 1, 10), (0, 2, 10), (0, 7, 10), (0, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_1 {t} {s : State 9 t} (h : Need s (10, 1))
    (case0 : Pick s (1, 2, 10) → False) (case1 : Pick s (1, 3, 10) → False) (case2 : Pick s (1, 8, 10) → False) (case3 : Pick s (1, 9, 10) → False) : False := by
  have cases : Pick s (1, 2, 10) ∨ Pick s (1, 3, 10) ∨ Pick s (1, 8, 10) ∨ Pick s (1, 9, 10) ∨ False := choices h [(1, 2, 10), (1, 3, 10), (1, 8, 10), (1, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_2 {t} {s : State 9 t} (h : Need s (10, 2))
    (case0 : Pick s (0, 10, 2) → False) (case1 : Pick s (2, 3, 10) → False) (case2 : Pick s (2, 4, 10) → False) (case3 : Pick s (2, 9, 10) → False) : False := by
  have cases : Pick s (0, 10, 2) ∨ Pick s (2, 3, 10) ∨ Pick s (2, 4, 10) ∨ Pick s (2, 9, 10) ∨ False := choices h [(0, 10, 2), (2, 3, 10), (2, 4, 10), (2, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_3 {t} {s : State 9 t} (h : Need s (10, 3))
    (case0 : Pick s (1, 10, 3) → False) (case1 : Pick s (3, 4, 10) → False) (case2 : Pick s (3, 5, 10) → False) (case3 : Pick s (3, 9, 10) → False) : False := by
  have cases : Pick s (1, 10, 3) ∨ Pick s (3, 4, 10) ∨ Pick s (3, 5, 10) ∨ Pick s (3, 9, 10) ∨ False := choices h [(1, 10, 3), (3, 4, 10), (3, 5, 10), (3, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_4 {t} {s : State 9 t} (h : Need s (10, 4))
    (case0 : Pick s (2, 10, 4) → False) (case1 : Pick s (4, 5, 10) → False) (case2 : Pick s (4, 6, 10) → False) (case3 : Pick s (4, 9, 10) → False) : False := by
  have cases : Pick s (2, 10, 4) ∨ Pick s (4, 5, 10) ∨ Pick s (4, 6, 10) ∨ Pick s (4, 9, 10) ∨ False := choices h [(2, 10, 4), (4, 5, 10), (4, 6, 10), (4, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_5 {t} {s : State 9 t} (h : Need s (10, 5))
    (case0 : Pick s (3, 10, 5) → False) (case1 : Pick s (5, 6, 10) → False) (case2 : Pick s (5, 7, 10) → False) (case3 : Pick s (5, 9, 10) → False) : False := by
  have cases : Pick s (3, 10, 5) ∨ Pick s (5, 6, 10) ∨ Pick s (5, 7, 10) ∨ Pick s (5, 9, 10) ∨ False := choices h [(3, 10, 5), (5, 6, 10), (5, 7, 10), (5, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_6 {t} {s : State 9 t} (h : Need s (10, 6))
    (case0 : Pick s (4, 10, 6) → False) (case1 : Pick s (6, 7, 10) → False) (case2 : Pick s (6, 8, 10) → False) (case3 : Pick s (6, 9, 10) → False) : False := by
  have cases : Pick s (4, 10, 6) ∨ Pick s (6, 7, 10) ∨ Pick s (6, 8, 10) ∨ Pick s (6, 9, 10) ∨ False := choices h [(4, 10, 6), (6, 7, 10), (6, 8, 10), (6, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_7 {t} {s : State 9 t} (h : Need s (10, 7))
    (case0 : Pick s (0, 10, 7) → False) (case1 : Pick s (5, 10, 7) → False) (case2 : Pick s (7, 8, 10) → False) (case3 : Pick s (7, 9, 10) → False) : False := by
  have cases : Pick s (0, 10, 7) ∨ Pick s (5, 10, 7) ∨ Pick s (7, 8, 10) ∨ Pick s (7, 9, 10) ∨ False := choices h [(0, 10, 7), (5, 10, 7), (7, 8, 10), (7, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_8 {t} {s : State 9 t} (h : Need s (10, 8))
    (case0 : Pick s (0, 10, 8) → False) (case1 : Pick s (1, 10, 8) → False) (case2 : Pick s (6, 10, 8) → False) (case3 : Pick s (8, 9, 10) → False) : False := by
  have cases : Pick s (0, 10, 8) ∨ Pick s (1, 10, 8) ∨ Pick s (6, 10, 8) ∨ Pick s (8, 9, 10) ∨ False := choices h [(0, 10, 8), (1, 10, 8), (6, 10, 8), (8, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 id)))) cases
theorem pick9_10_9 {t} {s : State 9 t} (h : Need s (10, 9))
    (case0 : Pick s (0, 10, 9) → False) (case1 : Pick s (1, 10, 9) → False) (case2 : Pick s (2, 10, 9) → False) (case3 : Pick s (3, 10, 9) → False) (case4 : Pick s (4, 10, 9) → False) (case5 : Pick s (5, 10, 9) → False) (case6 : Pick s (6, 10, 9) → False) (case7 : Pick s (7, 10, 9) → False) (case8 : Pick s (8, 10, 9) → False) : False := by
  have cases : Pick s (0, 10, 9) ∨ Pick s (1, 10, 9) ∨ Pick s (2, 10, 9) ∨ Pick s (3, 10, 9) ∨ Pick s (4, 10, 9) ∨ Pick s (5, 10, 9) ∨ Pick s (6, 10, 9) ∨ Pick s (7, 10, 9) ∨ Pick s (8, 10, 9) ∨ False := choices h [(0, 10, 9), (1, 10, 9), (2, 10, 9), (3, 10, 9), (4, 10, 9), (5, 10, 9), (6, 10, 9), (7, 10, 9), (8, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 (fun rest => Or.elim rest case5 (fun rest => Or.elim rest case6 (fun rest => Or.elim rest case7 (fun rest => Or.elim rest case8 id))))))))) cases
theorem overBudget9 {t} {s : State 9 t} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : F}
    (h0 : Pick s x0) (h1 : Pick s x1) (h2 : Pick s x2) (h3 : Pick s x3) (h4 : Pick s x4) (h5 : Pick s x5) (h6 : Pick s x6) (h7 : Pick s x7) (h8 : Pick s x8) (h9 : Pick s x9) (h10 : Pick s x10) (h11 : Pick s x11)
    (big : 11 < [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11].toFinset.card := by decide +kernel) : False :=
  over s [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] big ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,True.intro⟩
end DiskCover.Plantri.FixedRim.Eleven
