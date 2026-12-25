import DiskCovering.N11.Classification.State
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem pick10_0_1 {t} {s : State 10 t} (h : Need s (0, 1))
    (case0 : Pick s (0, 1, 2) → False) (case1 : Pick s (0, 1, 3) → False) (case2 : Pick s (0, 1, 8) → False) (case3 : Pick s (0, 1, 9) → False) (case4 : Pick s (0, 1, 10) → False) : False := by
  have cases : Pick s (0, 1, 2) ∨ Pick s (0, 1, 3) ∨ Pick s (0, 1, 8) ∨ Pick s (0, 1, 9) ∨ Pick s (0, 1, 10) ∨ False := choices h [(0, 1, 2), (0, 1, 3), (0, 1, 8), (0, 1, 9), (0, 1, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_0_2 {t} {s : State 10 t} (h : Need s (0, 2))
    (case0 : Pick s (0, 2, 3) → False) (case1 : Pick s (0, 2, 9) → False) (case2 : Pick s (0, 2, 10) → False) : False := by
  have cases : Pick s (0, 2, 3) ∨ Pick s (0, 2, 9) ∨ Pick s (0, 2, 10) ∨ False := choices h [(0, 2, 3), (0, 2, 9), (0, 2, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_0_3 {t} {s : State 10 t} (h : Need s (0, 3))
    (case0 : Pick s (0, 3, 10) → False) : False := by
  have cases : Pick s (0, 3, 10) ∨ False := choices h [(0, 3, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_0_7 {t} {s : State 10 t} (h : Need s (0, 7))
    (case0 : Pick s (0, 7, 8) → False) (case1 : Pick s (0, 7, 9) → False) (case2 : Pick s (0, 7, 10) → False) : False := by
  have cases : Pick s (0, 7, 8) ∨ Pick s (0, 7, 9) ∨ Pick s (0, 7, 10) ∨ False := choices h [(0, 7, 8), (0, 7, 9), (0, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_0_8 {t} {s : State 10 t} (h : Need s (0, 8))
    (case0 : Pick s (0, 8, 9) → False) (case1 : Pick s (0, 8, 10) → False) : False := by
  have cases : Pick s (0, 8, 9) ∨ Pick s (0, 8, 10) ∨ False := choices h [(0, 8, 9), (0, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_0_10 {t} {s : State 10 t} (h : Need s (0, 10))
    (case0 : Pick s (0, 10, 2) → False) (case1 : Pick s (0, 10, 3) → False) (case2 : Pick s (0, 10, 7) → False) (case3 : Pick s (0, 10, 8) → False) (case4 : Pick s (0, 10, 9) → False) : False := by
  have cases : Pick s (0, 10, 2) ∨ Pick s (0, 10, 3) ∨ Pick s (0, 10, 7) ∨ Pick s (0, 10, 8) ∨ Pick s (0, 10, 9) ∨ False := choices h [(0, 10, 2), (0, 10, 3), (0, 10, 7), (0, 10, 8), (0, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_1_2 {t} {s : State 10 t} (h : Need s (1, 2))
    (case0 : Pick s (0, 1, 2) → False) (case1 : Pick s (1, 2, 3) → False) (case2 : Pick s (1, 2, 4) → False) (case3 : Pick s (1, 2, 9) → False) (case4 : Pick s (1, 2, 10) → False) : False := by
  have cases : Pick s (0, 1, 2) ∨ Pick s (1, 2, 3) ∨ Pick s (1, 2, 4) ∨ Pick s (1, 2, 9) ∨ Pick s (1, 2, 10) ∨ False := choices h [(0, 1, 2), (1, 2, 3), (1, 2, 4), (1, 2, 9), (1, 2, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_1_3 {t} {s : State 10 t} (h : Need s (1, 3))
    (case0 : Pick s (0, 1, 3) → False) (case1 : Pick s (1, 3, 4) → False) (case2 : Pick s (1, 3, 10) → False) : False := by
  have cases : Pick s (0, 1, 3) ∨ Pick s (1, 3, 4) ∨ Pick s (1, 3, 10) ∨ False := choices h [(0, 1, 3), (1, 3, 4), (1, 3, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_1_4 {t} {s : State 10 t} (h : Need s (1, 4))
    (case0 : Pick s (1, 4, 10) → False) : False := by
  have cases : Pick s (1, 4, 10) ∨ False := choices h [(1, 4, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_1_8 {t} {s : State 10 t} (h : Need s (1, 8))
    (case0 : Pick s (0, 1, 8) → False) (case1 : Pick s (1, 8, 9) → False) (case2 : Pick s (1, 8, 10) → False) : False := by
  have cases : Pick s (0, 1, 8) ∨ Pick s (1, 8, 9) ∨ Pick s (1, 8, 10) ∨ False := choices h [(0, 1, 8), (1, 8, 9), (1, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_1_9 {t} {s : State 10 t} (h : Need s (1, 9))
    (case0 : Pick s (0, 1, 9) → False) (case1 : Pick s (1, 9, 10) → False) : False := by
  have cases : Pick s (0, 1, 9) ∨ Pick s (1, 9, 10) ∨ False := choices h [(0, 1, 9), (1, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_1_10 {t} {s : State 10 t} (h : Need s (1, 10))
    (case0 : Pick s (0, 1, 10) → False) (case1 : Pick s (1, 10, 3) → False) (case2 : Pick s (1, 10, 4) → False) (case3 : Pick s (1, 10, 8) → False) (case4 : Pick s (1, 10, 9) → False) : False := by
  have cases : Pick s (0, 1, 10) ∨ Pick s (1, 10, 3) ∨ Pick s (1, 10, 4) ∨ Pick s (1, 10, 8) ∨ Pick s (1, 10, 9) ∨ False := choices h [(0, 1, 10), (1, 10, 3), (1, 10, 4), (1, 10, 8), (1, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_2_0 {t} {s : State 10 t} (h : Need s (2, 0))
    (case0 : Pick s (0, 1, 2) → False) (case1 : Pick s (0, 10, 2) → False) : False := by
  have cases : Pick s (0, 1, 2) ∨ Pick s (0, 10, 2) ∨ False := choices h [(0, 1, 2), (0, 10, 2)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_2_3 {t} {s : State 10 t} (h : Need s (2, 3))
    (case0 : Pick s (0, 2, 3) → False) (case1 : Pick s (1, 2, 3) → False) (case2 : Pick s (2, 3, 4) → False) (case3 : Pick s (2, 3, 5) → False) (case4 : Pick s (2, 3, 10) → False) : False := by
  have cases : Pick s (0, 2, 3) ∨ Pick s (1, 2, 3) ∨ Pick s (2, 3, 4) ∨ Pick s (2, 3, 5) ∨ Pick s (2, 3, 10) ∨ False := choices h [(0, 2, 3), (1, 2, 3), (2, 3, 4), (2, 3, 5), (2, 3, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_2_4 {t} {s : State 10 t} (h : Need s (2, 4))
    (case0 : Pick s (1, 2, 4) → False) (case1 : Pick s (2, 4, 5) → False) (case2 : Pick s (2, 4, 10) → False) : False := by
  have cases : Pick s (1, 2, 4) ∨ Pick s (2, 4, 5) ∨ Pick s (2, 4, 10) ∨ False := choices h [(1, 2, 4), (2, 4, 5), (2, 4, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_2_5 {t} {s : State 10 t} (h : Need s (2, 5))
    (case0 : Pick s (2, 5, 10) → False) : False := by
  have cases : Pick s (2, 5, 10) ∨ False := choices h [(2, 5, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_2_9 {t} {s : State 10 t} (h : Need s (2, 9))
    (case0 : Pick s (0, 2, 9) → False) (case1 : Pick s (1, 2, 9) → False) (case2 : Pick s (2, 9, 10) → False) : False := by
  have cases : Pick s (0, 2, 9) ∨ Pick s (1, 2, 9) ∨ Pick s (2, 9, 10) ∨ False := choices h [(0, 2, 9), (1, 2, 9), (2, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_2_10 {t} {s : State 10 t} (h : Need s (2, 10))
    (case0 : Pick s (0, 2, 10) → False) (case1 : Pick s (1, 2, 10) → False) (case2 : Pick s (2, 10, 4) → False) (case3 : Pick s (2, 10, 5) → False) (case4 : Pick s (2, 10, 9) → False) : False := by
  have cases : Pick s (0, 2, 10) ∨ Pick s (1, 2, 10) ∨ Pick s (2, 10, 4) ∨ Pick s (2, 10, 5) ∨ Pick s (2, 10, 9) ∨ False := choices h [(0, 2, 10), (1, 2, 10), (2, 10, 4), (2, 10, 5), (2, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_3_0 {t} {s : State 10 t} (h : Need s (3, 0))
    (case0 : Pick s (0, 1, 3) → False) (case1 : Pick s (0, 2, 3) → False) (case2 : Pick s (0, 10, 3) → False) : False := by
  have cases : Pick s (0, 1, 3) ∨ Pick s (0, 2, 3) ∨ Pick s (0, 10, 3) ∨ False := choices h [(0, 1, 3), (0, 2, 3), (0, 10, 3)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_3_1 {t} {s : State 10 t} (h : Need s (3, 1))
    (case0 : Pick s (1, 2, 3) → False) (case1 : Pick s (1, 10, 3) → False) : False := by
  have cases : Pick s (1, 2, 3) ∨ Pick s (1, 10, 3) ∨ False := choices h [(1, 2, 3), (1, 10, 3)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_3_4 {t} {s : State 10 t} (h : Need s (3, 4))
    (case0 : Pick s (1, 3, 4) → False) (case1 : Pick s (2, 3, 4) → False) (case2 : Pick s (3, 4, 5) → False) (case3 : Pick s (3, 4, 6) → False) (case4 : Pick s (3, 4, 10) → False) : False := by
  have cases : Pick s (1, 3, 4) ∨ Pick s (2, 3, 4) ∨ Pick s (3, 4, 5) ∨ Pick s (3, 4, 6) ∨ Pick s (3, 4, 10) ∨ False := choices h [(1, 3, 4), (2, 3, 4), (3, 4, 5), (3, 4, 6), (3, 4, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_3_5 {t} {s : State 10 t} (h : Need s (3, 5))
    (case0 : Pick s (2, 3, 5) → False) (case1 : Pick s (3, 5, 6) → False) (case2 : Pick s (3, 5, 10) → False) : False := by
  have cases : Pick s (2, 3, 5) ∨ Pick s (3, 5, 6) ∨ Pick s (3, 5, 10) ∨ False := choices h [(2, 3, 5), (3, 5, 6), (3, 5, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_3_6 {t} {s : State 10 t} (h : Need s (3, 6))
    (case0 : Pick s (3, 6, 10) → False) : False := by
  have cases : Pick s (3, 6, 10) ∨ False := choices h [(3, 6, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_3_10 {t} {s : State 10 t} (h : Need s (3, 10))
    (case0 : Pick s (0, 3, 10) → False) (case1 : Pick s (1, 3, 10) → False) (case2 : Pick s (2, 3, 10) → False) (case3 : Pick s (3, 10, 5) → False) (case4 : Pick s (3, 10, 6) → False) : False := by
  have cases : Pick s (0, 3, 10) ∨ Pick s (1, 3, 10) ∨ Pick s (2, 3, 10) ∨ Pick s (3, 10, 5) ∨ Pick s (3, 10, 6) ∨ False := choices h [(0, 3, 10), (1, 3, 10), (2, 3, 10), (3, 10, 5), (3, 10, 6)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_4_1 {t} {s : State 10 t} (h : Need s (4, 1))
    (case0 : Pick s (1, 2, 4) → False) (case1 : Pick s (1, 3, 4) → False) (case2 : Pick s (1, 10, 4) → False) : False := by
  have cases : Pick s (1, 2, 4) ∨ Pick s (1, 3, 4) ∨ Pick s (1, 10, 4) ∨ False := choices h [(1, 2, 4), (1, 3, 4), (1, 10, 4)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_4_2 {t} {s : State 10 t} (h : Need s (4, 2))
    (case0 : Pick s (2, 3, 4) → False) (case1 : Pick s (2, 10, 4) → False) : False := by
  have cases : Pick s (2, 3, 4) ∨ Pick s (2, 10, 4) ∨ False := choices h [(2, 3, 4), (2, 10, 4)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_4_5 {t} {s : State 10 t} (h : Need s (4, 5))
    (case0 : Pick s (2, 4, 5) → False) (case1 : Pick s (3, 4, 5) → False) (case2 : Pick s (4, 5, 6) → False) (case3 : Pick s (4, 5, 7) → False) (case4 : Pick s (4, 5, 10) → False) : False := by
  have cases : Pick s (2, 4, 5) ∨ Pick s (3, 4, 5) ∨ Pick s (4, 5, 6) ∨ Pick s (4, 5, 7) ∨ Pick s (4, 5, 10) ∨ False := choices h [(2, 4, 5), (3, 4, 5), (4, 5, 6), (4, 5, 7), (4, 5, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_4_6 {t} {s : State 10 t} (h : Need s (4, 6))
    (case0 : Pick s (3, 4, 6) → False) (case1 : Pick s (4, 6, 7) → False) (case2 : Pick s (4, 6, 10) → False) : False := by
  have cases : Pick s (3, 4, 6) ∨ Pick s (4, 6, 7) ∨ Pick s (4, 6, 10) ∨ False := choices h [(3, 4, 6), (4, 6, 7), (4, 6, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_4_7 {t} {s : State 10 t} (h : Need s (4, 7))
    (case0 : Pick s (4, 7, 10) → False) : False := by
  have cases : Pick s (4, 7, 10) ∨ False := choices h [(4, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_4_10 {t} {s : State 10 t} (h : Need s (4, 10))
    (case0 : Pick s (1, 4, 10) → False) (case1 : Pick s (2, 4, 10) → False) (case2 : Pick s (3, 4, 10) → False) (case3 : Pick s (4, 10, 6) → False) (case4 : Pick s (4, 10, 7) → False) : False := by
  have cases : Pick s (1, 4, 10) ∨ Pick s (2, 4, 10) ∨ Pick s (3, 4, 10) ∨ Pick s (4, 10, 6) ∨ Pick s (4, 10, 7) ∨ False := choices h [(1, 4, 10), (2, 4, 10), (3, 4, 10), (4, 10, 6), (4, 10, 7)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_5_2 {t} {s : State 10 t} (h : Need s (5, 2))
    (case0 : Pick s (2, 3, 5) → False) (case1 : Pick s (2, 4, 5) → False) (case2 : Pick s (2, 10, 5) → False) : False := by
  have cases : Pick s (2, 3, 5) ∨ Pick s (2, 4, 5) ∨ Pick s (2, 10, 5) ∨ False := choices h [(2, 3, 5), (2, 4, 5), (2, 10, 5)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_5_3 {t} {s : State 10 t} (h : Need s (5, 3))
    (case0 : Pick s (3, 4, 5) → False) (case1 : Pick s (3, 10, 5) → False) : False := by
  have cases : Pick s (3, 4, 5) ∨ Pick s (3, 10, 5) ∨ False := choices h [(3, 4, 5), (3, 10, 5)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_5_6 {t} {s : State 10 t} (h : Need s (5, 6))
    (case0 : Pick s (3, 5, 6) → False) (case1 : Pick s (4, 5, 6) → False) (case2 : Pick s (5, 6, 7) → False) (case3 : Pick s (5, 6, 8) → False) (case4 : Pick s (5, 6, 10) → False) : False := by
  have cases : Pick s (3, 5, 6) ∨ Pick s (4, 5, 6) ∨ Pick s (5, 6, 7) ∨ Pick s (5, 6, 8) ∨ Pick s (5, 6, 10) ∨ False := choices h [(3, 5, 6), (4, 5, 6), (5, 6, 7), (5, 6, 8), (5, 6, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_5_7 {t} {s : State 10 t} (h : Need s (5, 7))
    (case0 : Pick s (4, 5, 7) → False) (case1 : Pick s (5, 7, 8) → False) (case2 : Pick s (5, 7, 10) → False) : False := by
  have cases : Pick s (4, 5, 7) ∨ Pick s (5, 7, 8) ∨ Pick s (5, 7, 10) ∨ False := choices h [(4, 5, 7), (5, 7, 8), (5, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_5_8 {t} {s : State 10 t} (h : Need s (5, 8))
    (case0 : Pick s (5, 8, 10) → False) : False := by
  have cases : Pick s (5, 8, 10) ∨ False := choices h [(5, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_5_10 {t} {s : State 10 t} (h : Need s (5, 10))
    (case0 : Pick s (2, 5, 10) → False) (case1 : Pick s (3, 5, 10) → False) (case2 : Pick s (4, 5, 10) → False) (case3 : Pick s (5, 10, 7) → False) (case4 : Pick s (5, 10, 8) → False) : False := by
  have cases : Pick s (2, 5, 10) ∨ Pick s (3, 5, 10) ∨ Pick s (4, 5, 10) ∨ Pick s (5, 10, 7) ∨ Pick s (5, 10, 8) ∨ False := choices h [(2, 5, 10), (3, 5, 10), (4, 5, 10), (5, 10, 7), (5, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_6_3 {t} {s : State 10 t} (h : Need s (6, 3))
    (case0 : Pick s (3, 4, 6) → False) (case1 : Pick s (3, 5, 6) → False) (case2 : Pick s (3, 10, 6) → False) : False := by
  have cases : Pick s (3, 4, 6) ∨ Pick s (3, 5, 6) ∨ Pick s (3, 10, 6) ∨ False := choices h [(3, 4, 6), (3, 5, 6), (3, 10, 6)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_6_4 {t} {s : State 10 t} (h : Need s (6, 4))
    (case0 : Pick s (4, 5, 6) → False) (case1 : Pick s (4, 10, 6) → False) : False := by
  have cases : Pick s (4, 5, 6) ∨ Pick s (4, 10, 6) ∨ False := choices h [(4, 5, 6), (4, 10, 6)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_6_7 {t} {s : State 10 t} (h : Need s (6, 7))
    (case0 : Pick s (4, 6, 7) → False) (case1 : Pick s (5, 6, 7) → False) (case2 : Pick s (6, 7, 8) → False) (case3 : Pick s (6, 7, 9) → False) (case4 : Pick s (6, 7, 10) → False) : False := by
  have cases : Pick s (4, 6, 7) ∨ Pick s (5, 6, 7) ∨ Pick s (6, 7, 8) ∨ Pick s (6, 7, 9) ∨ Pick s (6, 7, 10) ∨ False := choices h [(4, 6, 7), (5, 6, 7), (6, 7, 8), (6, 7, 9), (6, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_6_8 {t} {s : State 10 t} (h : Need s (6, 8))
    (case0 : Pick s (5, 6, 8) → False) (case1 : Pick s (6, 8, 9) → False) (case2 : Pick s (6, 8, 10) → False) : False := by
  have cases : Pick s (5, 6, 8) ∨ Pick s (6, 8, 9) ∨ Pick s (6, 8, 10) ∨ False := choices h [(5, 6, 8), (6, 8, 9), (6, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_6_9 {t} {s : State 10 t} (h : Need s (6, 9))
    (case0 : Pick s (6, 9, 10) → False) : False := by
  have cases : Pick s (6, 9, 10) ∨ False := choices h [(6, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_6_10 {t} {s : State 10 t} (h : Need s (6, 10))
    (case0 : Pick s (3, 6, 10) → False) (case1 : Pick s (4, 6, 10) → False) (case2 : Pick s (5, 6, 10) → False) (case3 : Pick s (6, 10, 8) → False) (case4 : Pick s (6, 10, 9) → False) : False := by
  have cases : Pick s (3, 6, 10) ∨ Pick s (4, 6, 10) ∨ Pick s (5, 6, 10) ∨ Pick s (6, 10, 8) ∨ Pick s (6, 10, 9) ∨ False := choices h [(3, 6, 10), (4, 6, 10), (5, 6, 10), (6, 10, 8), (6, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_7_0 {t} {s : State 10 t} (h : Need s (7, 0))
    (case0 : Pick s (0, 10, 7) → False) : False := by
  have cases : Pick s (0, 10, 7) ∨ False := choices h [(0, 10, 7)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_7_4 {t} {s : State 10 t} (h : Need s (7, 4))
    (case0 : Pick s (4, 5, 7) → False) (case1 : Pick s (4, 6, 7) → False) (case2 : Pick s (4, 10, 7) → False) : False := by
  have cases : Pick s (4, 5, 7) ∨ Pick s (4, 6, 7) ∨ Pick s (4, 10, 7) ∨ False := choices h [(4, 5, 7), (4, 6, 7), (4, 10, 7)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_7_5 {t} {s : State 10 t} (h : Need s (7, 5))
    (case0 : Pick s (5, 6, 7) → False) (case1 : Pick s (5, 10, 7) → False) : False := by
  have cases : Pick s (5, 6, 7) ∨ Pick s (5, 10, 7) ∨ False := choices h [(5, 6, 7), (5, 10, 7)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_7_8 {t} {s : State 10 t} (h : Need s (7, 8))
    (case0 : Pick s (0, 7, 8) → False) (case1 : Pick s (5, 7, 8) → False) (case2 : Pick s (6, 7, 8) → False) (case3 : Pick s (7, 8, 9) → False) (case4 : Pick s (7, 8, 10) → False) : False := by
  have cases : Pick s (0, 7, 8) ∨ Pick s (5, 7, 8) ∨ Pick s (6, 7, 8) ∨ Pick s (7, 8, 9) ∨ Pick s (7, 8, 10) ∨ False := choices h [(0, 7, 8), (5, 7, 8), (6, 7, 8), (7, 8, 9), (7, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_7_9 {t} {s : State 10 t} (h : Need s (7, 9))
    (case0 : Pick s (0, 7, 9) → False) (case1 : Pick s (6, 7, 9) → False) (case2 : Pick s (7, 9, 10) → False) : False := by
  have cases : Pick s (0, 7, 9) ∨ Pick s (6, 7, 9) ∨ Pick s (7, 9, 10) ∨ False := choices h [(0, 7, 9), (6, 7, 9), (7, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_7_10 {t} {s : State 10 t} (h : Need s (7, 10))
    (case0 : Pick s (0, 7, 10) → False) (case1 : Pick s (4, 7, 10) → False) (case2 : Pick s (5, 7, 10) → False) (case3 : Pick s (6, 7, 10) → False) (case4 : Pick s (7, 10, 9) → False) : False := by
  have cases : Pick s (0, 7, 10) ∨ Pick s (4, 7, 10) ∨ Pick s (5, 7, 10) ∨ Pick s (6, 7, 10) ∨ Pick s (7, 10, 9) ∨ False := choices h [(0, 7, 10), (4, 7, 10), (5, 7, 10), (6, 7, 10), (7, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_8_0 {t} {s : State 10 t} (h : Need s (8, 0))
    (case0 : Pick s (0, 1, 8) → False) (case1 : Pick s (0, 7, 8) → False) (case2 : Pick s (0, 10, 8) → False) : False := by
  have cases : Pick s (0, 1, 8) ∨ Pick s (0, 7, 8) ∨ Pick s (0, 10, 8) ∨ False := choices h [(0, 1, 8), (0, 7, 8), (0, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_8_1 {t} {s : State 10 t} (h : Need s (8, 1))
    (case0 : Pick s (1, 10, 8) → False) : False := by
  have cases : Pick s (1, 10, 8) ∨ False := choices h [(1, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_8_5 {t} {s : State 10 t} (h : Need s (8, 5))
    (case0 : Pick s (5, 6, 8) → False) (case1 : Pick s (5, 7, 8) → False) (case2 : Pick s (5, 10, 8) → False) : False := by
  have cases : Pick s (5, 6, 8) ∨ Pick s (5, 7, 8) ∨ Pick s (5, 10, 8) ∨ False := choices h [(5, 6, 8), (5, 7, 8), (5, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_8_6 {t} {s : State 10 t} (h : Need s (8, 6))
    (case0 : Pick s (6, 7, 8) → False) (case1 : Pick s (6, 10, 8) → False) : False := by
  have cases : Pick s (6, 7, 8) ∨ Pick s (6, 10, 8) ∨ False := choices h [(6, 7, 8), (6, 10, 8)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_8_9 {t} {s : State 10 t} (h : Need s (8, 9))
    (case0 : Pick s (0, 8, 9) → False) (case1 : Pick s (1, 8, 9) → False) (case2 : Pick s (6, 8, 9) → False) (case3 : Pick s (7, 8, 9) → False) (case4 : Pick s (8, 9, 10) → False) : False := by
  have cases : Pick s (0, 8, 9) ∨ Pick s (1, 8, 9) ∨ Pick s (6, 8, 9) ∨ Pick s (7, 8, 9) ∨ Pick s (8, 9, 10) ∨ False := choices h [(0, 8, 9), (1, 8, 9), (6, 8, 9), (7, 8, 9), (8, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_8_10 {t} {s : State 10 t} (h : Need s (8, 10))
    (case0 : Pick s (0, 8, 10) → False) (case1 : Pick s (1, 8, 10) → False) (case2 : Pick s (5, 8, 10) → False) (case3 : Pick s (6, 8, 10) → False) (case4 : Pick s (7, 8, 10) → False) : False := by
  have cases : Pick s (0, 8, 10) ∨ Pick s (1, 8, 10) ∨ Pick s (5, 8, 10) ∨ Pick s (6, 8, 10) ∨ Pick s (7, 8, 10) ∨ False := choices h [(0, 8, 10), (1, 8, 10), (5, 8, 10), (6, 8, 10), (7, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_9_0 {t} {s : State 10 t} (h : Need s (9, 0))
    (case0 : Pick s (0, 1, 9) → False) (case1 : Pick s (0, 2, 9) → False) (case2 : Pick s (0, 7, 9) → False) (case3 : Pick s (0, 8, 9) → False) (case4 : Pick s (0, 10, 9) → False) : False := by
  have cases : Pick s (0, 1, 9) ∨ Pick s (0, 2, 9) ∨ Pick s (0, 7, 9) ∨ Pick s (0, 8, 9) ∨ Pick s (0, 10, 9) ∨ False := choices h [(0, 1, 9), (0, 2, 9), (0, 7, 9), (0, 8, 9), (0, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_9_1 {t} {s : State 10 t} (h : Need s (9, 1))
    (case0 : Pick s (1, 2, 9) → False) (case1 : Pick s (1, 8, 9) → False) (case2 : Pick s (1, 10, 9) → False) : False := by
  have cases : Pick s (1, 2, 9) ∨ Pick s (1, 8, 9) ∨ Pick s (1, 10, 9) ∨ False := choices h [(1, 2, 9), (1, 8, 9), (1, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_9_2 {t} {s : State 10 t} (h : Need s (9, 2))
    (case0 : Pick s (2, 10, 9) → False) : False := by
  have cases : Pick s (2, 10, 9) ∨ False := choices h [(2, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 id) cases
theorem pick10_9_6 {t} {s : State 10 t} (h : Need s (9, 6))
    (case0 : Pick s (6, 7, 9) → False) (case1 : Pick s (6, 8, 9) → False) (case2 : Pick s (6, 10, 9) → False) : False := by
  have cases : Pick s (6, 7, 9) ∨ Pick s (6, 8, 9) ∨ Pick s (6, 10, 9) ∨ False := choices h [(6, 7, 9), (6, 8, 9), (6, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 id))) cases
theorem pick10_9_7 {t} {s : State 10 t} (h : Need s (9, 7))
    (case0 : Pick s (7, 8, 9) → False) (case1 : Pick s (7, 10, 9) → False) : False := by
  have cases : Pick s (7, 8, 9) ∨ Pick s (7, 10, 9) ∨ False := choices h [(7, 8, 9), (7, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 id)) cases
theorem pick10_9_10 {t} {s : State 10 t} (h : Need s (9, 10))
    (case0 : Pick s (1, 9, 10) → False) (case1 : Pick s (2, 9, 10) → False) (case2 : Pick s (6, 9, 10) → False) (case3 : Pick s (7, 9, 10) → False) (case4 : Pick s (8, 9, 10) → False) : False := by
  have cases : Pick s (1, 9, 10) ∨ Pick s (2, 9, 10) ∨ Pick s (6, 9, 10) ∨ Pick s (7, 9, 10) ∨ Pick s (8, 9, 10) ∨ False := choices h [(1, 9, 10), (2, 9, 10), (6, 9, 10), (7, 9, 10), (8, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_0 {t} {s : State 10 t} (h : Need s (10, 0))
    (case0 : Pick s (0, 1, 10) → False) (case1 : Pick s (0, 2, 10) → False) (case2 : Pick s (0, 3, 10) → False) (case3 : Pick s (0, 7, 10) → False) (case4 : Pick s (0, 8, 10) → False) : False := by
  have cases : Pick s (0, 1, 10) ∨ Pick s (0, 2, 10) ∨ Pick s (0, 3, 10) ∨ Pick s (0, 7, 10) ∨ Pick s (0, 8, 10) ∨ False := choices h [(0, 1, 10), (0, 2, 10), (0, 3, 10), (0, 7, 10), (0, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_1 {t} {s : State 10 t} (h : Need s (10, 1))
    (case0 : Pick s (1, 2, 10) → False) (case1 : Pick s (1, 3, 10) → False) (case2 : Pick s (1, 4, 10) → False) (case3 : Pick s (1, 8, 10) → False) (case4 : Pick s (1, 9, 10) → False) : False := by
  have cases : Pick s (1, 2, 10) ∨ Pick s (1, 3, 10) ∨ Pick s (1, 4, 10) ∨ Pick s (1, 8, 10) ∨ Pick s (1, 9, 10) ∨ False := choices h [(1, 2, 10), (1, 3, 10), (1, 4, 10), (1, 8, 10), (1, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_2 {t} {s : State 10 t} (h : Need s (10, 2))
    (case0 : Pick s (0, 10, 2) → False) (case1 : Pick s (2, 3, 10) → False) (case2 : Pick s (2, 4, 10) → False) (case3 : Pick s (2, 5, 10) → False) (case4 : Pick s (2, 9, 10) → False) : False := by
  have cases : Pick s (0, 10, 2) ∨ Pick s (2, 3, 10) ∨ Pick s (2, 4, 10) ∨ Pick s (2, 5, 10) ∨ Pick s (2, 9, 10) ∨ False := choices h [(0, 10, 2), (2, 3, 10), (2, 4, 10), (2, 5, 10), (2, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_3 {t} {s : State 10 t} (h : Need s (10, 3))
    (case0 : Pick s (0, 10, 3) → False) (case1 : Pick s (1, 10, 3) → False) (case2 : Pick s (3, 4, 10) → False) (case3 : Pick s (3, 5, 10) → False) (case4 : Pick s (3, 6, 10) → False) : False := by
  have cases : Pick s (0, 10, 3) ∨ Pick s (1, 10, 3) ∨ Pick s (3, 4, 10) ∨ Pick s (3, 5, 10) ∨ Pick s (3, 6, 10) ∨ False := choices h [(0, 10, 3), (1, 10, 3), (3, 4, 10), (3, 5, 10), (3, 6, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_4 {t} {s : State 10 t} (h : Need s (10, 4))
    (case0 : Pick s (1, 10, 4) → False) (case1 : Pick s (2, 10, 4) → False) (case2 : Pick s (4, 5, 10) → False) (case3 : Pick s (4, 6, 10) → False) (case4 : Pick s (4, 7, 10) → False) : False := by
  have cases : Pick s (1, 10, 4) ∨ Pick s (2, 10, 4) ∨ Pick s (4, 5, 10) ∨ Pick s (4, 6, 10) ∨ Pick s (4, 7, 10) ∨ False := choices h [(1, 10, 4), (2, 10, 4), (4, 5, 10), (4, 6, 10), (4, 7, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_5 {t} {s : State 10 t} (h : Need s (10, 5))
    (case0 : Pick s (2, 10, 5) → False) (case1 : Pick s (3, 10, 5) → False) (case2 : Pick s (5, 6, 10) → False) (case3 : Pick s (5, 7, 10) → False) (case4 : Pick s (5, 8, 10) → False) : False := by
  have cases : Pick s (2, 10, 5) ∨ Pick s (3, 10, 5) ∨ Pick s (5, 6, 10) ∨ Pick s (5, 7, 10) ∨ Pick s (5, 8, 10) ∨ False := choices h [(2, 10, 5), (3, 10, 5), (5, 6, 10), (5, 7, 10), (5, 8, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_6 {t} {s : State 10 t} (h : Need s (10, 6))
    (case0 : Pick s (3, 10, 6) → False) (case1 : Pick s (4, 10, 6) → False) (case2 : Pick s (6, 7, 10) → False) (case3 : Pick s (6, 8, 10) → False) (case4 : Pick s (6, 9, 10) → False) : False := by
  have cases : Pick s (3, 10, 6) ∨ Pick s (4, 10, 6) ∨ Pick s (6, 7, 10) ∨ Pick s (6, 8, 10) ∨ Pick s (6, 9, 10) ∨ False := choices h [(3, 10, 6), (4, 10, 6), (6, 7, 10), (6, 8, 10), (6, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_7 {t} {s : State 10 t} (h : Need s (10, 7))
    (case0 : Pick s (0, 10, 7) → False) (case1 : Pick s (4, 10, 7) → False) (case2 : Pick s (5, 10, 7) → False) (case3 : Pick s (7, 8, 10) → False) (case4 : Pick s (7, 9, 10) → False) : False := by
  have cases : Pick s (0, 10, 7) ∨ Pick s (4, 10, 7) ∨ Pick s (5, 10, 7) ∨ Pick s (7, 8, 10) ∨ Pick s (7, 9, 10) ∨ False := choices h [(0, 10, 7), (4, 10, 7), (5, 10, 7), (7, 8, 10), (7, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_8 {t} {s : State 10 t} (h : Need s (10, 8))
    (case0 : Pick s (0, 10, 8) → False) (case1 : Pick s (1, 10, 8) → False) (case2 : Pick s (5, 10, 8) → False) (case3 : Pick s (6, 10, 8) → False) (case4 : Pick s (8, 9, 10) → False) : False := by
  have cases : Pick s (0, 10, 8) ∨ Pick s (1, 10, 8) ∨ Pick s (5, 10, 8) ∨ Pick s (6, 10, 8) ∨ Pick s (8, 9, 10) ∨ False := choices h [(0, 10, 8), (1, 10, 8), (5, 10, 8), (6, 10, 8), (8, 9, 10)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem pick10_10_9 {t} {s : State 10 t} (h : Need s (10, 9))
    (case0 : Pick s (0, 10, 9) → False) (case1 : Pick s (1, 10, 9) → False) (case2 : Pick s (2, 10, 9) → False) (case3 : Pick s (6, 10, 9) → False) (case4 : Pick s (7, 10, 9) → False) : False := by
  have cases : Pick s (0, 10, 9) ∨ Pick s (1, 10, 9) ∨ Pick s (2, 10, 9) ∨ Pick s (6, 10, 9) ∨ Pick s (7, 10, 9) ∨ False := choices h [(0, 10, 9), (1, 10, 9), (2, 10, 9), (6, 10, 9), (7, 10, 9)] (by decide +kernel)
  exact (fun rest => Or.elim rest case0 (fun rest => Or.elim rest case1 (fun rest => Or.elim rest case2 (fun rest => Or.elim rest case3 (fun rest => Or.elim rest case4 id))))) cases
theorem overBudget10 {t} {s : State 10 t} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : F}
    (h0 : Pick s x0) (h1 : Pick s x1) (h2 : Pick s x2) (h3 : Pick s x3) (h4 : Pick s x4) (h5 : Pick s x5) (h6 : Pick s x6) (h7 : Pick s x7) (h8 : Pick s x8) (h9 : Pick s x9) (h10 : Pick s x10)
    (big : 10 < [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10].toFinset.card := by decide +kernel) : False :=
  over s [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] big ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,True.intro⟩
end DiskCover.Plantri.FixedRim.Eleven
