import DiskCovering.N11.Classification.State
import DiskCovering.N11.Classification.EDefs
import DiskCovering.N11.Classification.Motion
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

structure Ang9 {t : ℝ} (s : State 9 t) (x : ℕ → ℝ) : Prop where
  lap : x 9 = x 0 + 2*π
  a0 : x 1-x 0 ≤ 1240761*unit
  b0 : x 0 ≤ x 1
  a1 : x 2-x 1 ≤ 1240761*unit
  b1 : x 1 ≤ x 2
  a2 : x 3-x 2 ≤ 1240761*unit
  b2 : x 2 ≤ x 3
  a3 : x 4-x 3 ≤ 1240761*unit
  b3 : x 3 ≤ x 4
  a4 : x 5-x 4 ≤ 1240761*unit
  b4 : x 4 ≤ x 5
  a5 : x 6-x 5 ≤ 1240761*unit
  b5 : x 5 ≤ x 6
  a6 : x 7-x 6 ≤ 1240761*unit
  b6 : x 6 ≤ x 7
  a7 : x 8-x 7 ≤ 1240761*unit
  b7 : x 7 ≤ x 8
  a8 : x 9-x 8 ≤ 1240761*unit
  b8 : x 8 ≤ x 9
  c0_2 : edge (M 9 s.T) 0 2 → x 3 - x 0 ≤ 2748011*unit
  c1_3 : edge (M 9 s.T) 1 3 → x 4 - x 1 ≤ 2748011*unit
  c2_4 : edge (M 9 s.T) 2 4 → x 5 - x 2 ≤ 2748011*unit
  c3_5 : edge (M 9 s.T) 3 5 → x 6 - x 3 ≤ 2748011*unit
  c4_6 : edge (M 9 s.T) 4 6 → x 7 - x 4 ≤ 2748011*unit
  c5_7 : edge (M 9 s.T) 5 7 → x 8 - x 5 ≤ 2748011*unit
  c6_8 : edge (M 9 s.T) 6 8 → x 9 - x 6 ≤ 2748011*unit
  c7_0 : edge (M 9 s.T) 7 0 → x 1 + 2*π - x 7 ≤ 2748011*unit
  c8_1 : edge (M 9 s.T) 8 1 → x 2 + 2*π - x 8 ≤ 2748011*unit
theorem angles9 {t} (s : State 9 t) : ∃ x, Ang9 s x := by
  obtain ⟨z,u,q,w⟩ := s.feas
  have lt := q.trans_le s.lt
  let v : ℕ → I := fun i => Fin.ofNat 11 (i%9)
  obtain ⟨x,lap,h⟩ := Grid.order (l:=9) w lt v (by change (R 9).toFinset.card = 9; decide +kernel)
    (by change (v 0,v 1) ∈ (R 9).toFinset; unfold v; decide +kernel)
    (by change ∀ i : Fin 9, ∀ j : I, (v i.val,j) ∈ (R 9).toFinset → j = v (i.val+1); unfold v; decide +kernel)
  obtain ⟨a0,b0,l0,r0⟩ := h 0 (by decide)
  change d (pt (x 0)) (z 0) ≤ u at l0
  change d (pt (x 1)) (z 0) ≤ u at r0
  obtain ⟨a1,b1,l1,r1⟩ := h 1 (by decide)
  change d (pt (x 1)) (z 1) ≤ u at l1
  change d (pt (x 2)) (z 1) ≤ u at r1
  obtain ⟨a2,b2,l2,r2⟩ := h 2 (by decide)
  change d (pt (x 2)) (z 2) ≤ u at l2
  change d (pt (x 3)) (z 2) ≤ u at r2
  obtain ⟨a3,b3,l3,r3⟩ := h 3 (by decide)
  change d (pt (x 3)) (z 3) ≤ u at l3
  change d (pt (x 4)) (z 3) ≤ u at r3
  obtain ⟨a4,b4,l4,r4⟩ := h 4 (by decide)
  change d (pt (x 4)) (z 4) ≤ u at l4
  change d (pt (x 5)) (z 4) ≤ u at r4
  obtain ⟨a5,b5,l5,r5⟩ := h 5 (by decide)
  change d (pt (x 5)) (z 5) ≤ u at l5
  change d (pt (x 6)) (z 5) ≤ u at r5
  obtain ⟨a6,b6,l6,r6⟩ := h 6 (by decide)
  change d (pt (x 6)) (z 6) ≤ u at l6
  change d (pt (x 7)) (z 6) ≤ u at r6
  obtain ⟨a7,b7,l7,r7⟩ := h 7 (by decide)
  change d (pt (x 7)) (z 7) ≤ u at l7
  change d (pt (x 8)) (z 7) ≤ u at r7
  obtain ⟨a8,b8,l8,r8⟩ := h 8 (by decide)
  change d (pt (x 8)) (z 8) ≤ u at l8
  change d (pt (x 9)) (z 8) ≤ u at r8
  refine ⟨x,lap,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,a6,b6,a7,b7,a8,b8, ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    apply Grid.shortcut w lt e l0 r2
    linarith only [lap,show 0 < unit by unfold unit; positivity,a0,a1,a2]
  · intro e
    apply Grid.shortcut w lt e l1 r3
    linarith only [lap,show 0 < unit by unfold unit; positivity,a1,a2,a3]
  · intro e
    apply Grid.shortcut w lt e l2 r4
    linarith only [lap,show 0 < unit by unfold unit; positivity,a2,a3,a4]
  · intro e
    apply Grid.shortcut w lt e l3 r5
    linarith only [lap,show 0 < unit by unfold unit; positivity,a3,a4,a5]
  · intro e
    apply Grid.shortcut w lt e l4 r6
    linarith only [lap,show 0 < unit by unfold unit; positivity,a4,a5,a6]
  · intro e
    apply Grid.shortcut w lt e l5 r7
    linarith only [lap,show 0 < unit by unfold unit; positivity,a5,a6,a7]
  · intro e
    apply Grid.shortcut w lt e l6 r8
    linarith only [lap,show 0 < unit by unfold unit; positivity,a6,a7,a8]
  · intro e
    have p : d (pt (x 1+2*π)) (z 0) ≤ u := by rw [wrap]; exact r0
    apply Grid.shortcut w lt e l7 p
    linarith only [lap,show 0 < unit by unfold unit; positivity,a7,a8,a0]
  · intro e
    have p : d (pt (x 2+2*π)) (z 1) ≤ u := by rw [wrap]; exact r1
    apply Grid.shortcut w lt e l8 p
    linarith only [lap,show 0 < unit by unfold unit; positivity,a8,a0,a1]
structure Cuts9 {t} (s : State 9 t) : Prop where
  n0 : edge (M 9 s.T) 0 2 → edge (M 9 s.T) 3 5 → False
  n1 : edge (M 9 s.T) 0 2 → edge (M 9 s.T) 4 6 → False
  n2 : edge (M 9 s.T) 0 2 → edge (M 9 s.T) 5 7 → False
  n3 : edge (M 9 s.T) 0 2 → edge (M 9 s.T) 6 8 → False
  n4 : edge (M 9 s.T) 1 3 → edge (M 9 s.T) 4 6 → False
  n5 : edge (M 9 s.T) 1 3 → edge (M 9 s.T) 5 7 → False
  n6 : edge (M 9 s.T) 1 3 → edge (M 9 s.T) 6 8 → False
  n7 : edge (M 9 s.T) 1 3 → edge (M 9 s.T) 7 0 → False
  n8 : edge (M 9 s.T) 2 4 → edge (M 9 s.T) 5 7 → False
  n9 : edge (M 9 s.T) 2 4 → edge (M 9 s.T) 6 8 → False
  n10 : edge (M 9 s.T) 2 4 → edge (M 9 s.T) 7 0 → False
  n11 : edge (M 9 s.T) 2 4 → edge (M 9 s.T) 8 1 → False
  n12 : edge (M 9 s.T) 3 5 → edge (M 9 s.T) 6 8 → False
  n13 : edge (M 9 s.T) 3 5 → edge (M 9 s.T) 7 0 → False
  n14 : edge (M 9 s.T) 3 5 → edge (M 9 s.T) 8 1 → False
  n15 : edge (M 9 s.T) 4 6 → edge (M 9 s.T) 7 0 → False
  n16 : edge (M 9 s.T) 4 6 → edge (M 9 s.T) 8 1 → False
  n17 : edge (M 9 s.T) 5 7 → edge (M 9 s.T) 8 1 → False
theorem cuts9 {t} (s : State 9 t) : Cuts9 s := by
  obtain ⟨x,h⟩ := angles9 s
  constructor
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c3_5 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c4_6 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c5_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c6_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c4_6 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c5_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c6_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c5_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c6_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c3_5 e0
    have q1 := h.c6_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c3_5 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c3_5 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c4_6 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c4_6 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]
  · intro e0 e1
    have q0 := h.c5_7 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,q0,q1]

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

theorem kill23842_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)]) : False :=
  fire d.n23842 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)] (by decide +kernel) j
theorem kill23842_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)]) : False :=
  fire (flip d.n23842) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)] (by decide +kernel) j
theorem kill24832_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (2, 10, 4), (2, 3, 10), (4, 10, 3)]) : False :=
  fire d.n24832 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (2, 10, 4), (2, 3, 10), (4, 10, 3)] (by decide +kernel) j
theorem kill24832_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 4, 2), (9, 5, 4), (9, 6, 5), (9, 7, 6), (2, 4, 10), (2, 10, 3), (4, 3, 10)]) : False :=
  fire (flip d.n24832) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 4, 2), (9, 5, 4), (9, 6, 5), (9, 7, 6), (2, 4, 10), (2, 10, 3), (4, 3, 10)] (by decide +kernel) j
theorem kill24864_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 10), (9, 7, 8), (9, 10, 3), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7)]) : False :=
  fire d.n24864 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 10), (9, 7, 8), (9, 10, 3), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7)] (by decide +kernel) j
theorem kill24864_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 10, 3), (9, 8, 7), (9, 3, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6)]) : False :=
  fire (flip d.n24864) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 10, 3), (9, 8, 7), (9, 3, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6)] (by decide +kernel) j
theorem kill24871_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 10, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24871 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 10, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24871_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 10), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24871) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 10), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill24877_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (9, 7, 10), (8, 10, 7)]) : False :=
  fire d.n24877 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (9, 7, 10), (8, 10, 7)] (by decide +kernel) j
theorem kill24877_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6), (9, 10, 7), (8, 7, 10)]) : False :=
  fire (flip d.n24877) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6), (9, 10, 7), (8, 7, 10)] (by decide +kernel) j
theorem kill24883_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 10), (9, 10, 7), (6, 7, 10)]) : False :=
  fire d.n24883 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 10), (9, 10, 7), (6, 7, 10)] (by decide +kernel) j
theorem kill24883_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 10, 6), (9, 7, 10), (6, 10, 7)]) : False :=
  fire (flip d.n24883) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 10, 6), (9, 7, 10), (6, 10, 7)] (by decide +kernel) j
theorem kill24890_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)]) : False :=
  fire d.n24890 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)] (by decide +kernel) j
theorem kill24890_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)]) : False :=
  fire (flip d.n24890) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)] (by decide +kernel) j
theorem kill24894_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24894 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24894_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24894) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill25046_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 2), (0, 2, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (2, 3, 10), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25046 (by decide +kernel) m [(0, 1, 9), (0, 9, 2), (0, 2, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (2, 3, 10), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25046_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 2, 9), (0, 10, 2), (0, 7, 10), (0, 8, 7), (1, 9, 2), (2, 10, 3), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25046) (by decide +kernel) m [(0, 9, 1), (0, 2, 9), (0, 10, 2), (0, 7, 10), (0, 8, 7), (1, 9, 2), (2, 10, 3), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25059_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25059 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25059_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25059) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25197_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 7, 10), (9, 5, 7), (9, 2, 3), (9, 3, 4), (9, 4, 5), (7, 5, 6)]) : False :=
  fire d.n25197 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 7, 10), (9, 5, 7), (9, 2, 3), (9, 3, 4), (9, 4, 5), (7, 5, 6)] (by decide +kernel) j
theorem kill25197_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 7), (9, 7, 5), (9, 3, 2), (9, 4, 3), (9, 5, 4), (7, 6, 5)]) : False :=
  fire (flip d.n25197) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 7), (9, 7, 5), (9, 3, 2), (9, 4, 3), (9, 5, 4), (7, 6, 5)] (by decide +kernel) j
theorem kill25298_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 8), (1, 9, 8), (1, 2, 3), (1, 3, 9), (8, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)]) : False :=
  fire d.n25298 (by decide +kernel) m [(0, 1, 8), (1, 9, 8), (1, 2, 3), (1, 3, 9), (8, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)] (by decide +kernel) j
theorem kill25298_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 8, 1), (1, 8, 9), (1, 3, 2), (1, 9, 3), (8, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)]) : False :=
  fire (flip d.n25298) (by decide +kernel) m [(0, 8, 1), (1, 8, 9), (1, 3, 2), (1, 9, 3), (8, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)] (by decide +kernel) j
theorem kill25344_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 4), (9, 4, 10), (9, 10, 5), (9, 5, 6), (4, 5, 10)]) : False :=
  fire d.n25344 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 4), (9, 4, 10), (9, 10, 5), (9, 5, 6), (4, 5, 10)] (by decide +kernel) j
theorem kill25344_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 4, 3), (9, 10, 4), (9, 5, 10), (9, 6, 5), (4, 10, 5)]) : False :=
  fire (flip d.n25344) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 4, 3), (9, 10, 4), (9, 5, 10), (9, 6, 5), (4, 10, 5)] (by decide +kernel) j
theorem kill25390_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 3, 9), (1, 2, 3), (9, 8, 10), (9, 7, 8), (9, 3, 5), (9, 5, 6), (9, 6, 7), (3, 4, 5)]) : False :=
  fire d.n25390 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 3, 9), (1, 2, 3), (9, 8, 10), (9, 7, 8), (9, 3, 5), (9, 5, 6), (9, 6, 7), (3, 4, 5)] (by decide +kernel) j
theorem kill25390_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 3), (1, 3, 2), (9, 10, 8), (9, 8, 7), (9, 5, 3), (9, 6, 5), (9, 7, 6), (3, 5, 4)]) : False :=
  fire (flip d.n25390) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 3), (1, 3, 2), (9, 10, 8), (9, 8, 7), (9, 5, 3), (9, 6, 5), (9, 7, 6), (3, 5, 4)] (by decide +kernel) j
theorem kill25400_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25400 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25400_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25400) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25427_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 3, 9), (9, 4, 10), (9, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n25427 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 3, 9), (9, 4, 10), (9, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill25427_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 3), (9, 10, 4), (9, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n25427) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 3), (9, 10, 4), (9, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill25439_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25439 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25439_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25439) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25451_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (8, 6, 7)]) : False :=
  fire d.n25451 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (8, 6, 7)] (by decide +kernel) j
theorem kill25451_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5), (8, 7, 6)]) : False :=
  fire (flip d.n25451) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5), (8, 7, 6)] (by decide +kernel) j
theorem kill25464_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)]) : False :=
  fire d.n25464 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)] (by decide +kernel) j
theorem kill25464_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)]) : False :=
  fire (flip d.n25464) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)] (by decide +kernel) j
theorem kill27314_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 10, 9), (1, 2, 10), (9, 6, 7), (9, 10, 5), (9, 5, 6), (2, 3, 10), (10, 4, 5), (10, 3, 4)]) : False :=
  fire d.n27314 (by decide +kernel) m [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 10, 9), (1, 2, 10), (9, 6, 7), (9, 10, 5), (9, 5, 6), (2, 3, 10), (10, 4, 5), (10, 3, 4)] (by decide +kernel) j
theorem kill27314_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 10), (1, 10, 2), (9, 7, 6), (9, 5, 10), (9, 6, 5), (2, 10, 3), (10, 5, 4), (10, 4, 3)]) : False :=
  fire (flip d.n27314) (by decide +kernel) m [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 10), (1, 10, 2), (9, 7, 6), (9, 5, 10), (9, 6, 5), (2, 10, 3), (10, 5, 4), (10, 4, 3)] (by decide +kernel) j
theorem kill27338_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 2, 9), (9, 10, 7), (9, 2, 3), (9, 3, 10), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)]) : False :=
  fire d.n27338 (by decide +kernel) m [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 2, 9), (9, 10, 7), (9, 2, 3), (9, 3, 10), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)] (by decide +kernel) j
theorem kill27338_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 2), (9, 7, 10), (9, 3, 2), (9, 10, 3), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)]) : False :=
  fire (flip d.n27338) (by decide +kernel) m [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 2), (9, 7, 10), (9, 3, 2), (9, 10, 3), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)] (by decide +kernel) j
theorem kill28496_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 5, 10), (3, 4, 5), (10, 5, 7), (7, 5, 6)]) : False :=
  fire d.n28496 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 5, 10), (3, 4, 5), (10, 5, 7), (7, 5, 6)] (by decide +kernel) j
theorem kill28496_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 5), (3, 5, 4), (10, 7, 5), (7, 6, 5)]) : False :=
  fire (flip d.n28496) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 5), (3, 5, 4), (10, 7, 5), (7, 6, 5)] (by decide +kernel) j
theorem kill29026_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 7, 8), (9, 10, 6), (9, 6, 7), (4, 5, 10), (10, 5, 6)]) : False :=
  fire d.n29026 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 7, 8), (9, 10, 6), (9, 6, 7), (4, 5, 10), (10, 5, 6)] (by decide +kernel) j
theorem kill29026_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 7), (9, 6, 10), (9, 7, 6), (4, 10, 5), (10, 6, 5)]) : False :=
  fire (flip d.n29026) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 7), (9, 6, 10), (9, 7, 6), (4, 10, 5), (10, 6, 5)] (by decide +kernel) j
theorem kill29143_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 10), (9, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)]) : False :=
  fire d.n29143 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 10), (9, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)] (by decide +kernel) j
theorem kill29143_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 10, 3), (9, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)]) : False :=
  fire (flip d.n29143) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 10, 3), (9, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)] (by decide +kernel) j
theorem kill29210_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 4, 9), (2, 3, 4), (9, 7, 8), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)]) : False :=
  fire d.n29210 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 4, 9), (2, 3, 4), (9, 7, 8), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)] (by decide +kernel) j
theorem kill29210_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 4), (2, 4, 3), (9, 8, 7), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)]) : False :=
  fire (flip d.n29210) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 4), (2, 4, 3), (9, 8, 7), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)] (by decide +kernel) j
theorem kill58615_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 10), (9, 10, 5), (9, 5, 6), (9, 6, 7), (3, 4, 10), (10, 4, 5)]) : False :=
  fire d.n58615 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 10), (9, 10, 5), (9, 5, 6), (9, 6, 7), (3, 4, 10), (10, 4, 5)] (by decide +kernel) j
theorem kill58615_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 10, 3), (9, 5, 10), (9, 6, 5), (9, 7, 6), (3, 10, 4), (10, 5, 4)]) : False :=
  fire (flip d.n58615) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 10, 3), (9, 5, 10), (9, 6, 5), (9, 7, 6), (3, 10, 4), (10, 5, 4)] (by decide +kernel) j
theorem kill60265_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 5, 7), (10, 3, 4), (10, 4, 5), (7, 5, 6)]) : False :=
  fire d.n60265 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 5, 7), (10, 3, 4), (10, 4, 5), (7, 5, 6)] (by decide +kernel) j
theorem kill60265_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 5), (10, 4, 3), (10, 5, 4), (7, 6, 5)]) : False :=
  fire (flip d.n60265) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 5), (10, 4, 3), (10, 5, 4), (7, 6, 5)] (by decide +kernel) j
theorem kill60275_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 6, 7), (10, 3, 5), (10, 5, 6), (3, 4, 5)]) : False :=
  fire d.n60275 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 6, 7), (10, 3, 5), (10, 5, 6), (3, 4, 5)] (by decide +kernel) j
theorem kill60275_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 6), (10, 5, 3), (10, 6, 5), (3, 5, 4)]) : False :=
  fire (flip d.n60275) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 6), (10, 5, 3), (10, 6, 5), (3, 5, 4)] (by decide +kernel) j
theorem kill60289_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 3), (1, 3, 10), (9, 10, 8), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n60289 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 3), (1, 3, 10), (9, 10, 8), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill60289_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 3, 2), (1, 10, 3), (9, 8, 10), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n60289) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 3, 2), (1, 10, 3), (9, 8, 10), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill60301_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 8), (1, 10, 8), (1, 2, 9), (1, 9, 10), (8, 10, 7), (2, 3, 9), (9, 7, 10), (9, 6, 7), (9, 3, 4), (9, 4, 5), (9, 5, 6)]) : False :=
  fire d.n60301 (by decide +kernel) m [(0, 1, 8), (1, 10, 8), (1, 2, 9), (1, 9, 10), (8, 10, 7), (2, 3, 9), (9, 7, 10), (9, 6, 7), (9, 3, 4), (9, 4, 5), (9, 5, 6)] (by decide +kernel) j
theorem kill60301_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 8, 1), (1, 8, 10), (1, 9, 2), (1, 10, 9), (8, 7, 10), (2, 9, 3), (9, 10, 7), (9, 7, 6), (9, 4, 3), (9, 5, 4), (9, 6, 5)]) : False :=
  fire (flip d.n60301) (by decide +kernel) m [(0, 8, 1), (1, 8, 10), (1, 9, 2), (1, 10, 9), (8, 7, 10), (2, 9, 3), (9, 10, 7), (9, 7, 6), (9, 4, 3), (9, 5, 4), (9, 6, 5)] (by decide +kernel) j
theorem kill61360_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 6), (8, 6, 7), (2, 3, 10), (10, 4, 6), (10, 3, 4), (6, 4, 5)]) : False :=
  fire d.n61360 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 6), (8, 6, 7), (2, 3, 10), (10, 4, 6), (10, 3, 4), (6, 4, 5)] (by decide +kernel) j
theorem kill61360_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 6, 10), (8, 7, 6), (2, 10, 3), (10, 6, 4), (10, 4, 3), (6, 5, 4)]) : False :=
  fire (flip d.n61360) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 6, 10), (8, 7, 6), (2, 10, 3), (10, 6, 4), (10, 4, 3), (6, 5, 4)] (by decide +kernel) j
theorem kill61510_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 4, 10), (2, 3, 4), (10, 6, 7), (10, 4, 6), (4, 5, 6)]) : False :=
  fire d.n61510 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 4, 10), (2, 3, 4), (10, 6, 7), (10, 4, 6), (4, 5, 6)] (by decide +kernel) j
theorem kill61510_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 4), (2, 4, 3), (10, 7, 6), (10, 6, 4), (4, 6, 5)]) : False :=
  fire (flip d.n61510) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 4), (2, 4, 3), (10, 7, 6), (10, 6, 4), (4, 6, 5)] (by decide +kernel) j
theorem kill61673_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 8), (1, 10, 8), (1, 2, 3), (1, 3, 9), (1, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)]) : False :=
  fire d.n61673 (by decide +kernel) m [(0, 1, 8), (1, 10, 8), (1, 2, 3), (1, 3, 9), (1, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)] (by decide +kernel) j
theorem kill61673_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 8, 1), (1, 8, 10), (1, 3, 2), (1, 9, 3), (1, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)]) : False :=
  fire (flip d.n61673) (by decide +kernel) m [(0, 8, 1), (1, 8, 10), (1, 3, 2), (1, 9, 3), (1, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)] (by decide +kernel) j
theorem kill61753_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 10, 9), (2, 3, 10), (9, 10, 7), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)]) : False :=
  fire d.n61753 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 10, 9), (2, 3, 10), (9, 10, 7), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)] (by decide +kernel) j
theorem kill61753_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 10), (2, 10, 3), (9, 7, 10), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)]) : False :=
  fire (flip d.n61753) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 10), (2, 10, 3), (9, 7, 10), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)] (by decide +kernel) j
theorem motion256521129304 : Motion 9 false (Cert.unpack 11 256521129304) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282458553905 : Motion 9 false (Cert.unpack 11 282458553905) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258879076995 : Motion 9 false (Cert.unpack 11 258879076995) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284816501596 : Motion 9 false (Cert.unpack 11 284816501596) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254917724864 : Motion 9 true (Cert.unpack 11 254917724864) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280855149465 : Motion 9 true (Cert.unpack 11 280855149465) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257275672555 : Motion 9 true (Cert.unpack 11 257275672555) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283213097156 : Motion 9 true (Cert.unpack 11 283213097156) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254827694144 : Motion 9 false (Cert.unpack 11 254827694144) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280765118745 : Motion 9 false (Cert.unpack 11 280765118745) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257185641835 : Motion 9 false (Cert.unpack 11 257185641835) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283123066436 : Motion 9 false (Cert.unpack 11 283123066436) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255153519534 : Motion 9 true (Cert.unpack 11 255153519534) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281090944135 : Motion 9 true (Cert.unpack 11 281090944135) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257511467225 : Motion 9 true (Cert.unpack 11 257511467225) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283448891826 : Motion 9 true (Cert.unpack 11 283448891826) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254888104374 : Motion 9 false (Cert.unpack 11 254888104374) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280825528975 : Motion 9 false (Cert.unpack 11 280825528975) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257246052065 : Motion 9 false (Cert.unpack 11 257246052065) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283183476666 : Motion 9 false (Cert.unpack 11 283183476666) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255107955094 : Motion 9 false (Cert.unpack 11 255107955094) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281045379695 : Motion 9 false (Cert.unpack 11 281045379695) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257465902785 : Motion 9 false (Cert.unpack 11 257465902785) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283403327386 : Motion 9 false (Cert.unpack 11 283403327386) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255342300404 : Motion 9 false (Cert.unpack 11 255342300404) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281279725005 : Motion 9 false (Cert.unpack 11 281279725005) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257700248095 : Motion 9 false (Cert.unpack 11 257700248095) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283637672696 : Motion 9 false (Cert.unpack 11 283637672696) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255577963404 : Motion 9 false (Cert.unpack 11 255577963404) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281515388005 : Motion 9 false (Cert.unpack 11 281515388005) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257935911095 : Motion 9 false (Cert.unpack 11 257935911095) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283873335696 : Motion 9 false (Cert.unpack 11 283873335696) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255813746194 : Motion 9 false (Cert.unpack 11 255813746194) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281751170795 : Motion 9 false (Cert.unpack 11 281751170795) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258171693885 : Motion 9 false (Cert.unpack 11 258171693885) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284109118486 : Motion 9 false (Cert.unpack 11 284109118486) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255389313214 : Motion 9 true (Cert.unpack 11 255389313214) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281326737815 : Motion 9 true (Cert.unpack 11 281326737815) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257747260905 : Motion 9 true (Cert.unpack 11 257747260905) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283684685506 : Motion 9 true (Cert.unpack 11 283684685506) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255625096004 : Motion 9 true (Cert.unpack 11 255625096004) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281562520605 : Motion 9 true (Cert.unpack 11 281562520605) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257983043695 : Motion 9 true (Cert.unpack 11 257983043695) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283920468296 : Motion 9 true (Cert.unpack 11 283920468296) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255860759004 : Motion 9 true (Cert.unpack 11 255860759004) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281798183605 : Motion 9 true (Cert.unpack 11 281798183605) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258218706695 : Motion 9 true (Cert.unpack 11 258218706695) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284156131296 : Motion 9 true (Cert.unpack 11 284156131296) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256095104314 : Motion 9 true (Cert.unpack 11 256095104314) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282032528915 : Motion 9 true (Cert.unpack 11 282032528915) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258453052005 : Motion 9 true (Cert.unpack 11 258453052005) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284390476606 : Motion 9 true (Cert.unpack 11 284390476606) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256314955034 : Motion 9 true (Cert.unpack 11 256314955034) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282252379635 : Motion 9 true (Cert.unpack 11 282252379635) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258672902725 : Motion 9 true (Cert.unpack 11 258672902725) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284610327326 : Motion 9 true (Cert.unpack 11 284610327326) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256049539874 : Motion 9 false (Cert.unpack 11 256049539874) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281986964475 : Motion 9 false (Cert.unpack 11 281986964475) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258407487565 : Motion 9 false (Cert.unpack 11 258407487565) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284344912166 : Motion 9 false (Cert.unpack 11 284344912166) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256375365264 : Motion 9 true (Cert.unpack 11 256375365264) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282312789865 : Motion 9 true (Cert.unpack 11 282312789865) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258733312955 : Motion 9 true (Cert.unpack 11 258733312955) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284670737556 : Motion 9 true (Cert.unpack 11 284670737556) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256285334544 : Motion 9 false (Cert.unpack 11 256285334544) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282222759145 : Motion 9 false (Cert.unpack 11 282222759145) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258643282235 : Motion 9 false (Cert.unpack 11 258643282235) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284580706836 : Motion 9 false (Cert.unpack 11 284580706836) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254681930104 : Motion 9 true (Cert.unpack 11 254681930104) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280619354705 : Motion 9 true (Cert.unpack 11 280619354705) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257039877795 : Motion 9 true (Cert.unpack 11 257039877795) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282977302396 : Motion 9 true (Cert.unpack 11 282977302396) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩

end DiskCover.Plantri.FixedRim.Eleven
