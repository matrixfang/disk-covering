import DiskCovering.N11.Classification.State
import DiskCovering.N11.Classification.EDefs
import DiskCovering.N11.Classification.Motion
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

structure Ang10 {t : ℝ} (s : State 10 t) (x : ℕ → ℝ) : Prop where
  lap : x 10 = x 0 + 2*π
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
  a9 : x 10-x 9 ≤ 1240761*unit
  b9 : x 9 ≤ x 10
  c0_2 : edge (M 10 s.T) 0 2 → x 3 - x 0 ≤ 2748011*unit
  c0_3 : edge (M 10 s.T) 0 3 → x 4 - x 0 ≤ 2748011*unit
  c1_3 : edge (M 10 s.T) 1 3 → x 4 - x 1 ≤ 2748011*unit
  c1_4 : edge (M 10 s.T) 1 4 → x 5 - x 1 ≤ 2748011*unit
  c2_4 : edge (M 10 s.T) 2 4 → x 5 - x 2 ≤ 2748011*unit
  c2_5 : edge (M 10 s.T) 2 5 → x 6 - x 2 ≤ 2748011*unit
  c3_5 : edge (M 10 s.T) 3 5 → x 6 - x 3 ≤ 2748011*unit
  c3_6 : edge (M 10 s.T) 3 6 → x 7 - x 3 ≤ 2748011*unit
  c4_6 : edge (M 10 s.T) 4 6 → x 7 - x 4 ≤ 2748011*unit
  c4_7 : edge (M 10 s.T) 4 7 → x 8 - x 4 ≤ 2748011*unit
  c5_7 : edge (M 10 s.T) 5 7 → x 8 - x 5 ≤ 2748011*unit
  c5_8 : edge (M 10 s.T) 5 8 → x 9 - x 5 ≤ 2748011*unit
  c6_8 : edge (M 10 s.T) 6 8 → x 9 - x 6 ≤ 2748011*unit
  c6_9 : edge (M 10 s.T) 6 9 → x 10 - x 6 ≤ 2748011*unit
  c7_0 : edge (M 10 s.T) 7 0 → x 1 + 2*π - x 7 ≤ 2748011*unit
  c7_9 : edge (M 10 s.T) 7 9 → x 10 - x 7 ≤ 2748011*unit
  c8_0 : edge (M 10 s.T) 8 0 → x 1 + 2*π - x 8 ≤ 2748011*unit
  c8_1 : edge (M 10 s.T) 8 1 → x 2 + 2*π - x 8 ≤ 2748011*unit
  c9_1 : edge (M 10 s.T) 9 1 → x 2 + 2*π - x 9 ≤ 2748011*unit
  c9_2 : edge (M 10 s.T) 9 2 → x 3 + 2*π - x 9 ≤ 2748011*unit
theorem angles10 {t} (s : State 10 t) : ∃ x, Ang10 s x := by
  obtain ⟨z,u,q,w⟩ := s.feas
  have lt := q.trans_le s.lt
  let v : ℕ → I := fun i => Fin.ofNat 11 (i%10)
  obtain ⟨x,lap,h⟩ := Grid.order (l:=10) w lt v (by change (R 10).toFinset.card = 10; decide +kernel)
    (by change (v 0,v 1) ∈ (R 10).toFinset; unfold v; decide +kernel)
    (by change ∀ i : Fin 10, ∀ j : I, (v i.val,j) ∈ (R 10).toFinset → j = v (i.val+1); unfold v; decide +kernel)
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
  obtain ⟨a9,b9,l9,r9⟩ := h 9 (by decide)
  change d (pt (x 9)) (z 9) ≤ u at l9
  change d (pt (x 10)) (z 9) ≤ u at r9
  refine ⟨x,lap,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,a6,b6,a7,b7,a8,b8,a9,b9, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    apply Grid.shortcut w lt e l0 r2
    linarith only [lap,show 0 < unit by unfold unit; positivity,a0,a1,a2]
  · intro e
    apply Grid.shortcut w lt e l0 r3
    linarith only [lap,show 0 < unit by unfold unit; positivity,a0,a1,a2,a3]
  · intro e
    apply Grid.shortcut w lt e l1 r3
    linarith only [lap,show 0 < unit by unfold unit; positivity,a1,a2,a3]
  · intro e
    apply Grid.shortcut w lt e l1 r4
    linarith only [lap,show 0 < unit by unfold unit; positivity,a1,a2,a3,a4]
  · intro e
    apply Grid.shortcut w lt e l2 r4
    linarith only [lap,show 0 < unit by unfold unit; positivity,a2,a3,a4]
  · intro e
    apply Grid.shortcut w lt e l2 r5
    linarith only [lap,show 0 < unit by unfold unit; positivity,a2,a3,a4,a5]
  · intro e
    apply Grid.shortcut w lt e l3 r5
    linarith only [lap,show 0 < unit by unfold unit; positivity,a3,a4,a5]
  · intro e
    apply Grid.shortcut w lt e l3 r6
    linarith only [lap,show 0 < unit by unfold unit; positivity,a3,a4,a5,a6]
  · intro e
    apply Grid.shortcut w lt e l4 r6
    linarith only [lap,show 0 < unit by unfold unit; positivity,a4,a5,a6]
  · intro e
    apply Grid.shortcut w lt e l4 r7
    linarith only [lap,show 0 < unit by unfold unit; positivity,a4,a5,a6,a7]
  · intro e
    apply Grid.shortcut w lt e l5 r7
    linarith only [lap,show 0 < unit by unfold unit; positivity,a5,a6,a7]
  · intro e
    apply Grid.shortcut w lt e l5 r8
    linarith only [lap,show 0 < unit by unfold unit; positivity,a5,a6,a7,a8]
  · intro e
    apply Grid.shortcut w lt e l6 r8
    linarith only [lap,show 0 < unit by unfold unit; positivity,a6,a7,a8]
  · intro e
    apply Grid.shortcut w lt e l6 r9
    linarith only [lap,show 0 < unit by unfold unit; positivity,a6,a7,a8,a9]
  · intro e
    have p : d (pt (x 1+2*π)) (z 0) ≤ u := by rw [wrap]; exact r0
    apply Grid.shortcut w lt e l7 p
    linarith only [lap,show 0 < unit by unfold unit; positivity,a7,a8,a9,a0]
  · intro e
    apply Grid.shortcut w lt e l7 r9
    linarith only [lap,show 0 < unit by unfold unit; positivity,a7,a8,a9]
  · intro e
    have p : d (pt (x 1+2*π)) (z 0) ≤ u := by rw [wrap]; exact r0
    apply Grid.shortcut w lt e l8 p
    linarith only [lap,show 0 < unit by unfold unit; positivity,a8,a9,a0]
  · intro e
    have p : d (pt (x 2+2*π)) (z 1) ≤ u := by rw [wrap]; exact r1
    apply Grid.shortcut w lt e l8 p
    linarith only [lap,show 0 < unit by unfold unit; positivity,a8,a9,a0,a1]
  · intro e
    have p : d (pt (x 2+2*π)) (z 1) ≤ u := by rw [wrap]; exact r1
    apply Grid.shortcut w lt e l9 p
    linarith only [lap,show 0 < unit by unfold unit; positivity,a9,a0,a1]
  · intro e
    have p : d (pt (x 3+2*π)) (z 2) ≤ u := by rw [wrap]; exact r2
    apply Grid.shortcut w lt e l9 p
    linarith only [lap,show 0 < unit by unfold unit; positivity,a9,a0,a1,a2]
structure Cuts10 {t} (s : State 10 t) : Prop where
  n0 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 3 6 → False
  n1 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 4 7 → False
  n2 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 5 8 → False
  n3 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 6 9 → False
  n4 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 3 6 → False
  n5 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 4 6 → False
  n6 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 4 7 → False
  n7 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 5 7 → False
  n8 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 5 8 → False
  n9 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 6 8 → False
  n10 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 6 9 → False
  n11 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 7 0 → False
  n12 : edge (M 10 s.T) 0 3 → edge (M 10 s.T) 7 9 → False
  n13 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 4 7 → False
  n14 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 5 8 → False
  n15 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 6 9 → False
  n16 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 7 0 → False
  n17 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 4 7 → False
  n18 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 5 7 → False
  n19 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 5 8 → False
  n20 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 6 8 → False
  n21 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 6 9 → False
  n22 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 7 0 → False
  n23 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 7 9 → False
  n24 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 8 0 → False
  n25 : edge (M 10 s.T) 1 4 → edge (M 10 s.T) 8 1 → False
  n26 : edge (M 10 s.T) 2 4 → edge (M 10 s.T) 5 8 → False
  n27 : edge (M 10 s.T) 2 4 → edge (M 10 s.T) 6 9 → False
  n28 : edge (M 10 s.T) 2 4 → edge (M 10 s.T) 7 0 → False
  n29 : edge (M 10 s.T) 2 4 → edge (M 10 s.T) 8 1 → False
  n30 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 5 8 → False
  n31 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 6 8 → False
  n32 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 6 9 → False
  n33 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 7 0 → False
  n34 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 7 9 → False
  n35 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 8 0 → False
  n36 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 8 1 → False
  n37 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 9 1 → False
  n38 : edge (M 10 s.T) 2 5 → edge (M 10 s.T) 9 2 → False
  n39 : edge (M 10 s.T) 3 5 → edge (M 10 s.T) 6 9 → False
  n40 : edge (M 10 s.T) 3 5 → edge (M 10 s.T) 7 0 → False
  n41 : edge (M 10 s.T) 3 5 → edge (M 10 s.T) 8 1 → False
  n42 : edge (M 10 s.T) 3 5 → edge (M 10 s.T) 9 2 → False
  n43 : edge (M 10 s.T) 3 6 → edge (M 10 s.T) 6 9 → False
  n44 : edge (M 10 s.T) 3 6 → edge (M 10 s.T) 7 0 → False
  n45 : edge (M 10 s.T) 3 6 → edge (M 10 s.T) 7 9 → False
  n46 : edge (M 10 s.T) 3 6 → edge (M 10 s.T) 8 0 → False
  n47 : edge (M 10 s.T) 3 6 → edge (M 10 s.T) 8 1 → False
  n48 : edge (M 10 s.T) 3 6 → edge (M 10 s.T) 9 1 → False
  n49 : edge (M 10 s.T) 3 6 → edge (M 10 s.T) 9 2 → False
  n50 : edge (M 10 s.T) 4 6 → edge (M 10 s.T) 7 0 → False
  n51 : edge (M 10 s.T) 4 6 → edge (M 10 s.T) 8 1 → False
  n52 : edge (M 10 s.T) 4 6 → edge (M 10 s.T) 9 2 → False
  n53 : edge (M 10 s.T) 4 7 → edge (M 10 s.T) 7 0 → False
  n54 : edge (M 10 s.T) 4 7 → edge (M 10 s.T) 8 0 → False
  n55 : edge (M 10 s.T) 4 7 → edge (M 10 s.T) 8 1 → False
  n56 : edge (M 10 s.T) 4 7 → edge (M 10 s.T) 9 1 → False
  n57 : edge (M 10 s.T) 4 7 → edge (M 10 s.T) 9 2 → False
  n58 : edge (M 10 s.T) 5 7 → edge (M 10 s.T) 8 1 → False
  n59 : edge (M 10 s.T) 5 7 → edge (M 10 s.T) 9 2 → False
  n60 : edge (M 10 s.T) 5 8 → edge (M 10 s.T) 8 1 → False
  n61 : edge (M 10 s.T) 5 8 → edge (M 10 s.T) 9 1 → False
  n62 : edge (M 10 s.T) 5 8 → edge (M 10 s.T) 9 2 → False
  n63 : edge (M 10 s.T) 6 8 → edge (M 10 s.T) 9 2 → False
  n64 : edge (M 10 s.T) 6 9 → edge (M 10 s.T) 9 2 → False
  n65 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 3 5 → edge (M 10 s.T) 6 8 → False
  n66 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 3 5 → edge (M 10 s.T) 7 9 → False
  n67 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 4 6 → edge (M 10 s.T) 7 9 → False
  n68 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 4 6 → edge (M 10 s.T) 7 9 → False
  n69 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 4 6 → edge (M 10 s.T) 8 0 → False
  n70 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 5 7 → edge (M 10 s.T) 8 0 → False
  n71 : edge (M 10 s.T) 2 4 → edge (M 10 s.T) 5 7 → edge (M 10 s.T) 8 0 → False
  n72 : edge (M 10 s.T) 2 4 → edge (M 10 s.T) 5 7 → edge (M 10 s.T) 9 1 → False
  n73 : edge (M 10 s.T) 2 4 → edge (M 10 s.T) 6 8 → edge (M 10 s.T) 9 1 → False
  n74 : edge (M 10 s.T) 3 5 → edge (M 10 s.T) 6 8 → edge (M 10 s.T) 9 1 → False
  n75 : edge (M 10 s.T) 0 2 → edge (M 10 s.T) 2 4 → edge (M 10 s.T) 4 6 → edge (M 10 s.T) 6 8 → edge (M 10 s.T) 8 0 → False
  n76 : edge (M 10 s.T) 1 3 → edge (M 10 s.T) 3 5 → edge (M 10 s.T) 5 7 → edge (M 10 s.T) 7 9 → edge (M 10 s.T) 9 1 → False
theorem cuts10 {t} (s : State 10 t) : Cuts10 s := by
  obtain ⟨x,h⟩ := angles10 s
  constructor
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c3_6 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c4_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c5_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_2 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c3_6 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c4_6 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c4_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c5_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c5_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c6_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c0_3 e0
    have q1 := h.c7_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c4_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c5_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_3 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c4_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c5_7 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c5_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c6_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c7_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c8_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c1_4 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c5_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_4 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c5_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c6_8 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c7_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c8_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c9_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c2_5 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_5 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_5 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_5 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_5 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_6 e0
    have q1 := h.c6_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_6 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_6 e0
    have q1 := h.c7_9 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_6 e0
    have q1 := h.c8_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_6 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_6 e0
    have q1 := h.c9_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c3_6 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_6 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_6 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_6 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_7 e0
    have q1 := h.c7_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_7 e0
    have q1 := h.c8_0 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_7 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_7 e0
    have q1 := h.c9_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c4_7 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c5_7 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c5_7 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c5_8 e0
    have q1 := h.c8_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c5_8 e0
    have q1 := h.c9_1 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c5_8 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c6_8 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1
    have q0 := h.c6_9 e0
    have q1 := h.c9_2 e1
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q1
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1]
  · intro e0 e1 e2
    have q0 := h.c0_2 e0
    have q1 := h.c3_5 e1
    have q2 := h.c6_8 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c0_2 e0
    have q1 := h.c3_5 e1
    have q2 := h.c7_9 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c0_2 e0
    have q1 := h.c4_6 e1
    have q2 := h.c7_9 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c1_3 e0
    have q1 := h.c4_6 e1
    have q2 := h.c7_9 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c1_3 e0
    have q1 := h.c4_6 e1
    have q2 := h.c8_0 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q2
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c1_3 e0
    have q1 := h.c5_7 e1
    have q2 := h.c8_0 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q2
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c2_4 e0
    have q1 := h.c5_7 e1
    have q2 := h.c8_0 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q2
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c2_4 e0
    have q1 := h.c5_7 e1
    have q2 := h.c9_1 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q2
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c2_4 e0
    have q1 := h.c6_8 e1
    have q2 := h.c9_1 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q2
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2
    have q0 := h.c3_5 e0
    have q1 := h.c6_8 e1
    have q2 := h.c9_1 e2
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q2
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2]
  · intro e0 e1 e2 e3 e4
    have q0 := h.c0_2 e0
    have q1 := h.c2_4 e1
    have q2 := h.c4_6 e2
    have q3 := h.c6_8 e3
    have q4 := h.c8_0 e4
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q4
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2,q3,q4]
  · intro e0 e1 e2 e3 e4
    have q0 := h.c1_3 e0
    have q1 := h.c3_5 e1
    have q2 := h.c5_7 e2
    have q3 := h.c7_9 e3
    have q4 := h.c9_1 e4
    have lap := h.lap
    have pos : 0 < unit := by unfold unit; positivity
    rw [show 2*π = 10000000*unit by unfold unit; ring] at lap q4
    linarith only [lap,pos,h.a0,h.b0,h.a1,h.b1,h.a2,h.b2,h.a3,h.b3,h.a4,h.b4,h.a5,h.b5,h.a6,h.b6,h.a7,h.b7,h.a8,h.b8,h.a9,h.b9,q0,q1,q2,q3,q4]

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

theorem kill23594_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 8, 9), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)]) : False :=
  fire d.n23594 (by decide +kernel) m [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 8, 9), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)] (by decide +kernel) j
theorem kill23594_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 8), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)]) : False :=
  fire (flip d.n23594) (by decide +kernel) m [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 8), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)] (by decide +kernel) j
theorem kill23836_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)]) : False :=
  fire d.n23836 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)] (by decide +kernel) j
theorem kill23836_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)]) : False :=
  fire (flip d.n23836) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)] (by decide +kernel) j
theorem kill24815_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 7), (0, 7, 8), (0, 8, 9), (1, 2, 10), (10, 6, 7), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n24815 (by decide +kernel) m [(0, 1, 10), (0, 10, 7), (0, 7, 8), (0, 8, 9), (1, 2, 10), (10, 6, 7), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill24815_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 7, 10), (0, 8, 7), (0, 9, 8), (1, 10, 2), (10, 7, 6), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n24815) (by decide +kernel) m [(0, 10, 1), (0, 7, 10), (0, 8, 7), (0, 9, 8), (1, 10, 2), (10, 7, 6), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill24836_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24836 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24836_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24836) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill24844_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8), (3, 4, 5)]) : False :=
  fire d.n24844 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8), (3, 4, 5)] (by decide +kernel) j
theorem kill24844_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 5, 3), (10, 6, 5), (10, 7, 6), (10, 8, 7), (3, 5, 4)]) : False :=
  fire (flip d.n24844) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 5, 3), (10, 6, 5), (10, 7, 6), (10, 8, 7), (3, 5, 4)] (by decide +kernel) j
theorem kill24851_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 7), (10, 7, 8), (4, 5, 6)]) : False :=
  fire d.n24851 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 7), (10, 7, 8), (4, 5, 6)] (by decide +kernel) j
theorem kill24851_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 7, 6), (10, 8, 7), (4, 6, 5)]) : False :=
  fire (flip d.n24851) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 7, 6), (10, 8, 7), (4, 6, 5)] (by decide +kernel) j
theorem kill24859_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 7), (10, 7, 8), (5, 6, 7)]) : False :=
  fire d.n24859 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 7), (10, 7, 8), (5, 6, 7)] (by decide +kernel) j
theorem kill24859_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 7, 5), (10, 8, 7), (5, 7, 6)]) : False :=
  fire (flip d.n24859) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 7, 5), (10, 8, 7), (5, 7, 6)] (by decide +kernel) j
theorem kill24921_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 8), (4, 5, 10), (10, 7, 8), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24921 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 8), (4, 5, 10), (10, 7, 8), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24921_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 10), (4, 10, 5), (10, 8, 7), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24921) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 10), (4, 10, 5), (10, 8, 7), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill24933_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 6, 9), (10, 2, 3), (10, 3, 4), (10, 4, 6), (9, 6, 7), (9, 7, 8), (4, 5, 6)]) : False :=
  fire d.n24933 (by decide +kernel) m [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 6, 9), (10, 2, 3), (10, 3, 4), (10, 4, 6), (9, 6, 7), (9, 7, 8), (4, 5, 6)] (by decide +kernel) j
theorem kill24933_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 6), (10, 3, 2), (10, 4, 3), (10, 6, 4), (9, 7, 6), (9, 8, 7), (4, 6, 5)]) : False :=
  fire (flip d.n24933) (by decide +kernel) m [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 6), (10, 3, 2), (10, 4, 3), (10, 6, 4), (9, 7, 6), (9, 8, 7), (4, 6, 5)] (by decide +kernel) j
theorem kill25111_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n25111 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill25111_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n25111) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill25163_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 6), (10, 6, 7), (4, 5, 6)]) : False :=
  fire d.n25163 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 6), (10, 6, 7), (4, 5, 6)] (by decide +kernel) j
theorem kill25163_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 6, 4), (10, 7, 6), (4, 6, 5)]) : False :=
  fire (flip d.n25163) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 6, 4), (10, 7, 6), (4, 6, 5)] (by decide +kernel) j
theorem kill25170_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 9), (1, 3, 10), (1, 2, 3), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 8), (4, 5, 6), (6, 7, 8)]) : False :=
  fire d.n25170 (by decide +kernel) m [(0, 1, 10), (0, 10, 9), (1, 3, 10), (1, 2, 3), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 8), (4, 5, 6), (6, 7, 8)] (by decide +kernel) j
theorem kill25170_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 9, 10), (1, 10, 3), (1, 3, 2), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 8, 6), (4, 6, 5), (6, 8, 7)]) : False :=
  fire (flip d.n25170) (by decide +kernel) m [(0, 10, 1), (0, 9, 10), (1, 10, 3), (1, 3, 2), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 8, 6), (4, 6, 5), (6, 8, 7)] (by decide +kernel) j
theorem kill26042_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 7), (9, 7, 8), (4, 5, 10), (10, 6, 7), (10, 5, 6)]) : False :=
  fire d.n26042 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 7), (9, 7, 8), (4, 5, 10), (10, 6, 7), (10, 5, 6)] (by decide +kernel) j
theorem kill26042_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 7, 10), (9, 8, 7), (4, 10, 5), (10, 7, 6), (10, 6, 5)]) : False :=
  fire (flip d.n26042) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 7, 10), (9, 8, 7), (4, 10, 5), (10, 7, 6), (10, 6, 5)] (by decide +kernel) j
theorem kill28306_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 6, 8), (10, 4, 5), (10, 5, 6), (8, 6, 7)]) : False :=
  fire d.n28306 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 6, 8), (10, 4, 5), (10, 5, 6), (8, 6, 7)] (by decide +kernel) j
theorem kill28306_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 6), (10, 5, 4), (10, 6, 5), (8, 7, 6)]) : False :=
  fire (flip d.n28306) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 6), (10, 5, 4), (10, 6, 5), (8, 7, 6)] (by decide +kernel) j
theorem kill28350_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 5), (10, 5, 7), (3, 4, 5), (5, 6, 7)]) : False :=
  fire d.n28350 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 5), (10, 5, 7), (3, 4, 5), (5, 6, 7)] (by decide +kernel) j
theorem kill28350_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 5, 3), (10, 7, 5), (3, 5, 4), (5, 7, 6)]) : False :=
  fire (flip d.n28350) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 5, 3), (10, 7, 5), (3, 5, 4), (5, 7, 6)] (by decide +kernel) j
theorem motion10_282458553905 : Motion 10 false (Cert.unpack 11 282458553905) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_262227362705 : Motion 10 true (Cert.unpack 11 262227362705) :=
  ⟨(Cert.perm 11 262227362705 262227362705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_261472819455 : Motion 10 false (Cert.unpack 11 261472819455) :=
  ⟨(Cert.perm 11 279864811455 261472819455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_264821105055 : Motion 10 true (Cert.unpack 11 264821105055) :=
  ⟨(Cert.perm 11 264821105055 264821105055 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_261922973105 : Motion 10 false (Cert.unpack 11 261922973105) :=
  ⟨(Cert.perm 11 277271069105 261922973105 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_264321843855 : Motion 10 false (Cert.unpack 11 264321843855) :=
  ⟨(Cert.perm 11 274677327855 264321843855 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_266897870705 : Motion 10 false (Cert.unpack 11 266897870705) :=
  ⟨(Cert.perm 11 272083598705 266897870705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_269490002655 : Motion 10 false (Cert.unpack 11 269490002655) :=
  ⟨(Cert.perm 11 269490002655 269490002655 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_272083598705 : Motion 10 false (Cert.unpack 11 272083598705) :=
  ⟨(Cert.perm 11 266897870705 272083598705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_274677327855 : Motion 10 false (Cert.unpack 11 274677327855) :=
  ⟨(Cert.perm 11 264321843855 274677327855 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_267414846305 : Motion 10 true (Cert.unpack 11 267414846305) :=
  ⟨(Cert.perm 11 267414846305 267414846305 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_270008575455 : Motion 10 true (Cert.unpack 11 270008575455) :=
  ⟨(Cert.perm 11 270008575455 270008575455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_272602171505 : Motion 10 true (Cert.unpack 11 272602171505) :=
  ⟨(Cert.perm 11 272602171505 272602171505 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_275194303455 : Motion 10 true (Cert.unpack 11 275194303455) :=
  ⟨(Cert.perm 11 275194303455 275194303455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_277770330305 : Motion 10 true (Cert.unpack 11 277770330305) :=
  ⟨(Cert.perm 11 277770330305 277770330305 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_280169201055 : Motion 10 true (Cert.unpack 11 280169201055) :=
  ⟨(Cert.perm 11 280169201055 280169201055 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_277271069105 : Motion 10 false (Cert.unpack 11 277271069105) :=
  ⟨(Cert.perm 11 261922973105 277271069105 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_280619354705 : Motion 10 true (Cert.unpack 11 280619354705) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_279864811455 : Motion 10 false (Cert.unpack 11 279864811455) :=
  ⟨(Cert.perm 11 261472819455 279864811455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_259633620255 : Motion 10 true (Cert.unpack 11 259633620255) :=
  ⟨(Cert.perm 11 259633620255 259633620255 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩

end DiskCover.Plantri.FixedRim.Eleven
