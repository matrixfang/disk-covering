import DiskCovering.N11.Classification.State
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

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
#print axioms cuts10
end DiskCover.Plantri.FixedRim.Eleven
