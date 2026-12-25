import DiskCovering.N11.Lower.Tables.EZ00
import DiskCovering.N11.Lower.Tables.EZ01
import DiskCovering.N11.Lower.Tables.EZ02
import DiskCovering.N11.Lower.Tables.EZ03
import DiskCovering.N11.Lower.Tables.EZ04
import DiskCovering.N11.Lower.Tables.EZ05
import DiskCovering.N11.Lower.Tables.EZ06
import DiskCovering.N11.Lower.Tables.EZ07
import DiskCovering.N11.Lower.Tables.EZ08
import DiskCovering.N11.Lower.Tables.EZ09
import DiskCovering.N11.Lower.Tables.EZ10
import DiskCovering.N11.Lower.Tables.EZ11
import DiskCovering.N11.Lower.Tables.EZ12
import DiskCovering.N11.Lower.Tables.EZ13
import DiskCovering.N11.Lower.Tables.EZ14
import DiskCovering.N11.Lower.Tables.EZ15
import DiskCovering.N11.Lower.Tables.EZ16
import DiskCovering.N11.Lower.Tables.EZ17
import DiskCovering.N11.Lower.Tables.EZ18
import DiskCovering.N11.Lower.Tables.EZ19
import DiskCovering.N11.Lower.Tables.EZ20
import DiskCovering.N11.Lower.Tables.EZ21
import DiskCovering.N11.Lower.Tables.EZ22
import DiskCovering.N11.Lower.Tables.EZ23
import DiskCovering.N11.Lower.Tables.EZ24
import DiskCovering.N11.Lower.Tables.EZ25
import DiskCovering.N11.Lower.Tables.EZ26
import DiskCovering.N11.Lower.Tables.EZ27
import DiskCovering.N11.Lower.Tables.EZ28
import DiskCovering.N11.Lower.Tables.EZ29
import DiskCovering.N11.Lower.Tables.EZ30
import DiskCovering.N11.Lower.Tables.EZ31
import DiskCovering.N11.Lower.Tables.EZ32
import DiskCovering.N11.Lower.Tables.EZ33
import DiskCovering.N11.Lower.Tables.EZ34
import DiskCovering.N11.Lower.Tables.EZ35
import DiskCovering.N11.Lower.Tables.EZ36
import DiskCovering.N11.Lower.Tables.EZ37
import DiskCovering.N11.Lower.Tables.EZ38
import DiskCovering.N11.Lower.Tables.EZ39
import DiskCovering.N11.Lower.Tables.EZ40
import DiskCovering.N11.Lower.Tables.EZ41
import DiskCovering.N11.Lower.Tables.EZ42
import DiskCovering.N11.Lower.Tables.EZ43
import DiskCovering.N11.Lower.Tables.EZ44
import DiskCovering.N11.Lower.Tables.EZ45
import DiskCovering.N11.Lower.Tables.EZ46
import DiskCovering.N11.Lower.Tables.EZ47
import DiskCovering.N11.Lower.Tables.EZ48
import DiskCovering.N11.Lower.Tables.EZ49
import DiskCovering.N11.Lower.Tables.EZ50
import DiskCovering.N11.Classification.Target
import Mathlib.Tactic.FinCases
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

private theorem forkAt {a b : ℝ} {p : Prop} (k m : ℤ) (e : -k = m) (l : B a b k → p) (r : B b a m → p) : p := fork k l (e.symm ▸ r)
theorem localized {z s} (strict : s < cap11) (w : Witness targetRow z s) :
    ∃ (t : ℕ → ℝ) (p : ℕ → P), Zone t ∧ ∀ i : Fin 51, d (src t p i) (z (dst i)) ≤ s := by
  have lt := strict.trans_le cap_le_limit
  let v : ℕ → Fin 11 := fun i => ([0, 1, 4, 5, 8, 9, 10, 7, 3, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 4) ≤ s at L2
  change d (pt (t 3)) (z 4) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 5) ≤ s at L3
  change d (pt (t 4)) (z 5) ≤ s at R3
  obtain ⟨A4,O4,L4,R4⟩ := parts 4 (by decide)
  change d (pt (t 4)) (z 8) ≤ s at L4
  change d (pt (t 5)) (z 8) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 9) ≤ s at L5
  change d (pt (t 6)) (z 9) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 10) ≤ s at L6
  change d (pt (t 7)) (z 10) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 7) ≤ s at L7
  change d (pt (t 8)) (z 7) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 3) ≤ s at L8
  change d (pt (t 9)) (z 3) ≤ s at R8
  have a0 : B (t 0) (t 1) (1240761) := by unfold B unit; unfold unit at A0; push_cast; linarith only [lap,A0,O0]
  have b0 : B (t 1) (t 0) (0) := by unfold B unit; unfold unit at A0; push_cast; linarith only [lap,A0,O0]
  have a1 : B (t 1) (t 2) (1240761) := by unfold B unit; unfold unit at A1; push_cast; linarith only [lap,A1,O1]
  have b1 : B (t 2) (t 1) (0) := by unfold B unit; unfold unit at A1; push_cast; linarith only [lap,A1,O1]
  have a2 : B (t 2) (t 3) (1240761) := by unfold B unit; unfold unit at A2; push_cast; linarith only [lap,A2,O2]
  have b2 : B (t 3) (t 2) (0) := by unfold B unit; unfold unit at A2; push_cast; linarith only [lap,A2,O2]
  have a3 : B (t 3) (t 4) (1240761) := by unfold B unit; unfold unit at A3; push_cast; linarith only [lap,A3,O3]
  have b3 : B (t 4) (t 3) (0) := by unfold B unit; unfold unit at A3; push_cast; linarith only [lap,A3,O3]
  have a4 : B (t 4) (t 5) (1240761) := by unfold B unit; unfold unit at A4; push_cast; linarith only [lap,A4,O4]
  have b4 : B (t 5) (t 4) (0) := by unfold B unit; unfold unit at A4; push_cast; linarith only [lap,A4,O4]
  have a5 : B (t 5) (t 6) (1240761) := by unfold B unit; unfold unit at A5; push_cast; linarith only [lap,A5,O5]
  have b5 : B (t 6) (t 5) (0) := by unfold B unit; unfold unit at A5; push_cast; linarith only [lap,A5,O5]
  have a6 : B (t 6) (t 7) (1240761) := by unfold B unit; unfold unit at A6; push_cast; linarith only [lap,A6,O6]
  have b6 : B (t 7) (t 6) (0) := by unfold B unit; unfold unit at A6; push_cast; linarith only [lap,A6,O6]
  have a7 : B (t 7) (t 8) (1240761) := by unfold B unit; unfold unit at A7; push_cast; linarith only [lap,A7,O7]
  have b7 : B (t 8) (t 7) (0) := by unfold B unit; unfold unit at A7; push_cast; linarith only [lap,A7,O7]
  have a8 : B (t 8) (t 0) (-8759239) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have b8 : B (t 0) (t 8) (10000000) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (1, 4, 2) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 6, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 4, 5) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (5, 8, 6) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (6, 10, 7) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (6, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (6, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  refine ⟨t,p,?_,?_⟩
  · exact forkAt (p:=Zone t) (a:=t 0) (b:=t 5) (5620380) (-5620380) (by decide +kernel) (fun h0 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 4) (4379619) (-4379619) (by decide +kernel) (fun h1 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 8) (9050951) (-9050951) (by decide +kernel) (fun h2 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 7) (7810190) (-7810190) (by decide +kernel) (fun h3 =>
      False.elim (zoneLeaf_0 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-73912) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) a7) a8) a0 (joinAt (-1314673) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) a8) (joinAt (2481522) a0 a1) (joinAt (-2555434) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) (joinAt (-3796195) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8) h1 (joinAt (-5036956) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) h0 (joinAt (-6277717) (joinAt (2481522) a6 a7) a8) (joinAt (6861141) h0 a5) (joinAt (-7518478) a7 a8) h3 a8 h2)) (fun h3 =>
      False.elim (zoneLeaf_1 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-365624) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) h3) a0 (joinAt (-1606385) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) h3) (joinAt (2481522) a0 a1) (joinAt (-2847146) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) h3) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) (joinAt (-4087907) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) h3) h1 (joinAt (-5328668) (joinAt (2481522) a5 a6) h3) h0 (joinAt (-6569429) a6 h3) (joinAt (6861141) h0 a5) h3 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2))) (fun h2 =>
      False.elim (zoneLeaf_2 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-365624) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) a7) h2) a0 (joinAt (-1606385) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) h2) (joinAt (2481522) a0 a1) (joinAt (-2847146) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) h2) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) (joinAt (-4087907) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) h2) h1 (joinAt (-5328668) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) h2) h0 (joinAt (-6569429) (joinAt (2481522) a6 a7) h2) (joinAt (6861141) h0 a5) (joinAt (-7810190) a7 h2) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 (joinAt (9342663) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a7)))) (fun h1 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 8) (9050951) (-9050951) (by decide +kernel) (fun h2 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 7) (7810190) (-7810190) (by decide +kernel) (fun h3 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 5) (5328668) (-5328668) (by decide +kernel) (fun h4 =>
      False.elim (zoneLeaf_3 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-657336) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) h1) a0 (joinAt (-1898097) (joinAt (2481522) a2 a3) h1) (joinAt (2481522) a0 a1) (joinAt (-3138858) a3 h1) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) (joinAt (-5036956) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) h4 (joinAt (-6277717) (joinAt (2481522) a6 a7) a8) (joinAt (6569429) h4 a5) (joinAt (-7518478) a7 a8) h3 a8 h2)) (fun h4 =>
      False.elim (zoneLeaf_4 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-657336) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) h1) a0 (joinAt (-1898097) (joinAt (2481522) a2 a3) h1) (joinAt (2481522) a0 a1) (joinAt (-3138858) a3 h1) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) h4 h0 (joinAt (-6277717) (joinAt (2481522) a6 a7) a8) (joinAt (6861141) h0 a5) (joinAt (-7518478) a7 a8) h3 a8 h2))) (fun h3 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 4) (4671331) (-4671331) (by decide +kernel) (fun h4 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3430570) (-3430570) (by decide +kernel) (fun h5 =>
      False.elim (zoneLeaf_5 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-657336) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) h1) a0 (joinAt (-1898097) (joinAt (2481522) a2 a3) h1) (joinAt (2481522) a0 a1) (joinAt (-3138858) a3 h1) h5 h1 h4 (joinAt (-5328668) (joinAt (2481522) a5 a6) h3) h0 (joinAt (-6569429) a6 h3) (joinAt (6861141) h0 a5) h3 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2)) (fun h5 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 4) (4525475) (-4525475) (by decide +kernel) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 7) (7956046) (-7956046) (by decide +kernel) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_6 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h5) a0 (joinAt (-2189809) a2 h5) (joinAt (2481522) a0 a1) h5 h8 h1 h6 (joinAt (-5328668) (joinAt (2481522) a5 a6) h3) h0 (joinAt (-6569429) a6 h3) (joinAt (6861141) h0 a5) h3 h7 a8 h2)) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 6) (6715285) (-6715285) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_7 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h8) a0 (joinAt (-2335665) a2 h8) (joinAt (2481522) a0 a1) h8 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5328668) (joinAt (2481522) a5 a6) h3) h0 (joinAt (-6569429) a6 h3) h9 h3 h7 a8 h2)) (fun h9 =>
      False.elim (zoneLeaf_8 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h8) a0 (joinAt (-2335665) a2 h8) (joinAt (2481522) a0 a1) h8 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5474524) a5 h9) h0 h9 (joinAt (6861141) h0 a5) h3 h7 a8 h2)))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_9 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h5) a0 (joinAt (-2189809) a2 h5) (joinAt (2481522) a0 a1) h5 h8 h1 h6 (joinAt (-5474524) (joinAt (2481522) a5 a6) h7) h0 (joinAt (-6715285) a6 h7) (joinAt (6861141) h0 a5) h7 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2)) (fun h8 =>
      False.elim (zoneLeaf_10 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h8) a0 (joinAt (-2335665) a2 h8) (joinAt (2481522) a0 a1) h8 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5474524) (joinAt (2481522) a5 a6) h7) h0 (joinAt (-6715285) a6 h7) (joinAt (6861141) h0 a5) h7 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2)))) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 7) (7956046) (-7956046) (by decide +kernel) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_11 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h5) a0 (joinAt (-2189809) a2 h5) (joinAt (2481522) a0 a1) h5 h8 h6 h4 (joinAt (-5328668) (joinAt (2481522) a5 a6) h3) h0 (joinAt (-6569429) a6 h3) (joinAt (6861141) h0 a5) h3 h7 a8 h2)) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 6) (6715285) (-6715285) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_12 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h8) a0 (joinAt (-2335665) a2 h8) (joinAt (2481522) a0 a1) h8 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h4 (joinAt (-5328668) (joinAt (2481522) a5 a6) h3) h0 (joinAt (-6569429) a6 h3) h9 h3 h7 a8 h2)) (fun h9 =>
      False.elim (zoneLeaf_13 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h8) a0 (joinAt (-2335665) a2 h8) (joinAt (2481522) a0 a1) h8 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h4 (joinAt (-5474524) a5 h9) h0 h9 (joinAt (6861141) h0 a5) h3 h7 a8 h2)))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_14 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h5) a0 (joinAt (-2189809) a2 h5) (joinAt (2481522) a0 a1) h5 h8 h6 h4 (joinAt (-5474524) (joinAt (2481522) a5 a6) h7) h0 (joinAt (-6715285) a6 h7) (joinAt (6861141) h0 a5) h7 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2)) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3649354) (-3649354) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_15 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h8) a0 (joinAt (-2335665) a2 h8) (joinAt (2481522) a0 a1) h8 h9 h6 h4 (joinAt (-5474524) (joinAt (2481522) a5 a6) h7) h0 (joinAt (-6715285) a6 h7) (joinAt (6861141) h0 a5) h7 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2)) (fun h9 =>
      False.elim (zoneLeaf_16 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h4 (joinAt (-5474524) (joinAt (2481522) a5 a6) h7) h0 (joinAt (-6715285) a6 h7) (joinAt (6861141) h0 a5) h7 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2))))))) (fun h4 =>
      False.elim (zoneLeaf_17 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) h4) a0 (joinAt (-2189809) (joinAt (2481522) a2 a3) h4) (joinAt (2481522) a0 a1) (joinAt (-3430570) a3 h4) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h4 (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) (joinAt (-5328668) (joinAt (2481522) a5 a6) h3) h0 (joinAt (-6569429) a6 h3) (joinAt (6861141) h0 a5) h3 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a8 h2)))) (fun h2 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 4) (4671331) (-4671331) (by decide +kernel) (fun h3 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3430570) (-3430570) (by decide +kernel) (fun h4 =>
      False.elim (zoneLeaf_18 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-657336) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) h1) a0 (joinAt (-1898097) (joinAt (2481522) a2 a3) h1) (joinAt (2481522) a0 a1) (joinAt (-3138858) a3 h1) h4 h1 h3 (joinAt (-5328668) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) h2) h0 (joinAt (-6569429) (joinAt (2481522) a6 a7) h2) (joinAt (6861141) h0 a5) (joinAt (-7810190) a7 h2) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 (joinAt (9342663) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a7))) (fun h4 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 7) (7956046) (-7956046) (by decide +kernel) (fun h5 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 4) (4525475) (-4525475) (by decide +kernel) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_19 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h4) a0 (joinAt (-2189809) a2 h4) (joinAt (2481522) a0 a1) h4 h7 h1 h6 (joinAt (-5328668) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) h2) h0 (joinAt (-6569429) (joinAt (2481522) a6 a7) h2) (joinAt (6861141) h0 a5) (joinAt (-7810190) a7 h2) h5 h2 (joinAt (9196807) h5 a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 6) (6715285) (-6715285) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_20 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5328668) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) h2) h0 (joinAt (-6569429) (joinAt (2481522) a6 a7) h2) h8 (joinAt (-7810190) a7 h2) h5 h2 (joinAt (9196807) h5 a7))) (fun h8 =>
      False.elim (zoneLeaf_21 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5474524) a5 h8) h0 h8 (joinAt (6861141) h0 a5) (joinAt (-7810190) a7 h2) h5 h2 (joinAt (9196807) h5 a7))))) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_22 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h4) a0 (joinAt (-2189809) a2 h4) (joinAt (2481522) a0 a1) h4 h7 h6 h3 (joinAt (-5328668) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) h2) h0 (joinAt (-6569429) (joinAt (2481522) a6 a7) h2) (joinAt (6861141) h0 a5) (joinAt (-7810190) a7 h2) h5 h2 (joinAt (9196807) h5 a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 6) (6715285) (-6715285) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_23 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h3 (joinAt (-5328668) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) h2) h0 (joinAt (-6569429) (joinAt (2481522) a6 a7) h2) h8 (joinAt (-7810190) a7 h2) h5 h2 (joinAt (9196807) h5 a7))) (fun h8 =>
      False.elim (zoneLeaf_24 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h3 (joinAt (-5474524) a5 h8) h0 h8 (joinAt (6861141) h0 a5) (joinAt (-7810190) a7 h2) h5 h2 (joinAt (9196807) h5 a7)))))) (fun h5 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 4) (4525475) (-4525475) (by decide +kernel) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_25 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h4) a0 (joinAt (-2189809) a2 h4) (joinAt (2481522) a0 a1) h4 h7 h1 h6 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 (joinAt (9342663) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 8) (9196807) (-9196807) (by decide +kernel) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3649354) (-3649354) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_26 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 h9 h1 h6 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 h8)) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 8) (9123879) (-9123879) (by decide +kernel) (fun h10 =>
      False.elim (zoneLeaf_27 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 h10)) (fun h10 =>
      False.elim (zoneLeaf_28 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h10 h8)))) (fun h8 =>
      False.elim (zoneLeaf_29 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h1 h6 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h8 (joinAt (9342663) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a7))))) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3576426) (-3576426) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_30 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (2481522) a1 a2) h4) a0 (joinAt (-2189809) a2 h4) (joinAt (2481522) a0 a1) h4 h7 h6 h3 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 (joinAt (9342663) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 8) (9196807) (-9196807) (by decide +kernel) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3649354) (-3649354) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_31 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 h9 h6 h3 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 h8)) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 8) (9123879) (-9123879) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 7) (8028974) (-8028974) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 6) (6788213) (-6788213) (by decide +kernel) (fun h12 =>
      False.elim (zoneLeaf_32 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h3 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) h12 h5 h11 h2 h10)) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 4) (4598403) (-4598403) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 3) (3685818) (-3685818) (by decide +kernel) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 0) (b:=t 8) (9087415) (-9087415) (by decide +kernel) (fun h15 =>
      False.elim (zoneLeaf_33 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 h14 h6 h13 (joinAt (-5547452) a5 h12) h0 h12 (joinAt (6861141) h0 a5) h5 h11 h2 h15)) (fun h15 =>
      False.elim (zoneLeaf_34 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 h14 h6 h13 (joinAt (-5547452) a5 h12) h0 h12 (joinAt (6861141) h0 a5) h5 h11 h15 h10))) (fun h14 =>
      False.elim (zoneLeaf_35 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1204296) (joinAt (2481522) a1 a2) h14) a0 (joinAt (-2445057) a2 h14) (joinAt (2481522) a0 a1) h14 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h13 (joinAt (-5547452) a5 h12) h0 h12 (joinAt (6861141) h0 a5) h5 h11 h2 h10))) (fun h13 =>
      False.elim (zoneLeaf_36 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h13 h3 (joinAt (-5547452) a5 h12) h0 h12 (joinAt (6861141) h0 a5) h5 h11 h2 h10)))) (fun h11 =>
      False.elim (zoneLeaf_37 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h3 (joinAt (-5547452) (joinAt (2481522) a5 a6) h11) h0 (joinAt (-6788213) a6 h11) (joinAt (6861141) h0 a5) h11 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 h10))) (fun h10 =>
      False.elim (zoneLeaf_38 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1167832) (joinAt (2481522) a1 a2) h9) a0 (joinAt (-2408593) a2 h9) (joinAt (2481522) a0 a1) h9 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h3 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h10 h8)))) (fun h8 =>
      False.elim (zoneLeaf_39 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1094904) (joinAt (2481522) a1 a2) h7) a0 (joinAt (-2335665) a2 h7) (joinAt (2481522) a0 a1) h7 (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6 h3 (joinAt (-5474524) (joinAt (2481522) a5 a6) h5) h0 (joinAt (-6715285) a6 h5) (joinAt (6861141) h0 a5) h5 (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h8 (joinAt (9342663) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a7)))))))) (fun h3 =>
      False.elim (zoneLeaf_40 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-949048) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) h3) a0 (joinAt (-2189809) (joinAt (2481522) a2 a3) h3) (joinAt (2481522) a0 a1) (joinAt (-3430570) a3 h3) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h3 (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) (joinAt (-5328668) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) h2) h0 (joinAt (-6569429) (joinAt (2481522) a6 a7) h2) (joinAt (6861141) h0 a5) (joinAt (-7810190) a7 h2) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) h2 (joinAt (9342663) (joinAt (8101902) (joinAt (6861141) h0 a5) a6) a7)))))) (fun h0 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3138858) (-3138858) (by decide +kernel) (fun h1 =>
      False.elim (zoneLeaf_41 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (9342663) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) a4) h1) a8 (joinAt (8101902) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) h1) (joinAt (-7518478) a8 a0) (joinAt (6861141) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) h1) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) (joinAt (5620380) (joinAt (2481522) a3 a4) h1) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) (joinAt (4379619) a4 h1) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) h1 (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4) (joinAt (2481522) a6 a7) (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4) a5) a7 (joinAt (-73912) (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4) a5) a6) (Grid.zero (t 8)) (Grid.zero (t 8)))) (fun h1 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2189810) (2189810) (by decide +kernel) (fun h2 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5912093) (5912093) (by decide +kernel) (fun h3 =>
      False.elim (zoneLeaf_42 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) a4) h3 (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) (joinAt (-4671332) h3 a0) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-3430571) (joinAt (-4671332) h3 a0) a1) (joinAt (2481522) a3 a4) h2 a4 (joinAt (-949049) h2 a3) (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-657336) (joinAt (2481522) a6 a7) h1) a5 (joinAt (-1898097) a7 h1) (joinAt (2481522) a5 a6) h1 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))) (fun h3 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3430570) (-3430570) (by decide +kernel) (fun h4 =>
      False.elim (zoneLeaf_43 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h3 h0 (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) (joinAt (-4379619) h0 a0) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) (joinAt (2481522) a3 a4) h2 a4 (joinAt (-949049) h2 a3) (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-657336) (joinAt (2481522) a6 a7) h1) a5 (joinAt (-1898097) a7 h1) (joinAt (2481522) a5 a6) h1 h4)) (fun h4 =>
      False.elim (zoneLeaf_44 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h3 h0 (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) (joinAt (-4379619) h0 a0) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) (joinAt (2481522) a3 a4) h2 a4 (joinAt (-949049) h2 a3) (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h4) a5 (joinAt (-2189809) a7 h4) (joinAt (2481522) a5 a6) h4 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))))) (fun h2 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3430570) (-3430570) (by decide +kernel) (fun h3 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-949049) (949049) (by decide +kernel) (fun h4 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2189809) (-2189809) (by decide +kernel) (fun h5 =>
      False.elim (zoneLeaf_45 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5912093) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h2) h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-657336) (joinAt (2481522) a6 a7) h1) a5 (joinAt (-1898097) a7 h1) h5 h1 h3)) (fun h5 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2043954) (2043954) (by decide +kernel) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1094905) (1094905) (by decide +kernel) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5766237) (5766237) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_46 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5912093) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h2) h8 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4525476) h8 a0) (joinAt (3430571) a2 h2) (joinAt (-3284715) (joinAt (-4525476) h8 a0) a1) h2 h6 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 (joinAt (2481522) a5 a6) h1 h3)) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3284715) (3284715) (by decide +kernel) (fun h10 =>
      False.elim (zoneLeaf_47 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) h10 h2 h6 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h9 h1 h3)) (fun h10 =>
      False.elim (zoneLeaf_48 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4525476) a1 h10) (joinAt (-4379619) h0 a0) h10 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h6 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h9 h1 h3))) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3284715) (3284715) (by decide +kernel) (fun h10 =>
      False.elim (zoneLeaf_49 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) h10 h2 h6 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h9) a5 h9 (joinAt (2481522) a5 a6) h1 h3)) (fun h10 =>
      False.elim (zoneLeaf_50 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4525476) a1 h10) (joinAt (-4379619) h0 a0) h10 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h6 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h9) a5 h9 (joinAt (2481522) a5 a6) h1 h3))))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5766237) (5766237) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_51 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5912093) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h2) h8 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4525476) h8 a0) (joinAt (3430571) a2 h2) (joinAt (-3284715) (joinAt (-4525476) h8 a0) a1) h2 h6 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 (joinAt (2481522) a5 a6) h1 h3)) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3284715) (3284715) (by decide +kernel) (fun h10 =>
      False.elim (zoneLeaf_52 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) h10 h2 h6 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h9 h1 h3)) (fun h10 =>
      False.elim (zoneLeaf_53 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4525476) a1 h10) (joinAt (-4379619) h0 a0) h10 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h6 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h9 h1 h3))) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3284715) (3284715) (by decide +kernel) (fun h10 =>
      False.elim (zoneLeaf_54 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) h10 h2 h6 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h9) a5 h9 (joinAt (2481522) a5 a6) h1 h3)) (fun h10 =>
      False.elim (zoneLeaf_55 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h8 h0 (joinAt (4525476) a1 h10) (joinAt (-4379619) h0 a0) h10 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h6 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h9) a5 h9 (joinAt (2481522) a5 a6) h1 h3)))))) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1094905) (1094905) (by decide +kernel) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3284714) (-3284714) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_56 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6) h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h8 h1 h9)) (fun h9 =>
      False.elim (zoneLeaf_57 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6) h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h8 h9 h3))) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5693309) (5693309) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_58 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6) h9 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) (joinAt (-4452548) h9 a0) (joinAt (3284715) a2 h6) (joinAt (-3211787) (joinAt (-4452548) h9 a0) a1) h6 (joinAt (-1971026) (joinAt (-3211787) (joinAt (-4452548) h9 a0) a1) a2) a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h1 h3)) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1971026) (1971026) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3211787) (3211787) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4452548) (4452548) (by decide +kernel) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h14 =>
      False.elim (zoneLeaf_59 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) h12 (joinAt (3284715) a2 h6) h11 h6 h10 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) h14 h8 h13 h1 h3)) (fun h14 =>
      False.elim (zoneLeaf_60 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) h12 (joinAt (3284715) a2 h6) h11 h6 h10 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h8 h13 h1 h3))) (fun h13 =>
      False.elim (zoneLeaf_61 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) h12 (joinAt (3284715) a2 h6) h11 h6 h10 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h13) a5 h13 (joinAt (2481522) a5 a6) h1 h3))) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h13 =>
      False.elim (zoneLeaf_62 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) h11 h6 h10 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 h13 h1 h3)) (fun h13 =>
      False.elim (zoneLeaf_63 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) h11 h6 h10 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h13) a5 h13 (joinAt (2481522) a5 a6) h1 h3)))) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h12 =>
      False.elim (zoneLeaf_64 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4452548) a1 h11) (joinAt (-4379619) h0 a0) h11 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 h10 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 h12 h1 h3)) (fun h12 =>
      False.elim (zoneLeaf_65 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4452548) a1 h11) (joinAt (-4379619) h0 a0) h11 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 h10 a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h12) a5 h12 (joinAt (2481522) a5 a6) h1 h3)))) (fun h10 =>
      False.elim (zoneLeaf_66 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h10) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h10) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h10 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h7 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h1 h3))))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3284714) (-3284714) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_67 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6) h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h8 h1 h9)) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1971026) (1971026) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5693309) (5693309) (by decide +kernel) (fun h11 =>
      False.elim (zoneLeaf_68 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6) h11 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) (joinAt (-4452548) h11 a0) (joinAt (3284715) a2 h6) (joinAt (-3211787) (joinAt (-4452548) h11 a0) a1) h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h8 h9 h3)) (fun h11 =>
      False.elim (zoneLeaf_69 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h11 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h8 h9 h3))) (fun h10 =>
      False.elim (zoneLeaf_70 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h10) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h10) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h10) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h10 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) a6 h5) a5 h5 h8 h9 h3)))) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5693309) (5693309) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_71 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h6) h9 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) (joinAt (-4452548) h9 a0) (joinAt (3284715) a2 h6) (joinAt (-3211787) (joinAt (-4452548) h9 a0) a1) h6 (joinAt (-1971026) (joinAt (-3211787) (joinAt (-4452548) h9 a0) a1) a2) h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h1 h3)) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1971026) (1971026) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3211787) (3211787) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4452548) (4452548) (by decide +kernel) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h13 =>
      False.elim (zoneLeaf_72 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) h12 (joinAt (3284715) a2 h6) h11 h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) h13 h8 (joinAt (2408593) h13 a6) h1 h3)) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h15 =>
      False.elim (zoneLeaf_73 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) h12 (joinAt (3284715) a2 h6) h11 h6 h10 h7 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h13 a5 h8 h14 h1 h3)) (fun h15 =>
      False.elim (zoneLeaf_74 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) h12 (joinAt (3284715) a2 h6) h11 h6 h10 h15 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h13 a5 h8 h14 h1 h3))) (fun h14 =>
      False.elim (zoneLeaf_75 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h6) h12 (joinAt (3284715) a2 h6) h11 h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h13 a5 h14 (joinAt (2481522) a5 a6) h1 h3)))) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h13 =>
      False.elim (zoneLeaf_76 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) h11 h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) h13 h8 (joinAt (2408593) h13 a6) h1 h3)) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h15 =>
      False.elim (zoneLeaf_77 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) h11 h6 h10 h7 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h13 a5 h8 h14 h1 h3)) (fun h15 =>
      False.elim (zoneLeaf_78 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (4744260) h9 h4) (joinAt (-4598403) h15 h0) (joinAt (3503499) h12 h4) (joinAt (-3357642) h15 (joinAt (-4379619) h0 a0)) (joinAt (2335666) (joinAt (3284715) a2 h6) h4) (joinAt (-2189810) h15 h11) (joinAt (1094905) h6 h4) (joinAt (-949049) h15 h10) (Grid.zero (t 4)) (Grid.zero (t 4)) h4 h15 (joinAt (-2116881) h13 h4) (joinAt (2262738) h15 a5) (joinAt (-3284714) h8 h4) (joinAt (3430570) h15 h14) (joinAt (-4087907) h1 h4) (joinAt (4452547) h15 h3)))) (fun h14 =>
      False.elim (zoneLeaf_79 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h6) h11 h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h13 a5 h14 (joinAt (2481522) a5 a6) h1 h3))))) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h12 =>
      False.elim (zoneLeaf_80 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4452548) a1 h11) (joinAt (-4379619) h0 a0) h11 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) h12 h8 (joinAt (2408593) h12 a6) h1 h3)) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h15 =>
      False.elim (zoneLeaf_81 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h15 (joinAt (4452548) a1 h11) (joinAt (-4416084) h15 a0) h11 (joinAt (-3175323) (joinAt (-4416084) h15 a0) a1) h6 h10 h7 h14 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h8 h13 h1 h3)) (fun h15 =>
      False.elim (zoneLeaf_82 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h15 h0 (joinAt (4452548) a1 h11) (joinAt (-4379619) h0 a0) h11 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 h10 h7 h14 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h8 h13 h1 h3))) (fun h14 =>
      False.elim (zoneLeaf_83 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4452548) a1 h11) (joinAt (-4379619) h0 a0) h11 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 h10 h14 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h8 h13 h1 h3))) (fun h13 =>
      False.elim (zoneLeaf_84 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4452548) a1 h11) (joinAt (-4379619) h0 a0) h11 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h6 h10 h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h13 (joinAt (2481522) a5 a6) h1 h3))))) (fun h10 =>
      False.elim (zoneLeaf_85 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h9 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h10) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h10) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h10 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h7 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h1 h3)))))))) (fun h4 =>
      False.elim (zoneLeaf_86 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) (joinAt (-4671331) h4 h0) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) (joinAt (-3430570) h4 (joinAt (-4379619) h0 a0)) (joinAt (2481522) a2 a3) (joinAt (-2189809) h4 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1)) a3 (joinAt (-949048) h4 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2)) (Grid.zero (t 4)) (Grid.zero (t 4)) (joinAt (-657336) (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a3) h4 (joinAt (-1314673) (joinAt (2481522) a6 a7) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3)) (joinAt (2189810) h4 a5) (joinAt (-2555434) a7 (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3)) (joinAt (3430571) (joinAt (2189810) h4 a5) a6) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) (joinAt (4379619) h4 h3)))) (fun h3 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-949049) (949049) (by decide +kernel) (fun h4 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2043954) (2043954) (by decide +kernel) (fun h5 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1094905) (1094905) (by decide +kernel) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5766237) (5766237) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_87 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5912093) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h2) h7 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4525476) h7 a0) (joinAt (3430571) a2 h2) (joinAt (-3284715) (joinAt (-4525476) h7 a0) a1) h2 h5 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h3) a5 (joinAt (-2189809) a7 h3) (joinAt (2481522) a5 a6) h3 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_88 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h7 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h5 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h3) a5 (joinAt (-2189809) a7 h3) h8 h3 (joinAt (3576426) h8 a7))) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3284715) (3284715) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_89 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h7 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) h9 h2 h5 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h3 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))) (fun h9 =>
      False.elim (zoneLeaf_90 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h7 h0 (joinAt (4525476) a1 h9) (joinAt (-4379619) h0 a0) h9 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h5 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h3 (joinAt (3722283) (joinAt (2481522) a5 a6) a7)))))) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5766237) (5766237) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_91 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5912093) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h2) h7 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4525476) h7 a0) (joinAt (3430571) a2 h2) (joinAt (-3284715) (joinAt (-4525476) h7 a0) a1) h2 h5 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h3) a5 (joinAt (-2189809) a7 h3) (joinAt (2481522) a5 a6) h3 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h8 =>
      False.elim (zoneLeaf_92 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h7 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h5 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h3) a5 (joinAt (-2189809) a7 h3) h8 h3 (joinAt (3576426) h8 a7))) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3284715) (3284715) (by decide +kernel) (fun h9 =>
      False.elim (zoneLeaf_93 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h7 h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) h9 h2 h5 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h3 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))) (fun h9 =>
      False.elim (zoneLeaf_94 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h7 h0 (joinAt (4525476) a1 h9) (joinAt (-4379619) h0 a0) h9 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 h5 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h8) a5 h8 (joinAt (2481522) a5 a6) h3 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))))))) (fun h5 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1094905) (1094905) (by decide +kernel) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_95 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h3) a5 (joinAt (-2189809) a7 h3) h7 h3 (joinAt (3576426) h7 a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3576426) (-3576426) (by decide +kernel) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1971026) (1971026) (by decide +kernel) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5693309) (5693309) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h12 =>
      False.elim (zoneLeaf_96 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h10 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4452548) h10 a0) (joinAt (3284715) a2 h5) (joinAt (-3211787) (joinAt (-4452548) h10 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h12 h7 h11 h3 h8)) (fun h12 =>
      False.elim (zoneLeaf_97 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h10 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4452548) h10 a0) (joinAt (3284715) a2 h5) (joinAt (-3211787) (joinAt (-4452548) h10 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h11 h3 h8))) (fun h11 =>
      False.elim (zoneLeaf_98 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h10 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4452548) h10 a0) (joinAt (3284715) a2 h5) (joinAt (-3211787) (joinAt (-4452548) h10 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h11) a5 h11 (joinAt (2481522) a5 a6) h3 h8))) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3211787) (3211787) (by decide +kernel) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3503498) (-3503498) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4452548) (4452548) (by decide +kernel) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h15 =>
      False.elim (zoneLeaf_99 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) h14 (joinAt (3284715) a2 h5) h12 h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h15 h7 h11 h3 h13)) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h16 =>
      False.elim (zoneLeaf_100 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) h14 (joinAt (3284715) a2 h5) h12 h5 h16 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13)) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h18 =>
      False.elim (zoneLeaf_101 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 (joinAt (4489012) (joinAt (2481522) a1 a2) h16) h14 (joinAt (3248251) a2 h16) h12 h16 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h18 h3 h13)) (fun h18 =>
      False.elim (zoneLeaf_102 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 (joinAt (4489012) (joinAt (2481522) a1 a2) h16) h14 (joinAt (3248251) a2 h16) h12 h16 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h18 h11 h3 h13))) (fun h17 =>
      False.elim (zoneLeaf_103 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h17 h0 (joinAt (4489012) (joinAt (2481522) a1 a2) h16) h14 (joinAt (3248251) a2 h16) h12 h16 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13))))) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h15 =>
      False.elim (zoneLeaf_104 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 h14 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) h12 h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h15 h7 h11 h3 h13)) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h17 =>
      False.elim (zoneLeaf_105 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h14 (joinAt (-4416084) h16 a0) (joinAt (3284715) a2 h5) h12 h5 h17 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13)) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h18 =>
      False.elim (zoneLeaf_106 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h14 (joinAt (-4416084) h16 a0) (joinAt (3248251) a2 h17) h12 h17 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h18)) (fun h18 =>
      False.elim (zoneLeaf_107 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h14 (joinAt (-4416084) h16 a0) (joinAt (3248251) a2 h17) h12 h17 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h18 h13)))) (fun h16 =>
      False.elim (zoneLeaf_108 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h14 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) h12 h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13))))) (fun h13 =>
      False.elim (zoneLeaf_109 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) h12 h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 h11 h13 h8))) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3503498) (-3503498) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h14 =>
      False.elim (zoneLeaf_110 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4452548) a1 h12) (joinAt (-4379619) h0 a0) h12 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h14 h7 h11 h3 h13)) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h17 =>
      False.elim (zoneLeaf_111 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h15 (joinAt (4452548) a1 h12) (joinAt (-4416084) h15 a0) h12 (joinAt (-3175323) (joinAt (-4416084) h15 a0) a1) h5 h17 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h11 h3 h16)) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h18 =>
      False.elim (zoneLeaf_112 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h15 (joinAt (4452548) a1 h12) (joinAt (-4416084) h15 a0) h12 (joinAt (-3175323) (joinAt (-4416084) h15 a0) a1) h17 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h18 h3 h16)) (fun h18 =>
      False.elim (zoneLeaf_113 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h15 (joinAt (4452548) a1 h12) (joinAt (-4416084) h15 a0) h12 (joinAt (-3175323) (joinAt (-4416084) h15 a0) a1) h17 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h18 h11 h3 h16)))) (fun h16 =>
      False.elim (zoneLeaf_114 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h15 (joinAt (4452548) a1 h12) (joinAt (-4416084) h15 a0) h12 (joinAt (-3175323) (joinAt (-4416084) h15 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h11 h16 h13))) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h17 =>
      False.elim (zoneLeaf_115 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h15 h0 (joinAt (4452548) a1 h12) (joinAt (-4379619) h0 a0) h12 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h17 h3 h16)) (fun h17 =>
      False.elim (zoneLeaf_116 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h15 h0 (joinAt (4452548) a1 h12) (joinAt (-4379619) h0 a0) h12 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h17 h11 h3 h16))) (fun h16 =>
      False.elim (zoneLeaf_117 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h15 h0 (joinAt (4452548) a1 h12) (joinAt (-4379619) h0 a0) h12 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h11 h16 h13))))) (fun h13 =>
      False.elim (zoneLeaf_118 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (9269735) h10 h8) (joinAt (-9123878) h13 h0) (joinAt (8028974) (joinAt (4452548) a1 h12) h8) (joinAt (-7883117) h13 (joinAt (-4379619) h0 a0)) (joinAt (6788213) h12 h8) (joinAt (-6642356) h13 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1)) (joinAt (5620380) h5 h8) (joinAt (-5474524) h13 h9) (joinAt (4817187) a4 h8) (joinAt (-4598403) h13 h6) h8 h13 (joinAt (2481522) a6 a7) (joinAt (-2262737) h13 a5) a7 (joinAt (-1094905) h13 h11) (Grid.zero (t 8)) (Grid.zero (t 8)))))) (fun h11 =>
      False.elim (zoneLeaf_119 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h11) a5 h11 (joinAt (2481522) a5 a6) h3 h8)))) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3503498) (-3503498) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h12 =>
      False.elim (zoneLeaf_120 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h12 h7 h11 h3 h10)) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h13 =>
      False.elim (zoneLeaf_121 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h13 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4416084) h13 a0) (joinAt (3211787) a2 h9) (joinAt (-3175323) (joinAt (-4416084) h13 a0) a1) h9 (joinAt (-1934562) (joinAt (-3175323) (joinAt (-4416084) h13 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h11 h3 h10)) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h14 =>
      False.elim (zoneLeaf_122 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h13 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h11 h3 h14)) (fun h14 =>
      False.elim (zoneLeaf_123 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h13 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h11 h14 h10))))) (fun h11 =>
      False.elim (zoneLeaf_124 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h11) a5 h11 (joinAt (2481522) a5 a6) h3 h10))) (fun h10 =>
      False.elim (zoneLeaf_125 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 (joinAt (2481522) a5 a6) h10 h8)))) (fun h8 =>
      False.elim (zoneLeaf_126 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a4 h6 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 (joinAt (2481522) a5 a6) h8 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))))) (fun h6 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2335665) (-2335665) (by decide +kernel) (fun h7 =>
      False.elim (zoneLeaf_127 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h3) a5 (joinAt (-2189809) a7 h3) h7 h3 (joinAt (3576426) h7 a7))) (fun h7 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3576426) (-3576426) (by decide +kernel) (fun h8 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1971026) (1971026) (by decide +kernel) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5693309) (5693309) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h11 =>
      False.elim (zoneLeaf_128 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h10 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4452548) h10 a0) (joinAt (3284715) a2 h5) (joinAt (-3211787) (joinAt (-4452548) h10 a0) a1) h5 h9 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 h11 h3 h8)) (fun h11 =>
      False.elim (zoneLeaf_129 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8247759) (joinAt (7006998) (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) a5) a6) (joinAt (-8101902) h11 h10) (joinAt (7006998) (joinAt (5766237) (joinAt (4525476) (joinAt (2481522) a1 a2) h5) a5) a6) (joinAt (-6861141) h11 (joinAt (-4452548) h10 a0)) (joinAt (5766237) (joinAt (4525476) (joinAt (3284715) a2 h5) a5) a6) (joinAt (-5620380) h11 (joinAt (-3211787) (joinAt (-4452548) h10 a0) a1)) (joinAt (4525476) (joinAt (3284715) h5 a5) a6) (joinAt (-4379619) h11 h9) (joinAt (3576427) (joinAt (2335666) h6 a5) a6) (joinAt (-3357642) h11 h4) (joinAt (2481522) a5 a6) h11 a6 (joinAt (-1167832) h11 a5) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-949048) (joinAt (-2189809) h3 a5) a6) (joinAt (1167833) h11 h8)))) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4452548) (4452548) (by decide +kernel) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3503498) (-3503498) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h14 =>
      False.elim (zoneLeaf_130 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) h12 (joinAt (3284715) a2 h5) (joinAt (-3211787) h12 a1) h5 h9 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h14 h7 h11 h3 h13)) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h17 =>
      False.elim (zoneLeaf_131 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) h12 (joinAt (3284715) a2 h5) (joinAt (-3211787) h12 a1) h5 h17 h6 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h11 h3 h13)) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h21 =>
      False.elim (zoneLeaf_132 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 (joinAt (4489012) (joinAt (2481522) a1 a2) h17) h12 (joinAt (3248251) a2 h17) (joinAt (-3211787) h12 a1) h17 h9 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 h21 h7 h18 h3 h19)) (fun h21 =>
      False.elim (zoneLeaf_133 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 (joinAt (4489012) (joinAt (2481522) a1 a2) h17) h12 (joinAt (3248251) a2 h17) (joinAt (-3211787) h12 a1) h17 h9 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h21 a5 h7 h18 h3 h19))) (fun h20 =>
      False.elim (zoneLeaf_134 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 (joinAt (4489012) (joinAt (2481522) a1 a2) h17) h12 (joinAt (3248251) a2 h17) (joinAt (-3211787) h12 a1) h17 h9 h20 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h18 h3 h19))) (fun h19 =>
      False.elim (zoneLeaf_135 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 (joinAt (4489012) (joinAt (2481522) a1 a2) h17) h12 (joinAt (3248251) a2 h17) (joinAt (-3211787) h12 a1) h17 h9 h6 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h18 h19 h13))) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h19 =>
      False.elim (zoneLeaf_136 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 (joinAt (4489012) (joinAt (2481522) a1 a2) h17) h12 (joinAt (3248251) a2 h17) (joinAt (-3211787) h12 a1) h17 h9 h6 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h18 h11 h3 h19)) (fun h19 =>
      False.elim (zoneLeaf_137 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 (joinAt (4489012) (joinAt (2481522) a1 a2) h17) h12 (joinAt (3248251) a2 h17) (joinAt (-3211787) h12 a1) h17 h9 h6 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h18 h11 h19 h13))))) (fun h16 =>
      False.elim (zoneLeaf_138 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) h12 (joinAt (3284715) a2 h5) (joinAt (-3211787) h12 a1) h5 h9 h6 h15 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h11 h3 h13))) (fun h15 =>
      False.elim (zoneLeaf_139 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) h12 (joinAt (3284715) a2 h5) (joinAt (-3211787) h12 a1) h5 h9 h15 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h14 a5 h7 h11 h3 h13)))) (fun h13 =>
      False.elim (zoneLeaf_140 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) h12 (joinAt (3284715) a2 h5) (joinAt (-3211787) h12 a1) h5 h9 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 h11 h13 h8))) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3503498) (-3503498) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3211787) (3211787) (by decide +kernel) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h15 =>
      False.elim (zoneLeaf_141 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) h14 h5 h9 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h15 h7 h11 h3 h13)) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h18 =>
      False.elim (zoneLeaf_142 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3284715) a2 h5) h14 h5 h18 h6 h16 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13)) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h22 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1989258) (1989258) (by decide +kernel) (fun h23 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h24 =>
      False.elim (zoneLeaf_143 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h23 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h20 h3 h24)) (fun h24 =>
      False.elim (zoneLeaf_144 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h23 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h20 h24 h19))) (fun h23 =>
      False.elim (zoneLeaf_145 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3230019) a2 h23) h14 h23 h9 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h20 h3 h19))) (fun h22 =>
      False.elim (zoneLeaf_146 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h9 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h22 a5 h7 h20 h3 h19))) (fun h21 =>
      False.elim (zoneLeaf_147 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h9 h21 h16 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h20 h3 h19))) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h22 =>
      False.elim (zoneLeaf_148 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h9 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h20 h11 h3 h19)) (fun h22 =>
      False.elim (zoneLeaf_149 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h9 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h22 a5 h20 h11 h3 h19))) (fun h21 =>
      False.elim (zoneLeaf_150 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h9 h21 h16 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h20 h11 h3 h19)))) (fun h19 =>
      False.elim (zoneLeaf_151 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h17 h12 (joinAt (-4416084) h17 a0) (joinAt (3248251) a2 h18) h14 h18 h9 h6 h16 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h19 h13)))) (fun h17 =>
      False.elim (zoneLeaf_152 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h17 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) h14 h5 h9 h6 h16 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13))) (fun h16 =>
      False.elim (zoneLeaf_153 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) h14 h5 h9 h16 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13)))) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h16 =>
      False.elim (zoneLeaf_154 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 h12 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h6 h16 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h15 h7 h11 h3 h13)) (fun h16 =>
      False.elim (zoneLeaf_155 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 h12 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h16 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h15 h7 h11 h3 h13))) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h20 =>
      False.elim (zoneLeaf_156 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h5 h20 h6 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h19 h3 h18)) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h22 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1989258) (1989258) (by decide +kernel) (fun h23 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h25 =>
      False.elim (zoneLeaf_157 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h23 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h3 h24)) (fun h25 =>
      False.elim (zoneLeaf_158 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h23 h25 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h3 h24))) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h25 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5675077) (5675077) (by decide +kernel) (fun h26 =>
      False.elim (zoneLeaf_159 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1222529) h12 h26) a0 (joinAt (-2463290) h14 h26) (joinAt (2481522) a0 a1) (joinAt (-3667587) h20 h26) (joinAt (3704051) h10 h23) (joinAt (-4580172) h6 h26) (joinAt (4616636) h10 h25) h26 h10 (joinAt (-6842909) h15 h26) (joinAt (6897605) h10 h22) (joinAt (-8010742) h7 h26) (joinAt (8065438) h10 h19) (joinAt (-9123879) h24 h26) (joinAt (9160343) h10 h18))) (fun h26 =>
      False.elim (zoneLeaf_160 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h26 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h23 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h24 h18))) (fun h25 =>
      False.elim (zoneLeaf_161 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h23 h25 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h24 h18)))) (fun h23 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h25 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4434316) (4434316) (by decide +kernel) (fun h26 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h27 =>
      False.elim (zoneLeaf_162 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h27 h3 h24)) (fun h27 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h29 =>
      False.elim (zoneLeaf_163 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h28 h27 h19 h3 h24)) (fun h29 =>
      False.elim (zoneLeaf_164 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h29 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h28 h27 h19 h3 h24))) (fun h28 =>
      False.elim (zoneLeaf_165 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h28 h22 h27 h19 h3 h24)))) (fun h26 =>
      False.elim (zoneLeaf_166 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5675077) a0 h26) h16 h26 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h23 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h3 h24))) (fun h25 =>
      False.elim (zoneLeaf_167 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h23 h9 h25 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h3 h24))) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h25 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4434316) (4434316) (by decide +kernel) (fun h26 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h27 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h28 =>
      False.elim (zoneLeaf_168 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h7 h28 h24 h18)) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_169 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h6 h30 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h28 h32 h24 h31)) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_170 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 h33 h23 h29 h6 h30 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h32 h19 h24 h31)) (fun h33 =>
      False.elim (zoneLeaf_171 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5684193) (joinAt (2481522) a0 a1) h33) h16 (joinAt (4443432) a1 h33) h26 h33 (joinAt (-3193555) h26 a1) h23 h29 h6 h30 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h32 h19 h24 h31)))) (fun h31 =>
      False.elim (zoneLeaf_172 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h6 h30 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h28 h19 h31 h18))) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_173 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h30 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h28 h32 h24 h31)) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4443432) (4443432) (by decide +kernel) (fun h34 =>
      False.elim (zoneLeaf_174 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h34 h14 h33 h23 h29 h30 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h32 h19 h24 h31)) (fun h34 =>
      False.elim (zoneLeaf_175 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5684193) a0 h34) h16 h34 h26 h14 h33 h23 h29 h30 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h32 h19 h24 h31))) (fun h33 =>
      False.elim (zoneLeaf_176 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5684193) (joinAt (2481522) a0 a1) h33) h16 (joinAt (4443432) a1 h33) h26 h33 (joinAt (-3193555) h26 a1) h23 h29 h30 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h32 h19 h24 h31)))) (fun h31 =>
      False.elim (zoneLeaf_177 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h30 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h28 h19 h31 h18)))) (fun h29 =>
      False.elim (zoneLeaf_178 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h29 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h27 h28 h19 h24 h18)))) (fun h27 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h28 =>
      False.elim (zoneLeaf_179 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8047206) h10 h28) (joinAt (-7992510) h7 h16) (joinAt (6806445) h12 h28) (joinAt (-6769981) h7 h26) (joinAt (5565684) h14 h28) (joinAt (-5529220) h7 (joinAt (-3193555) h26 a1)) (joinAt (4343155) h23 h28) (joinAt (-4306691) h7 h9) (joinAt (3448802) h6 h28) (joinAt (-3412338) h7 h25) h28 h7 (joinAt (1167833) h27 h28) (joinAt (-1131369) h7 h22) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1094905) h24 h28) (joinAt (1131369) h7 h18))) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_180 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h6 h30 (Grid.zero (t 5)) (Grid.zero (t 5)) h27 h22 h28 h19 h24 h31)) (fun h31 =>
      False.elim (zoneLeaf_181 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h6 h30 (Grid.zero (t 5)) (Grid.zero (t 5)) h27 h22 h28 h19 h31 h18))) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_182 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h30 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h27 h22 h28 h19 h24 h31)) (fun h31 =>
      False.elim (zoneLeaf_183 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h29 h30 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h27 h22 h28 h19 h31 h18)))) (fun h29 =>
      False.elim (zoneLeaf_184 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h29 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h27 h22 h28 h19 h24 h18))))) (fun h26 =>
      False.elim (zoneLeaf_185 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5675077) a0 h26) h16 h26 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h23 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h24 h18))) (fun h25 =>
      False.elim (zoneLeaf_186 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h23 h9 h25 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h7 h19 h24 h18))))) (fun h22 =>
      False.elim (zoneLeaf_187 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h9 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h22 a5 h7 h19 h3 h18))) (fun h21 =>
      False.elim (zoneLeaf_188 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h9 h21 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h19 h3 h18)))) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h20 =>
      False.elim (zoneLeaf_189 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h5 h20 h6 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h3 h18)) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h22 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1989258) (1989258) (by decide +kernel) (fun h23 =>
      False.elim (zoneLeaf_190 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h23 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h19 h11 h3 h18)) (fun h23 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h25 =>
      False.elim (zoneLeaf_191 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h23 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h19 h11 h3 h25)) (fun h25 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4434316) (4434316) (by decide +kernel) (fun h26 =>
      False.elim (zoneLeaf_192 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 h26 h14 (joinAt (-3193555) h26 a1) h23 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h19 h11 h25 h18)) (fun h26 =>
      False.elim (zoneLeaf_193 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5675077) a0 h26) h16 h26 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h23 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h19 h11 h25 h18)))) (fun h24 =>
      False.elim (zoneLeaf_194 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h23 h9 h24 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h22 h19 h11 h3 h18)))) (fun h22 =>
      False.elim (zoneLeaf_195 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h9 h6 h21 (Grid.zero (t 5)) (Grid.zero (t 5)) h22 a5 h19 h11 h3 h18))) (fun h21 =>
      False.elim (zoneLeaf_196 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h20 h9 h21 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h3 h18))))) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h19 =>
      False.elim (zoneLeaf_197 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h5 h9 h6 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h19 h18 h13)) (fun h19 =>
      False.elim (zoneLeaf_198 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h5 h9 h6 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h18 h13)))) (fun h17 =>
      False.elim (zoneLeaf_199 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h16 h12 (joinAt (-4416084) h16 a0) h14 (joinAt (-3175323) (joinAt (-4416084) h16 a0) a1) h5 h9 h17 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13))) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4416084) (4416084) (by decide +kernel) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h22 =>
      False.elim (zoneLeaf_200 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h5 h22 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h19 h3 h18)) (fun h22 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h23 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h25 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1989258) (1989258) (by decide +kernel) (fun h26 =>
      False.elim (zoneLeaf_201 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h26 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h19 h3 h24)) (fun h26 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5638613) (5638613) (by decide +kernel) (fun h27 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3193555) (3193555) (by decide +kernel) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4434316) (4434316) (by decide +kernel) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h30 =>
      False.elim (zoneLeaf_202 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h29 h14 h28 h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h30 h3 h24)) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_203 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h29 h14 h28 h26 h32 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24)) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h34 =>
      False.elim (zoneLeaf_204 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h29 h14 h28 h26 h32 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h34 h3 h24)) (fun h34 =>
      False.elim (zoneLeaf_205 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h29 h14 h28 h26 h32 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h34 h19 h3 h24)))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_206 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h29 h14 h28 h32 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24)) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h31) (joinAt (-6815561) h15 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5638612) h12 h31) (joinAt (-5602148) h15 h29) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4397851) h14 h31) (joinAt (-4361387) h15 h28) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h31) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h31) (joinAt (-2244505) h15 h25) (refAngle 4) (by decide +kernel)
            · exact within h31 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1167833) h30 h31) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2244506) h3 h31) (joinAt (2280970) h15 h24) (refAngle 8) (by decide +kernel))) (fun h34 =>
      False.elim (zoneLeaf_207 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h12 h29 h14 h28 h32 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24))))) (fun h31 =>
      False.elim (zoneLeaf_208 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h29 h14 h28 h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h31 h23 h30 h19 h3 h24)))) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h30 =>
      False.elim (zoneLeaf_209 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h29 h21 h14 h28 h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h30 h3 h24)) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_210 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h29 h21 h14 h28 h26 h32 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24)) (fun h33 =>
      False.elim (zoneLeaf_211 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h29 h21 h14 h28 h26 h32 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_212 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h29 h21 h14 h28 h32 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24)) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      False.elim (zoneLeaf_213 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h29 h21 h14 h28 h32 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24)) (fun h34 =>
      False.elim (zoneLeaf_214 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h29 h21 h14 h28 h32 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h31 h30 h19 h3 h24))))) (fun h31 =>
      False.elim (zoneLeaf_215 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h29 h21 h14 h28 h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h31 h23 h30 h19 h3 h24))))) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h29 =>
      False.elim (zoneLeaf_216 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 (joinAt (4434316) a1 h28) h21 h28 (joinAt (-3175323) h21 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h29 h3 h24)) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h30 =>
      False.elim (zoneLeaf_217 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 (joinAt (4434316) a1 h28) h21 h28 (joinAt (-3175323) h21 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h29 h19 h3 h24)) (fun h30 =>
      False.elim (zoneLeaf_218 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 (joinAt (4434316) a1 h28) h21 h28 (joinAt (-3175323) h21 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h29 h19 h3 h24))))) (fun h27 =>
      False.elim (zoneLeaf_219 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h27 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h19 h3 h24)))) (fun h25 =>
      False.elim (zoneLeaf_220 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h9 h25 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h19 h3 h24))) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h25 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1989258) (1989258) (by decide +kernel) (fun h26 =>
      False.elim (zoneLeaf_221 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h26 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h19 h24 h18)) (fun h26 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5638613) (5638613) (by decide +kernel) (fun h27 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4434316) (4434316) (by decide +kernel) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h30 =>
      False.elim (zoneLeaf_222 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h7 h30 h24 h18)) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h34 =>
      False.elim (zoneLeaf_223 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h26 h31 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h34 h24 h33)) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_224 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 h35 h26 h31 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h34 h19 h24 h33)) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h36 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h29) (joinAt (-6815561) h15 h36) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5629496) (joinAt (4443432) a1 h35) h29) (joinAt (-5602148) h15 h28) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h35 h29) (joinAt (-4361387) h15 (joinAt (-3193555) h28 a1)) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3175322) h26 h29) (joinAt (-3147974) h15 h31) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h29) (joinAt (-2253621) h15 h32) (refAngle 4) (by decide +kernel)
            · exact within h29 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h34 h29) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h29) (joinAt (2290086) h15 h33) (refAngle 8) (by decide +kernel))) (fun h36 =>
      False.elim (zoneLeaf_225 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (1213413) h36 h28) (joinAt (-1195181) (joinAt (4443432) a1 h35) h27) (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-1231645) h35 h28) a1 (joinAt (-2445058) h26 h28) (joinAt (2463290) (joinAt (4443432) a1 h35) h31) (joinAt (-3339411) h6 h28) (joinAt (3357643) (joinAt (4443432) a1 h35) h32) h28 (joinAt (4443432) a1 h35) (joinAt (-5602148) h15 h28) (joinAt (5629496) (joinAt (4443432) a1 h35) h29) (joinAt (-6797329) h34 h28) (joinAt (6815561) (joinAt (4443432) a1 h35) h19) (joinAt (-7883118) h24 h28) (joinAt (7901350) (joinAt (4443432) a1 h35) h33)))))) (fun h33 =>
      False.elim (zoneLeaf_226 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h26 h31 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h19 h33 h18))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h29) (joinAt (-6815561) h15 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5638612) h12 h29) (joinAt (-5602148) h15 h28) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4397851) h14 h29) (joinAt (-4361387) h15 (joinAt (-3193555) h28 a1)) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3175322) h26 h29) (joinAt (-3147974) h15 h31) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h32 h29) (joinAt (-2244505) h15 h25) (refAngle 4) (by decide +kernel)
            · exact within h29 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1167833) h30 h29) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h29) (joinAt (2290086) h15 h33) (refAngle 8) (by decide +kernel))) (fun h34 =>
      False.elim (zoneLeaf_227 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h26 h31 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h19 h24 h33))) (fun h33 =>
      False.elim (zoneLeaf_228 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h26 h31 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h19 h33 h18)))) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h29) (joinAt (-6815561) h15 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5638612) h12 h29) (joinAt (-5602148) h15 h28) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4397851) h14 h29) (joinAt (-4361387) h15 (joinAt (-3193555) h28 a1)) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h31 h29) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h29) (joinAt (-2253621) h15 h32) (refAngle 4) (by decide +kernel)
            · exact within h29 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1167833) h30 h29) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h29) (joinAt (2290086) h15 h33) (refAngle 8) (by decide +kernel))) (fun h34 =>
      False.elim (zoneLeaf_229 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h31 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h19 h24 h33))) (fun h33 =>
      False.elim (zoneLeaf_230 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h31 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h19 h33 h18))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h34 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h29) (joinAt (-6815561) h15 h33) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5638612) h12 h29) (joinAt (-5602148) h15 h28) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4397851) h14 h29) (joinAt (-4361387) h15 (joinAt (-3193555) h28 a1)) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h31 h29) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h32 h29) (joinAt (-2244505) h15 h25) (refAngle 4) (by decide +kernel)
            · exact within h29 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1167833) h30 h29) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h29) (joinAt (2290086) h15 h34) (refAngle 8) (by decide +kernel))) (fun h34 =>
      False.elim (zoneLeaf_231 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h33 h12 h28 h14 (joinAt (-3193555) h28 a1) h31 h9 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h19 h34 h18))) (fun h33 =>
      False.elim (zoneLeaf_232 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h33 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h31 h9 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h30 h19 h24 h18)))))) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_233 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8010742) h16 h31) (joinAt (-7974278) h7 h27) (joinAt (6806445) h12 h31) (joinAt (-6769981) h7 h28) (joinAt (5565684) h14 h31) (joinAt (-5529220) h7 (joinAt (-3193555) h28 a1)) (joinAt (4343155) h26 h31) (joinAt (-4315807) h7 h30) (joinAt (3448802) h6 h31) (joinAt (-3412338) h7 h25) h31 h7 (joinAt (1167833) h29 h31) (joinAt (-1131369) h7 h23) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1094905) h24 h31) (joinAt (1131369) h7 h18))) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h34 =>
      False.elim (zoneLeaf_234 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 h34 h26 h30 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h19 h24 h33)) (fun h34 =>
      False.elim (zoneLeaf_235 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 (joinAt (4443432) a1 h34) h28 h34 (joinAt (-3193555) h28 a1) h26 h30 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h19 h24 h33))) (fun h33 =>
      False.elim (zoneLeaf_236 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h26 h30 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h19 h33 h18))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_237 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8019858) h16 h35) (joinAt (-8001626) h31 h34) (joinAt (6815561) h12 h35) (joinAt (-6788213) h31 h28) (joinAt (5574800) h14 h35) (joinAt (-5547452) h31 (joinAt (-3193555) h28 a1)) (joinAt (4352271) h26 h35) (joinAt (-4334039) h31 h30) (joinAt (3448802) h32 h35) (joinAt (-3430570) h31 h25) h35 h31 (joinAt (1176949) h29 h35) (joinAt (-1149601) h31 h23) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1085789) h24 h35) (joinAt (1104021) h31 h33))) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_238 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h12 h28 h14 h36 h26 h30 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h24 h33)) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5652287) (5652287) (by decide +kernel) (fun h37 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3453360) (-3453360) (by decide +kernel) (fun h38 =>
      False.elim (zoneLeaf_239 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h37 (joinAt (4443432) a1 h36) h28 h36 (joinAt (-3193555) h28 a1) h26 h30 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h24 h38)) (fun h38 =>
      False.elim (zoneLeaf_240 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h37 (joinAt (4443432) a1 h36) h28 h36 (joinAt (-3193555) h28 a1) h26 h30 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h38 h33))) (fun h37 =>
      False.elim (zoneLeaf_241 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h37 h34 (joinAt (4443432) a1 h36) h28 h36 (joinAt (-3193555) h28 a1) h26 h30 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h24 h33))))) (fun h34 =>
      False.elim (zoneLeaf_242 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1186065) h12 h27) (joinAt (1213413) h34 h28) (joinAt (-2426826) h14 h27) (joinAt (2454174) h34 (joinAt (-3193555) h28 a1)) (joinAt (-3649355) h26 h27) (joinAt (3667587) h34 h30) (joinAt (-4552824) h32 h27) (joinAt (4571056) h34 h25) h27 h34 (joinAt (-6824677) h29 h27) (joinAt (6852025) h34 h23) (joinAt (-7992510) h31 h27) (joinAt (8019858) h34 h19) (joinAt (-9087415) h24 h27) (joinAt (9105647) h34 h33)))) (fun h33 =>
      False.elim (zoneLeaf_243 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h26 h30 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h19 h33 h18))))) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_244 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8010742) h16 h31) (joinAt (-7974278) h7 h27) (joinAt (6806445) h12 h31) (joinAt (-6769981) h7 h28) (joinAt (5565684) h14 h31) (joinAt (-5529220) h7 (joinAt (-3193555) h28 a1)) (joinAt (4334039) h30 h31) (joinAt (-4306691) h7 h9) (joinAt (3448802) h6 h31) (joinAt (-3412338) h7 h25) h31 h7 (joinAt (1167833) h29 h31) (joinAt (-1131369) h7 h23) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1094905) h24 h31) (joinAt (1131369) h7 h18))) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_245 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h12 h28 h14 (joinAt (-3193555) h28 a1) h30 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h35 h24 h33)) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_246 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h12 h28 h14 h36 h30 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h24 h33)) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5652287) (5652287) (by decide +kernel) (fun h37 =>
      False.elim (zoneLeaf_247 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h37 (joinAt (4443432) a1 h36) h28 h36 (joinAt (-3193555) h28 a1) h30 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h24 h33)) (fun h37 =>
      False.elim (zoneLeaf_248 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h37 h34 (joinAt (4443432) a1 h36) h28 h36 (joinAt (-3193555) h28 a1) h30 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h24 h33))))) (fun h34 =>
      False.elim (zoneLeaf_249 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h30 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h19 h24 h33))) (fun h33 =>
      False.elim (zoneLeaf_250 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h30 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h19 h33 h18))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_251 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h12 h28 h14 (joinAt (-3193555) h28 a1) h30 h9 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h35 h24 h33)) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_252 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h12 h28 h14 h36 h30 h9 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h35 h19 h24 h33)) (fun h36 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6861141) h16 h23) (joinAt (-6833793) h29 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5647728) (joinAt (4443432) a1 h36) h23) (joinAt (-5620380) h29 h28) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4406967) h36 h23) (joinAt (-4379619) h29 (joinAt (-3193555) h28 a1)) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3184438) h30 h23) (joinAt (-3157090) h29 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2290085) h32 h23) (joinAt (-2262737) h29 h25) (refAngle 4) (by decide +kernel)
            · exact within h23 h29 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1158717) h35 h23) (joinAt (1186065) h29 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2244506) h24 h23) (joinAt (2271854) h29 h33) (refAngle 8) (by decide +kernel))))) (fun h34 =>
      False.elim (zoneLeaf_253 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1186065) h12 h27) (joinAt (1213413) h34 h28) (joinAt (-2426826) h14 h27) (joinAt (2454174) h34 (joinAt (-3193555) h28 a1)) (joinAt (-3658471) h30 h27) (joinAt (3676703) h34 h9) (joinAt (-4552824) h32 h27) (joinAt (4571056) h34 h25) h27 h34 (joinAt (-6824677) h29 h27) (joinAt (6852025) h34 h23) (joinAt (-7992510) h31 h27) (joinAt (8019858) h34 h19) (joinAt (-9087415) h24 h27) (joinAt (9105647) h34 h33)))) (fun h33 =>
      False.elim (zoneLeaf_254 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h12 h28 h14 (joinAt (-3193555) h28 a1) h30 h9 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h31 h19 h33 h18))))))) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3193555) (3193555) (by decide +kernel) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_255 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h28 h21 h14 h29 h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h7 h31 h24 h18)) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_256 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h28 h21 h14 h29 h26 h32 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h24 h18)) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_257 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h26 h32 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h35 h24 h18)) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h37 =>
      False.elim (zoneLeaf_258 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c a0 (joinAt (-1213413) h28 h34) (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-1204297) h14 h21) (joinAt (1231645) h28 h37) (joinAt (-2426826) h26 h21) (joinAt (2454174) h28 h32) (joinAt (-3330295) h33 h21) (joinAt (3357643) h28 h25) h21 h28 (joinAt (-5583916) h15 h21) (joinAt (5620380) h28 h30) (joinAt (-6779097) h35 h21) (joinAt (6806445) h28 h19) (joinAt (-7864886) h24 h21) (joinAt (7892234) h28 h36))) (fun h37 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5652287) (5652287) (by decide +kernel) (fun h38 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h39 =>
      False.elim (zoneLeaf_259 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h26 h32 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h39 h35 h19 h24 h36)) (fun h39 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h39 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h39 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h39 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3175322) h26 h30) (joinAt (-3157090) h39 h32) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h39 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h39 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h35 h30) (joinAt (1195181) h39 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2280970) h39 h36) (refAngle 8) (by decide +kernel)))) (fun h38 =>
      False.elim (zoneLeaf_260 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h26 h32 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h35 h19 h24 h36)))) (fun h36 =>
      False.elim (zoneLeaf_261 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h26 h32 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h35 h19 h36 h18)))) (fun h34 =>
      False.elim (zoneLeaf_262 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1204297) h28 h27) (joinAt (1231645) h34 h21) (joinAt (-2426826) h14 h27) (joinAt (2454174) h34 h29) (joinAt (-3649355) h26 h27) (joinAt (3667587) h34 h32) (joinAt (-4552824) h33 h27) (joinAt (4571056) h34 h25) h27 h34 (joinAt (-6806445) h15 h27) (joinAt (6833793) h34 h30) (joinAt (-7992510) h31 h27) (joinAt (8019858) h34 h19) (joinAt (-9087415) h24 h27) (joinAt (9114763) h34 h18))))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_263 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h32 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h36 h24 h35)) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h37 =>
      False.elim (zoneLeaf_264 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h37 h32 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h36 h19 h24 h35)) (fun h37 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5652287) (5652287) (by decide +kernel) (fun h38 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3453360) (-3453360) (by decide +kernel) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h41 =>
      False.elim (zoneLeaf_265 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (6833793) h16 h41) (joinAt (-6820119) h15 h38) (joinAt (5611264) h28 h41) (joinAt (-5583916) h15 h21) (joinAt (4379619) h37 h41) (joinAt (-4361387) h15 h29) (joinAt (3157090) h32 h41) (joinAt (-3143416) h15 h40) (joinAt (2271853) h6 h41) (joinAt (-2253621) h15 h33) h41 h15 (Grid.zero (t 6)) (Grid.zero (t 6)) (joinAt (-1186065) h36 h41) (joinAt (1204297) h15 h19) (joinAt (-2271854) h24 h41) (joinAt (2285528) h15 h39))) (fun h41 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h41 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h41 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h41 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h41 h40) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h30) (joinAt (-2262737) h41 h33) (refAngle 4) (by decide +kernel)
            · exact within h30 h41 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1195181) h41 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2276412) h41 h39) (refAngle 8) (by decide +kernel)))) (fun h40 =>
      False.elim (zoneLeaf_266 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h40 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h36 h19 h24 h39))) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2367571) (-2367571) (by decide +kernel) (fun h41 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h42 =>
      False.elim (zoneLeaf_267 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h32 h40 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h42 h36 h41 h39 h35)) (fun h42 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h42 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h42 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h42 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h42 h40) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h30) (joinAt (-2262737) h42 h33) (refAngle 4) (by decide +kernel)
            · exact within h30 h42 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1190623) h42 h41) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2267296) h39 h30) (joinAt (2280970) h42 h35) (refAngle 8) (by decide +kernel)))) (fun h41 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h42 =>
      False.elim (zoneLeaf_268 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h32 h40 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h42 h41 h19 h39 h35)) (fun h42 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h42 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h42 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h42 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h42 h40) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h30) (joinAt (-2262737) h42 h33) (refAngle 4) (by decide +kernel)
            · exact within h30 h42 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1181507) h41 h30) (joinAt (1195181) h42 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2267296) h39 h30) (joinAt (2280970) h42 h35) (refAngle 8) (by decide +kernel))))) (fun h40 =>
      False.elim (zoneLeaf_269 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h40 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h36 h19 h39 h35)))) (fun h38 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3453360) (-3453360) (by decide +kernel) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h41 =>
      False.elim (zoneLeaf_270 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h32 h39 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h41 h36 h19 h24 h40)) (fun h41 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6824677) h41 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h41 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h41 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h41 h39) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h30) (joinAt (-2262737) h41 h33) (refAngle 4) (by decide +kernel)
            · exact within h30 h41 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1195181) h41 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2276412) h41 h40) (refAngle 8) (by decide +kernel)))) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2367571) (-2367571) (by decide +kernel) (fun h41 =>
      False.elim (zoneLeaf_271 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h32 h39 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h36 h41 h40 h35)) (fun h41 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4425200) (4425200) (by decide +kernel) (fun h42 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6815561) h15 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h15 h42) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4361387) h15 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3143416) h15 h39) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h30) (joinAt (-2253621) h15 h33) (refAngle 4) (by decide +kernel)
            · exact within h30 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1181507) h41 h30) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2267296) h40 h30) (joinAt (2290086) h15 h35) (refAngle 8) (by decide +kernel))) (fun h42 =>
      False.elim (zoneLeaf_272 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (2458732) h38 h29) (joinAt (-2445058) h37 h34) (joinAt (1231645) h42 h29) (joinAt (-1213413) h37 h21) (Grid.zero (t 2)) (Grid.zero (t 2)) (joinAt (-1213413) h32 h29) (joinAt (1227087) h37 h39) (joinAt (-2098650) h6 h29) (joinAt (2116882) h37 h33) h29 h37 (joinAt (-4361387) h15 h29) (joinAt (4388735) h37 h30) (joinAt (-5561126) h41 h29) (joinAt (5574800) h37 h19) (joinAt (-6646915) h40 h29) (joinAt (6660589) h37 h35)))))) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4425200) (4425200) (by decide +kernel) (fun h40 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6815561) h15 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h15 h40) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4361387) h15 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3161648) h39 h30) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h30) (joinAt (-2253621) h15 h33) (refAngle 4) (by decide +kernel)
            · exact within h30 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2290086) h15 h35) (refAngle 8) (by decide +kernel))) (fun h40 =>
      False.elim (zoneLeaf_273 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (1236203) h38 h21) (joinAt (-1222529) h40 h34) (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-1213413) h37 h21) (joinAt (1231645) h40 h29) (joinAt (-2440500) h39 h21) (joinAt (2454174) h40 h9) (joinAt (-3321179) h6 h21) (joinAt (3339411) h40 h33) h21 h40 (joinAt (-5583916) h15 h21) (joinAt (5611264) h40 h30) (joinAt (-6779097) h36 h21) (joinAt (6797329) h40 h19) (joinAt (-7864886) h24 h21) (joinAt (7883118) h40 h35)))))))) (fun h35 =>
      False.elim (zoneLeaf_274 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h32 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h35 h18))) (fun h34 =>
      False.elim (zoneLeaf_275 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h28 h21 h14 h29 h32 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h24 h18))) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_276 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8019858) h16 h36) (joinAt (-8001626) h31 h34) (joinAt (6797329) h28 h36) (joinAt (-6769981) h31 h21) (joinAt (5574800) h14 h36) (joinAt (-5547452) h31 h29) (joinAt (4343155) h32 h36) (joinAt (-4324923) h31 h9) (joinAt (3448802) h33 h36) (joinAt (-3430570) h31 h25) h36 h31 (joinAt (1195181) h15 h36) (joinAt (-1167833) h31 h30) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1085789) h24 h36) (joinAt (1104021) h31 h35))) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h37 =>
      False.elim (zoneLeaf_277 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c a0 (joinAt (-1213413) h28 h34) (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-1204297) h14 h21) (joinAt (1231645) h28 h37) (joinAt (-2435942) h32 h21) (joinAt (2463290) h28 h9) (joinAt (-3330295) h33 h21) (joinAt (3357643) h28 h25) h21 h28 (joinAt (-5583916) h15 h21) (joinAt (5620380) h28 h30) (joinAt (-6779097) h36 h21) (joinAt (6806445) h28 h19) (joinAt (-7864886) h24 h21) (joinAt (7892234) h28 h35))) (fun h37 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5652287) (5652287) (by decide +kernel) (fun h38 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3453360) (-3453360) (by decide +kernel) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2367571) (-2367571) (by decide +kernel) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h41 =>
      False.elim (zoneLeaf_278 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (6833793) h16 h41) (joinAt (-6820119) h15 h38) (joinAt (5611264) h28 h41) (joinAt (-5583916) h15 h21) (joinAt (4379619) h37 h41) (joinAt (-4361387) h15 h29) (joinAt (3157090) h32 h41) (joinAt (-3138858) h15 h9) (joinAt (2262737) h33 h41) (joinAt (-2244505) h15 h25) h41 h15 (Grid.zero (t 6)) (Grid.zero (t 6)) (joinAt (-1186065) h36 h41) (joinAt (1199739) h15 h40) (joinAt (-2271854) h24 h41) (joinAt (2285528) h15 h39))) (fun h41 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h41 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h41 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h41 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3147974) h41 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h41 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h41 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1190623) h41 h40) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2276412) h41 h39) (refAngle 8) (by decide +kernel)))) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h41 =>
      False.elim (zoneLeaf_279 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (6833793) h16 h41) (joinAt (-6820119) h15 h38) (joinAt (5611264) h28 h41) (joinAt (-5583916) h15 h21) (joinAt (4379619) h37 h41) (joinAt (-4361387) h15 h29) (joinAt (3157090) h32 h41) (joinAt (-3138858) h15 h9) (joinAt (2262737) h33 h41) (joinAt (-2244505) h15 h25) h41 h15 (Grid.zero (t 6)) (Grid.zero (t 6)) (joinAt (-1190623) h40 h41) (joinAt (1204297) h15 h19) (joinAt (-2271854) h24 h41) (joinAt (2285528) h15 h39))) (fun h41 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h41 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h41 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h41 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3147974) h41 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h41 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h41 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1181507) h40 h30) (joinAt (1195181) h41 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2276412) h41 h39) (refAngle 8) (by decide +kernel))))) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2367571) (-2367571) (by decide +kernel) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h41 =>
      False.elim (zoneLeaf_280 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h32 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h41 h36 h40 h39 h35)) (fun h41 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h41 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h41 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h41 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3147974) h41 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h41 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h41 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1190623) h41 h40) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2267296) h39 h30) (joinAt (2280970) h41 h35) (refAngle 8) (by decide +kernel)))) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h41 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h42 =>
      False.elim (zoneLeaf_281 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h32 h41 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h42 h40 h19 h39 h35)) (fun h42 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6829235) h42 h38) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h42 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h42 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h42 h41) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h42 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h42 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1181507) h40 h30) (joinAt (1195181) h42 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2267296) h39 h30) (joinAt (2280970) h42 h35) (refAngle 8) (by decide +kernel)))) (fun h41 =>
      False.elim (zoneLeaf_282 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h41 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h40 h19 h39 h35))))) (fun h38 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3453360) (-3453360) (by decide +kernel) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2367571) (-2367571) (by decide +kernel) (fun h41 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h42 =>
      False.elim (zoneLeaf_283 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h32 h40 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h42 h36 h41 h24 h39)) (fun h42 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6824677) h42 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h42 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h42 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h42 h40) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h42 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h42 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1190623) h42 h41) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2276412) h42 h39) (refAngle 8) (by decide +kernel)))) (fun h41 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h42 =>
      False.elim (zoneLeaf_284 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8024416) h38 h19) (joinAt (-8015300) h41 h34) (joinAt (6806445) h28 h19) (joinAt (-6783655) h41 h21) (joinAt (5574800) h37 h19) (joinAt (-5561126) h41 h29) (joinAt (4352271) h32 h19) (joinAt (-4343155) h41 h40) (joinAt (3457918) h33 h19) (joinAt (-3444244) h41 h25) h19 h41 (joinAt (1204297) h15 h19) (joinAt (-1190623) h41 h42) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1076673) h24 h19) (joinAt (1085789) h41 h39))) (fun h42 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6824677) h42 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h42 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h42 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h42 h40) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h42 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h42 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1181507) h41 h30) (joinAt (1195181) h42 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2276412) h42 h39) (refAngle 8) (by decide +kernel))))) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4425200) (4425200) (by decide +kernel) (fun h41 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6815561) h15 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h15 h41) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4361387) h15 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3161648) h40 h30) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2244505) h15 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2285528) h15 h39) (refAngle 8) (by decide +kernel))) (fun h41 =>
      False.elim (zoneLeaf_285 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (1236203) h38 h21) (joinAt (-1222529) h41 h34) (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-1213413) h37 h21) (joinAt (1231645) h41 h29) (joinAt (-2440500) h40 h21) (joinAt (2454174) h41 h9) (joinAt (-3330295) h33 h21) (joinAt (3348527) h41 h25) h21 h41 (joinAt (-5583916) h15 h21) (joinAt (5611264) h41 h30) (joinAt (-6779097) h36 h21) (joinAt (6797329) h41 h19) (joinAt (-7864886) h24 h21) (joinAt (7878560) h41 h39))))) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2367571) (-2367571) (by decide +kernel) (fun h41 =>
      False.elim (zoneLeaf_286 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h32 h40 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h36 h41 h39 h35)) (fun h41 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1176948) (-1176948) (by decide +kernel) (fun h42 =>
      False.elim (zoneLeaf_287 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8024416) h38 h19) (joinAt (-8015300) h41 h34) (joinAt (6806445) h28 h19) (joinAt (-6783655) h41 h21) (joinAt (5574800) h37 h19) (joinAt (-5561126) h41 h29) (joinAt (4352271) h32 h19) (joinAt (-4343155) h41 h40) (joinAt (3457918) h33 h19) (joinAt (-3444244) h41 h25) h19 h41 (joinAt (1204297) h15 h19) (joinAt (-1190623) h41 h42) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1081231) h39 h19) (joinAt (1090347) h41 h35))) (fun h42 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6824677) h42 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h42 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4370503) h42 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h32 h30) (joinAt (-3152532) h42 h40) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2253621) h42 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h42 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1181507) h41 h30) (joinAt (1195181) h42 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2267296) h39 h30) (joinAt (2280970) h42 h35) (refAngle 8) (by decide +kernel))))) (fun h40 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4425200) (4425200) (by decide +kernel) (fun h41 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6838351) h38 h30) (joinAt (-6815561) h15 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h15 h41) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4388735) h37 h30) (joinAt (-4361387) h15 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3161648) h40 h30) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2244505) h15 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2267296) h39 h30) (joinAt (2290086) h15 h35) (refAngle 8) (by decide +kernel))) (fun h41 =>
      False.elim (zoneLeaf_288 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (2458732) h38 h29) (joinAt (-2445058) h37 h34) (joinAt (1231645) h41 h29) (joinAt (-1213413) h37 h21) (Grid.zero (t 2)) (Grid.zero (t 2)) (joinAt (-1217971) h40 h29) (joinAt (1231645) h37 h9) (joinAt (-2107766) h33 h29) (joinAt (2125998) h37 h25) h29 h37 (joinAt (-4361387) h15 h29) (joinAt (4388735) h37 h30) (joinAt (-5556568) h36 h29) (joinAt (5574800) h37 h19) (joinAt (-6646915) h39 h29) (joinAt (6660589) h37 h35))))))))) (fun h35 =>
      False.elim (zoneLeaf_289 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h32 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h35 h18))) (fun h34 =>
      False.elim (zoneLeaf_290 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h28 h21 h14 h29 h32 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h24 h18)))))) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_291 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h28 h21 h14 h29 h26 h31 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h7 h32 h24 h18)) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_292 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h28 h21 h14 h29 h26 h31 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h18)) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_293 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h26 h31 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h35)) (fun h35 =>
      False.elim (zoneLeaf_294 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h26 h31 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h35 h18))) (fun h34 =>
      False.elim (zoneLeaf_295 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h28 h21 h14 h29 h26 h31 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h18))))) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_296 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8010742) h16 h32) (joinAt (-7974278) h7 h27) (joinAt (6788213) h28 h32) (joinAt (-6751749) h7 h21) (joinAt (5565684) h14 h32) (joinAt (-5529220) h7 h29) (joinAt (4334039) h31 h32) (joinAt (-4306691) h7 h9) (joinAt (3448802) h6 h32) (joinAt (-3412338) h7 h25) h32 h7 (joinAt (1167833) h30 h32) (joinAt (-1131369) h7 h23) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1094905) h24 h32) (joinAt (1131369) h7 h18))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_297 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h31 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h36 h24 h35)) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h37 =>
      False.elim (zoneLeaf_298 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h37 h31 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h36 h19 h24 h35)) (fun h37 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5652287) (5652287) (by decide +kernel) (fun h38 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3453360) (-3453360) (by decide +kernel) (fun h40 =>
      False.elim (zoneLeaf_299 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h31 h39 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h36 h19 h24 h40)) (fun h40 =>
      False.elim (zoneLeaf_300 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h31 h39 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h36 h19 h40 h35))) (fun h39 =>
      False.elim (zoneLeaf_301 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h38 h28 h21 h37 h29 h39 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h36 h19 h24 h35))) (fun h38 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1975584) (1975584) (by decide +kernel) (fun h39 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3453360) (-3453360) (by decide +kernel) (fun h40 =>
      False.elim (zoneLeaf_302 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h31 h39 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h36 h19 h24 h40)) (fun h40 =>
      False.elim (zoneLeaf_303 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h31 h39 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h36 h19 h40 h35))) (fun h39 =>
      False.elim (zoneLeaf_304 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h38 h34 h28 h21 h37 h29 h39 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h36 h19 h24 h35)))))) (fun h35 =>
      False.elim (zoneLeaf_305 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h31 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h35 h18))) (fun h34 =>
      False.elim (zoneLeaf_306 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h28 h21 h14 h29 h31 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h18))) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_307 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8019858) h16 h36) (joinAt (-8001626) h32 h34) (joinAt (6797329) h28 h36) (joinAt (-6769981) h32 h21) (joinAt (5574800) h14 h36) (joinAt (-5547452) h32 h29) (joinAt (4343155) h31 h36) (joinAt (-4324923) h32 h9) (joinAt (3448802) h33 h36) (joinAt (-3430570) h32 h25) h36 h32 (joinAt (1176949) h30 h36) (joinAt (-1149601) h32 h23) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1085789) h24 h36) (joinAt (1104021) h32 h35))) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3202671) (3202671) (by decide +kernel) (fun h37 =>
      False.elim (zoneLeaf_308 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c a0 (joinAt (-1213413) h28 h34) (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-1204297) h14 h21) (joinAt (1231645) h28 h37) (joinAt (-2435942) h31 h21) (joinAt (2463290) h28 h9) (joinAt (-3330295) h33 h21) (joinAt (3357643) h28 h25) h21 h28 (joinAt (-5602148) h30 h21) (joinAt (5638612) h28 h23) (joinAt (-6779097) h36 h21) (joinAt (6806445) h28 h19) (joinAt (-7864886) h24 h21) (joinAt (7892234) h28 h35))) (fun h37 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6861141) h16 h23) (joinAt (-6833793) h30 h34) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5638612) h28 h23) (joinAt (-5602148) h30 h21) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4406967) h37 h23) (joinAt (-4379619) h30 h29) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3184438) h31 h23) (joinAt (-3157090) h30 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2290085) h33 h23) (joinAt (-2262737) h30 h25) (refAngle 4) (by decide +kernel)
            · exact within h23 h30 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1158717) h36 h23) (joinAt (1186065) h30 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2244506) h24 h23) (joinAt (2271854) h30 h35) (refAngle 8) (by decide +kernel))))) (fun h35 =>
      False.elim (zoneLeaf_309 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h34 h28 h21 h14 h29 h31 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h35 h18))) (fun h34 =>
      False.elim (zoneLeaf_310 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h34 h27 h28 h21 h14 h29 h31 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h18))))))) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_311 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h27 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h7 h31 h24 h18)) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_312 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h35 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h24 h34)) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_313 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h28 h21 h29 (joinAt (-3175323) h21 a1) h35 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h36 h24 h34)) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4425200) (4425200) (by decide +kernel) (fun h37 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6815561) h15 h32) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h15 h37) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4379619) h29 h30) (joinAt (-4352271) h15 (joinAt (-3184439) h37 a1)) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h35 h30) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2280969) h6 h30) (joinAt (-2253621) h15 h33) (refAngle 4) (by decide +kernel)
            · exact within h30 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2290086) h15 h34) (refAngle 8) (by decide +kernel))) (fun h37 =>
      False.elim (zoneLeaf_314 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c a0 (joinAt (-1222529) h37 h32) (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-1222529) h29 h21) a1 (joinAt (-2435942) h35 h21) (joinAt (2454174) h37 h9) (joinAt (-3321179) h6 h21) (joinAt (3339411) h37 h33) h21 h37 (joinAt (-5583916) h15 h21) (joinAt (5611264) h37 h30) (joinAt (-6779097) h36 h21) (joinAt (6797329) h37 h19) (joinAt (-7864886) h24 h21) (joinAt (7883118) h37 h34)))))) (fun h34 =>
      False.elim (zoneLeaf_315 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h34 h18))) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h34 =>
      False.elim (zoneLeaf_316 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h34 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h24 h18)) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h35 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2363013) (-2363013) (by decide +kernel) (fun h36 =>
      False.elim (zoneLeaf_317 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h28 h21 h29 (joinAt (-3175323) h21 a1) h34 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h36 h24 h35)) (fun h36 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4425200) (4425200) (by decide +kernel) (fun h37 =>
      (by
            unfold Zone
            intro i
            fin_cases i
            · exact within (joinAt (6842909) h16 h30) (joinAt (-6815561) h15 h32) (refAngle 0) (by decide +kernel)
            · exact within (joinAt (5620380) h28 h30) (joinAt (-5593032) h15 h37) (refAngle 1) (by decide +kernel)
            · exact within (joinAt (4379619) h29 h30) (joinAt (-4352271) h15 (joinAt (-3184439) h37 a1)) (refAngle 2) (by decide +kernel)
            · exact within (joinAt (3166206) h34 h30) (joinAt (-3138858) h15 h9) (refAngle 3) (by decide +kernel)
            · exact within (joinAt (2271853) h33 h30) (joinAt (-2244505) h15 h25) (refAngle 4) (by decide +kernel)
            · exact within h30 h15 (refAngle 5) (by decide +kernel)
            · exact within (Grid.zero (t 6)) (Grid.zero (t 6)) (refAngle 6) (by decide +kernel)
            · exact within (joinAt (-1176949) h36 h30) (joinAt (1204297) h15 h19) (refAngle 7) (by decide +kernel)
            · exact within (joinAt (-2262738) h24 h30) (joinAt (2290086) h15 h35) (refAngle 8) (by decide +kernel))) (fun h37 =>
      False.elim (zoneLeaf_318 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h37 h21 h29 (joinAt (-3175323) h21 a1) h34 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h36 h19 h24 h35)))) (fun h35 =>
      False.elim (zoneLeaf_319 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h28 h21 h29 (joinAt (-3175323) h21 a1) h34 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h35 h18))))) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_320 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h32 h27 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h24 h18)) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h34 =>
      False.elim (zoneLeaf_321 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h32 h27 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h24 h34)) (fun h34 =>
      False.elim (zoneLeaf_322 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h32 h27 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h31 h19 h34 h18)))))) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_323 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h7 h32 h24 h18)) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_324 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h35 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h34)) (fun h35 =>
      False.elim (zoneLeaf_325 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h28 h21 h29 (joinAt (-3175323) h21 a1) h35 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h34))) (fun h34 =>
      False.elim (zoneLeaf_326 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h6 h33 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h34 h18))) (fun h33 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3457918) (-3457918) (by decide +kernel) (fun h34 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h35 =>
      False.elim (zoneLeaf_327 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h35 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h34)) (fun h35 =>
      False.elim (zoneLeaf_328 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h28 h21 h29 (joinAt (-3175323) h21 a1) h35 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h24 h34))) (fun h34 =>
      False.elim (zoneLeaf_329 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h33 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h32 h19 h34 h18))))) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1085789) (1085789) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_330 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h31 h27 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h6 h32 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h7 h19 h24 h18)) (fun h32 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2353897) (-2353897) (by decide +kernel) (fun h33 =>
      False.elim (zoneLeaf_331 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8001626) h31 h33) (joinAt (-7974278) h7 h27) (joinAt (6788213) h28 h33) (joinAt (-6751749) h7 h21) (joinAt (5547452) h29 h33) (joinAt (-5510988) h7 (joinAt (-3175323) h21 a1)) (joinAt (4343155) h26 h33) (joinAt (-4306691) h7 h9) (joinAt (3439686) h32 h33) (joinAt (-3412338) h7 h25) h33 h7 (joinAt (1167833) h30 h33) (joinAt (-1131369) h7 h23) (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-1094905) h24 h33) (joinAt (1131369) h7 h18))) (fun h33 =>
      False.elim (zoneLeaf_332 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h31 h27 h28 h21 h29 (joinAt (-3175323) h21 a1) h26 h9 h32 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h33 h19 h24 h18)))))))) (fun h27 =>
      False.elim (zoneLeaf_333 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h27 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h26 h9 h6 h25 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h19 h24 h18)))) (fun h25 =>
      False.elim (zoneLeaf_334 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h9 h25 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h7 h19 h24 h18)))) (fun h23 =>
      False.elim (zoneLeaf_335 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h9 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h23 a5 h7 h19 h3 h18)))) (fun h21 =>
      False.elim (zoneLeaf_336 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h21 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h19 h3 h18))) (fun h20 =>
      False.elim (zoneLeaf_337 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h20 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h19 h3 h18))) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4416084) (4416084) (by decide +kernel) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-2007490) (2007490) (by decide +kernel) (fun h22 =>
      False.elim (zoneLeaf_338 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h5 h22 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h3 h18)) (fun h22 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h23 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h24 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h25 =>
      False.elim (zoneLeaf_339 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h19 h11 h3 h25)) (fun h25 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5638613) (5638613) (by decide +kernel) (fun h26 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1989258) (1989258) (by decide +kernel) (fun h27 =>
      False.elim (zoneLeaf_340 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h26 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h27 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h19 h11 h25 h18)) (fun h27 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3193555) (3193555) (by decide +kernel) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4434316) (4434316) (by decide +kernel) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_341 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h26 h12 h29 h14 h28 h27 h31 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h19 h11 h25 h18)) (fun h31 =>
      False.elim (zoneLeaf_342 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h26 h12 h29 h14 h28 h31 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h19 h11 h25 h18))) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_343 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h26 h12 h29 h14 h28 h27 h31 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h19 h11 h25 h18)) (fun h31 =>
      False.elim (zoneLeaf_344 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h26 h12 h29 h14 h28 h31 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h19 h11 h25 h18)))) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_345 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h29 h21 h14 h28 h27 h32 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h19 h11 h25 h18)) (fun h32 =>
      False.elim (zoneLeaf_346 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h31 h29 h21 h14 h28 h32 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h19 h11 h25 h18))) (fun h31 =>
      False.elim (zoneLeaf_347 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h31 h26 h29 h21 h14 h28 h27 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h30 h19 h11 h25 h18))) (fun h30 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1980142) (1980142) (by decide +kernel) (fun h31 =>
      False.elim (zoneLeaf_348 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h26 h29 h21 h14 h28 h27 h31 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h19 h11 h25 h18)) (fun h31 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h32 =>
      False.elim (zoneLeaf_349 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h32 h29 h21 h14 h28 h31 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h19 h11 h25 h18)) (fun h32 =>
      False.elim (zoneLeaf_350 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h32 h26 h29 h21 h14 h28 h31 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h30 h23 h19 h11 h25 h18)))))) (fun h28 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h30 =>
      False.elim (zoneLeaf_351 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h30 (joinAt (4434316) a1 h28) h21 h28 (joinAt (-3175323) h21 a1) h27 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h19 h11 h25 h18)) (fun h30 =>
      False.elim (zoneLeaf_352 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h30 h26 (joinAt (4434316) a1 h28) h21 h28 (joinAt (-3175323) h21 a1) h27 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h29 h19 h11 h25 h18))) (fun h29 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5647729) (5647729) (by decide +kernel) (fun h30 =>
      False.elim (zoneLeaf_353 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h30 (joinAt (4434316) a1 h28) h21 h28 (joinAt (-3175323) h21 a1) h27 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h19 h11 h25 h18)) (fun h30 =>
      False.elim (zoneLeaf_354 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h30 h26 (joinAt (4434316) a1 h28) h21 h28 (joinAt (-3175323) h21 a1) h27 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h29 h23 h19 h11 h25 h18)))))) (fun h26 =>
      False.elim (zoneLeaf_355 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h26 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h9 h6 h24 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h19 h11 h25 h18)))) (fun h24 =>
      False.elim (zoneLeaf_356 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h9 h24 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 h23 h19 h11 h3 h18))) (fun h23 =>
      False.elim (zoneLeaf_357 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h21 h14 (joinAt (-3175323) h21 a1) h22 h9 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h23 a5 h19 h11 h3 h18)))) (fun h21 =>
      False.elim (zoneLeaf_358 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h21 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h6 h20 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h3 h18))) (fun h20 =>
      False.elim (zoneLeaf_359 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h20 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h3 h18)))) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h19 =>
      False.elim (zoneLeaf_360 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h6 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h19 h18 h13)) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4416084) (4416084) (by decide +kernel) (fun h20 =>
      False.elim (zoneLeaf_361 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 h20 h14 (joinAt (-3175323) h20 a1) h5 h9 h6 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h18 h13)) (fun h20 =>
      False.elim (zoneLeaf_362 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h20 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h6 h17 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h19 h11 h18 h13))))) (fun h17 =>
      False.elim (zoneLeaf_363 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h16 h0 h12 (joinAt (-4379619) h0 a0) h14 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h17 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h15 a5 h7 h11 h3 h13)))))) (fun h13 =>
      False.elim (zoneLeaf_364 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 h12 (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 h11 h13 h8)))) (fun h11 =>
      False.elim (zoneLeaf_365 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h10 h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 h9 h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h11) a5 h11 (joinAt (2481522) a5 a6) h3 h8)))) (fun h9 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2408593) (-2408593) (by decide +kernel) (fun h10 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3503498) (-3503498) (by decide +kernel) (fun h11 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1167832) (-1167832) (by decide +kernel) (fun h12 =>
      False.elim (zoneLeaf_366 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) h12 h7 h10 h3 h11)) (fun h12 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1021977) (1021977) (by decide +kernel) (fun h13 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5656845) (5656845) (by decide +kernel) (fun h14 =>
      False.elim (zoneLeaf_367 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h14 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4416084) h14 a0) (joinAt (3211787) a2 h9) (joinAt (-3175323) (joinAt (-4416084) h14 a0) a1) h9 (joinAt (-1934562) (joinAt (-3175323) (joinAt (-4416084) h14 a0) a1) a2) h6 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h10 h3 h11)) (fun h14 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3467034) (-3467034) (by decide +kernel) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4416084) (4416084) (by decide +kernel) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5638613) (5638613) (by decide +kernel) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h21 =>
      False.elim (zoneLeaf_368 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h7 h16 h3 h21)) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h22 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3193555) (3193555) (by decide +kernel) (fun h23 =>
      False.elim (zoneLeaf_369 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) h23 h9 (joinAt (-1952794) h23 a2) h6 h22 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h7 h16 h21 h15)) (fun h23 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1186064) (-1186064) (by decide +kernel) (fun h24 =>
      False.elim (zoneLeaf_370 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4434316) a1 h23) h17 h23 (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h22 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h24 h7 h16 h21 h15)) (fun h24 =>
      False.elim (zoneLeaf_371 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4434316) a1 h23) h17 h23 (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h22 (Grid.zero (t 5)) (Grid.zero (t 5)) h24 h19 h7 h16 h21 h15)))) (fun h22 =>
      False.elim (zoneLeaf_372 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h22 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h7 h16 h21 h15)))) (fun h20 =>
      False.elim (zoneLeaf_373 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h20 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h7 h16 h3 h15))) (fun h19 =>
      False.elim (zoneLeaf_374 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h19 a5 h7 h16 h3 h15))) (fun h18 =>
      False.elim (zoneLeaf_375 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h18 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h16 h3 h15))) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3175323) (3175323) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h20 =>
      False.elim (zoneLeaf_376 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) h19 h9 (joinAt (-1934562) h19 a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h20 h7 h16 h3 h15)) (fun h20 =>
      False.elim (zoneLeaf_377 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) h19 h9 (joinAt (-1934562) h19 a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h20 a5 h7 h16 h3 h15))) (fun h19 =>
      False.elim (zoneLeaf_378 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) h19 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h16 h3 h15))) (fun h18 =>
      False.elim (zoneLeaf_379 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h18 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h16 h3 h15)))) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4416084) (4416084) (by decide +kernel) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 0) (-5638613) (5638613) (by decide +kernel) (fun h20 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 8) (3448802) (-3448802) (by decide +kernel) (fun h21 =>
      False.elim (zoneLeaf_380 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h16 h10 h3 h21)) (fun h21 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1076673) (1076673) (by decide +kernel) (fun h22 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3193555) (3193555) (by decide +kernel) (fun h23 =>
      False.elim (zoneLeaf_381 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) h23 h9 (joinAt (-1952794) h23 a2) h6 h22 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h16 h10 h21 h15)) (fun h23 =>
      False.elim (zoneLeaf_382 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4434316) a1 h23) h17 h23 (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h22 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h16 h10 h21 h15))) (fun h22 =>
      False.elim (zoneLeaf_383 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h20 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h22 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h16 h10 h21 h15)))) (fun h20 =>
      False.elim (zoneLeaf_384 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h20 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h19 h16 h10 h3 h15))) (fun h19 =>
      False.elim (zoneLeaf_385 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h19 a5 h16 h10 h3 h15))) (fun h18 =>
      False.elim (zoneLeaf_386 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h18 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h16 h10 h3 h15))) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 4) (-1058441) (1058441) (by decide +kernel) (fun h18 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 2) (-3175323) (3175323) (by decide +kernel) (fun h19 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 6) (1204296) (-1204296) (by decide +kernel) (fun h20 =>
      False.elim (zoneLeaf_387 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) h19 h9 (joinAt (-1934562) h19 a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 h20 h16 h10 h3 h15)) (fun h20 =>
      False.elim (zoneLeaf_388 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (6897606) h14 a5) (joinAt (-6824676) h20 h0) (joinAt (5656845) h17 a5) (joinAt (-5583915) h20 (joinAt (-4379619) h0 a0)) (joinAt (4452548) (joinAt (3211787) a2 h9) a5) (joinAt (-4379619) h20 h19) (joinAt (3211787) h9 a5) (joinAt (-3138858) h20 (joinAt (-1934562) h19 a2)) (joinAt (2335666) h6 a5) (joinAt (-2262737) h20 h18) a5 h20 (Grid.zero (t 6)) (Grid.zero (t 6)) (joinAt (-1131368) h16 a5) (joinAt (1204297) h20 h10) (joinAt (-2189809) h3 a5) (joinAt (2262738) h20 h15)))) (fun h19 =>
      False.elim (zoneLeaf_389 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) h19 (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h18 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h16 h10 h3 h15))) (fun h18 =>
      False.elim (zoneLeaf_390 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h18 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h16 h10 h3 h15))))) (fun h15 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 7) (2372129) (-2372129) (by decide +kernel) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4416084) (4416084) (by decide +kernel) (fun h17 =>
      False.elim (zoneLeaf_391 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h16 h15 h11)) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1934562) (1934562) (by decide +kernel) (fun h18 =>
      False.elim (zoneLeaf_392 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 h18 h6 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h16 h15 h11)) (fun h18 =>
      False.elim (zoneLeaf_393 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3175323) a2 h18) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h18 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h16 h15 h11)))) (fun h16 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 1) (-4416084) (4416084) (by decide +kernel) (fun h17 =>
      False.elim (zoneLeaf_394 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) h17 (joinAt (3211787) a2 h9) (joinAt (-3175323) h17 a1) h9 (joinAt (-1934562) (joinAt (-3175323) h17 a1) a2) h6 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h16 h10 h15 h11)) (fun h17 =>
      forkAt (p:=Zone t) (a:=t 5) (b:=t 3) (-1934562) (1934562) (by decide +kernel) (fun h18 =>
      False.elim (zoneLeaf_395 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 h18 h6 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h16 h10 h15 h11)) (fun h18 =>
      False.elim (zoneLeaf_396 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c h14 h0 h17 (joinAt (-4379619) h0 a0) (joinAt (3175323) a2 h18) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h18 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h13 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h16 h10 h15 h11))))))) (fun h13 =>
      False.elim (zoneLeaf_397 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h13 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) h12 a5 h7 h10 h3 h11)))) (fun h11 =>
      False.elim (zoneLeaf_398 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 h10 h11 h8))) (fun h10 =>
      False.elim (zoneLeaf_399 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5693309) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h9) h0 (joinAt (4452548) (joinAt (2481522) a1 a2) h9) (joinAt (-4379619) h0 a0) (joinAt (3211787) a2 h9) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h9 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1167832) a6 h10) a5 h10 (joinAt (2481522) a5 a6) h3 h8)))) (fun h8 =>
      False.elim (zoneLeaf_400 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5766237) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h5) h0 (joinAt (4525476) (joinAt (2481522) a1 a2) h5) (joinAt (-4379619) h0 a0) (joinAt (3284715) a2 h5) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h5 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h6 h4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1094904) a6 h7) a5 h7 (joinAt (2481522) a5 a6) h8 (joinAt (3722283) (joinAt (2481522) a5 a6) a7))))))) (fun h4 =>
      False.elim (zoneLeaf_401 strict t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5912093) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) h2) h0 (joinAt (4671332) (joinAt (2481522) a1 a2) h2) (joinAt (-4379619) h0 a0) (joinAt (3430571) a2 h2) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) h2 (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) h4 (joinAt (-657336) (joinAt (-1898097) (joinAt (-3138858) (joinAt (-4379619) h0 a0) a1) a2) a3) (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-949048) (joinAt (2481522) a6 a7) h3) a5 (joinAt (-2189809) a7 h3) (joinAt (2481522) a5 a6) h3 (joinAt (3722283) (joinAt (2481522) a5 a6) a7)))))))
  intro i
  fin_cases i
  · exact L0
  · exact R8
  · exact L1
  · exact R0
  · exact L2
  · exact R1
  · exact L3
  · exact R2
  · exact L4
  · exact R3
  · exact L5
  · exact R4
  · exact L6
  · exact R5
  · exact L7
  · exact R6
  · exact L8
  · exact R7
  · exact f0a
  · exact f0b
  · exact f0c
  · exact f1a
  · exact f1b
  · exact f1c
  · exact f2a
  · exact f2b
  · exact f2c
  · exact f3a
  · exact f3b
  · exact f3c
  · exact f4a
  · exact f4b
  · exact f4c
  · exact f5a
  · exact f5b
  · exact f5c
  · exact f6a
  · exact f6b
  · exact f6c
  · exact f7a
  · exact f7b
  · exact f7c
  · exact f8a
  · exact f8b
  · exact f8c
  · exact f9a
  · exact f9b
  · exact f9c
  · exact f10a
  · exact f10b
  · exact f10c
#print axioms localized
end DiskCover.Plantri.Grid
