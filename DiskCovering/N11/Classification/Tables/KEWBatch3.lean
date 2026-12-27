import DiskCovering.N11.Classification.Tables.ELBatch5
import DiskCovering.Certificates.MapDecode
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

def row25197 := (Cert.decode 11 "11 bcdef,agc,abghijed,ace,adcjkf,ae,bhc,cgi,chj,cike,ej").mesh
theorem reject25197 : ¬FeasibleBelow limit row25197 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 6, 7, 8, 9, 10, 4, 5, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 6) ≤ s at L2
  change d (pt (t 3)) (z 6) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 7) ≤ s at L3
  change d (pt (t 4)) (z 7) ≤ s at R3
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
  change d (pt (t 7)) (z 4) ≤ s at L7
  change d (pt (t 8)) (z 4) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 5) ≤ s at L8
  change d (pt (t 9)) (z 5) ≤ s at R8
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
  have short5_8 := Grid.shortcut w lt (by decide +kernel) L5 R7 (by unfold unit at *; linarith only [lap,pi_pos,A5,A6,A7])
  have c5_7 : B (t 5) (t 8) (2748011) := by unfold B unit; unfold unit at short5_8; push_cast; linarith only [lap,short5_8]
  have wrap7 : d (pt (t 1+2*π)) (z 0) ≤ s := by rw [wrap]; exact R0
  have short7_1 := Grid.shortcut w lt (by decide +kernel) L7 wrap7 (by unfold unit at *; linarith only [lap,pi_pos,A7,A8,A0])
  have c7_0 : B (t 7) (t 1) (-7251989) := by unfold B unit; unfold unit at short7_1; push_cast; linarith only [lap,short7_1]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (0, 4, 5) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (1, 6, 2) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 4, 3) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (2, 9, 4) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (2, 6, 7) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (2, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (2, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (4, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25197_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (3722283) (joinAt (2481522) a0 a1) a2) (joinAt (-3529706) (joinAt (5229533) (joinAt (2481522) a3 a4) c5_7) a8) (joinAt (2481522) a1 a2) (joinAt (-2288945) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) c7_0) a2 (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-6011228) c7_0 a1)) (Grid.zero (t 3)) (Grid.zero (t 3)) (joinAt (-1048184) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2)) a3 (joinAt (-2288945) (joinAt (2481522) a5 a6) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2)) (joinAt (2481522) a3 a4) (joinAt (-3529706) a6 (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) (joinAt (5229533) (joinAt (2481522) a3 a4) c5_7)

def row25298 := (Cert.decode 11 "11 bc,adefc,abfgh,be,bdif,beijkhgc,cfh,cgfk,ejf,fik,fjh").mesh
theorem reject25298 : ¬FeasibleBelow limit row25298 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 3, 4, 8, 9, 10, 7, 2, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 3) ≤ s at L2
  change d (pt (t 3)) (z 3) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 4) ≤ s at L3
  change d (pt (t 4)) (z 4) ≤ s at R3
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
  change d (pt (t 8)) (z 2) ≤ s at L8
  change d (pt (t 9)) (z 2) ≤ s at R8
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
  have short1_4 := Grid.shortcut w lt (by decide +kernel) L1 R3 (by unfold unit at *; linarith only [lap,pi_pos,A1,A2,A3])
  have c1_3 : B (t 1) (t 4) (2748011) := by unfold B unit; unfold unit at short1_4; push_cast; linarith only [lap,short1_4]
  have wrap8 : d (pt (t 2+2*π)) (z 1) ≤ s := by rw [wrap]; exact R1
  have short8_2 := Grid.shortcut w lt (by decide +kernel) L8 wrap8 (by unfold unit at *; linarith only [lap,pi_pos,A8,A0,A1])
  have c8_1 : B (t 8) (t 2) (-7251989) := by unfold B unit; unfold unit at short8_2; push_cast; linarith only [lap,short8_2]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (1, 5, 2) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (1, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (1, 4, 5) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 5, 6) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 6, 7) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (4, 8, 5) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (5, 7, 6) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (5, 10, 7) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (5, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (5, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25298_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8951816) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) a0 c1_3) a4) a5) a6) a7) a8 (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c1_3 a4) a5) a6) a7) (joinAt (-7518478) a8 a0) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) c8_1 (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-6011228) c8_1 a2) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-4770467) (joinAt (-7518478) a8 a0) c1_3) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-7518478) a8 a0) c1_3) a4) (joinAt (2481522) a6 a7) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-7518478) a8 a0) c1_3) a4) a5) a7 (joinAt (-1048184) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-7518478) a8 a0) c1_3) a4) a5) a6) (Grid.zero (t 8)) (Grid.zero (t 8))

def row25344 := (Cert.decode 11 "11 bcdef,ac,abgd,acghijke,adkf,ae,chd,dgji,dhj,dihk,dje").mesh
theorem reject25344 : ¬FeasibleBelow limit row25344 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 6, 7, 9, 10, 4, 5, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 2) ≤ s at L2
  change d (pt (t 3)) (z 2) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 6) ≤ s at L3
  change d (pt (t 4)) (z 6) ≤ s at R3
  obtain ⟨A4,O4,L4,R4⟩ := parts 4 (by decide)
  change d (pt (t 4)) (z 7) ≤ s at L4
  change d (pt (t 5)) (z 7) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 9) ≤ s at L5
  change d (pt (t 6)) (z 9) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 10) ≤ s at L6
  change d (pt (t 7)) (z 10) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 4) ≤ s at L7
  change d (pt (t 8)) (z 4) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 5) ≤ s at L8
  change d (pt (t 9)) (z 5) ≤ s at R8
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
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  have wrap7 : d (pt (t 1+2*π)) (z 0) ≤ s := by rw [wrap]; exact R0
  have short7_1 := Grid.shortcut w lt (by decide +kernel) L7 wrap7 (by unfold unit at *; linarith only [lap,pi_pos,A7,A8,A0])
  have c7_0 : B (t 7) (t 1) (-7251989) := by unfold B unit; unfold unit at short7_1; push_cast; linarith only [lap,short7_1]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (0, 4, 5) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 6, 3) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 10, 4) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (3, 9, 10) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (7, 9, 8) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25344_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) (joinAt (-5036956) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) (joinAt (-4770467) (joinAt (2481522) a5 a6) c7_0) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-3529706) (joinAt (2481522) a5 a6) (joinAt (-6011228) c7_0 a1)) (joinAt (2481522) a3 a4) (joinAt (-2288945) (joinAt (2481522) a5 a6) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2)) a4 (joinAt (-1048184) (joinAt (2481522) a5 a6) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) a3)) (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-1048184) a6 (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) a3) a4)) a5 (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) a3) a4) (joinAt (2481522) a5 a6) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a8 c0_2) a3) a4) (joinAt (3722283) (joinAt (2481522) a5 a6) a7)

def row25390 := (Cert.decode 11 "11 bcde,afgc,abghijed,ace,adcj,bg,bfkhc,cgki,chj,cie,gh").mesh
theorem reject25390 : ¬FeasibleBelow limit row25390 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 5, 6, 10, 7, 8, 9, 4, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 5) ≤ s at L2
  change d (pt (t 3)) (z 5) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 6) ≤ s at L3
  change d (pt (t 4)) (z 6) ≤ s at R3
  obtain ⟨A4,O4,L4,R4⟩ := parts 4 (by decide)
  change d (pt (t 4)) (z 10) ≤ s at L4
  change d (pt (t 5)) (z 10) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 7) ≤ s at L5
  change d (pt (t 6)) (z 7) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 8) ≤ s at L6
  change d (pt (t 7)) (z 8) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 9) ≤ s at L7
  change d (pt (t 8)) (z 9) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 4) ≤ s at L8
  change d (pt (t 9)) (z 4) ≤ s at R8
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
  have short1_4 := Grid.shortcut w lt (by decide +kernel) L1 R3 (by unfold unit at *; linarith only [lap,pi_pos,A1,A2,A3])
  have c1_3 : B (t 1) (t 4) (2748011) := by unfold B unit; unfold unit at short1_4; push_cast; linarith only [lap,short1_4]
  have short3_6 := Grid.shortcut w lt (by decide +kernel) L3 R5 (by unfold unit at *; linarith only [lap,pi_pos,A3,A4,A5])
  have c3_5 : B (t 3) (t 6) (2748011) := by unfold B unit; unfold unit at short3_6; push_cast; linarith only [lap,short3_6]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (1, 6, 2) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (1, 5, 6) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 4, 3) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (2, 9, 4) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (2, 6, 7) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (2, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (2, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (6, 10, 7) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25390_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-1048184) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (2481522) a1 a2) c3_5) a6) a7) a8) a0 (joinAt (-2288945) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) a2 c3_5) a6) a7) a8) (joinAt (2481522) a0 a1) (joinAt (-3529706) (joinAt (5229533) (joinAt (3988772) c3_5 a6) a7) a8) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) (joinAt (-3796195) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8) (joinAt (3988772) a0 c1_3) (joinAt (-5036956) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (5229533) (joinAt (3988772) a0 c1_3) a4) (joinAt (-6277717) (joinAt (2481522) a6 a7) a8) (joinAt (6470294) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) c3_5) (joinAt (-7518478) a7 a8) (joinAt (7711055) (joinAt (6470294) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) c3_5) a6) a8 (joinAt (8951816) (joinAt (7711055) (joinAt (6470294) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) c3_5) a6) a7)

def row25400 := (Cert.decode 11 "11 bcde,ac,abfd,acfge,adgh,cigd,dfijkhe,egk,fjg,gik,gjh").mesh
theorem reject25400 : ¬FeasibleBelow limit row25400 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 5, 8, 9, 10, 7, 4, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 2) ≤ s at L2
  change d (pt (t 3)) (z 2) ≤ s at R2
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
  change d (pt (t 8)) (z 4) ≤ s at L8
  change d (pt (t 9)) (z 4) ≤ s at R8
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
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 5, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (3, 6, 4) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (4, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (5, 8, 6) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (6, 10, 7) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (6, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (6, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25400_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c c0_2 (joinAt (-2555434) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) (joinAt (2481522) a1 a2) (joinAt (-1314673) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-7518478) a8 a0)) a2 (joinAt (-73912) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (Grid.zero (t 3)) (Grid.zero (t 3)) (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-6011228) a8 c0_2)) a3 (joinAt (-2288945) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-6011228) a8 c0_2)) (joinAt (2481522) a3 a4) (joinAt (-3529706) (joinAt (2481522) a6 a7) (joinAt (-6011228) a8 c0_2)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-4770467) a7 (joinAt (-6011228) a8 c0_2)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-6011228) a8 c0_2) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7)

def row25427 := (Cert.decode 11 "11 bcdef,ac,abgd,acghe,adhijkf,aek,chd,dgie,ehj,eik,ejf").mesh
theorem reject25427 : ¬FeasibleBelow limit row25427 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 6, 7, 8, 9, 10, 5, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 2) ≤ s at L2
  change d (pt (t 3)) (z 2) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 6) ≤ s at L3
  change d (pt (t 4)) (z 6) ≤ s at R3
  obtain ⟨A4,O4,L4,R4⟩ := parts 4 (by decide)
  change d (pt (t 4)) (z 7) ≤ s at L4
  change d (pt (t 5)) (z 7) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 8) ≤ s at L5
  change d (pt (t 6)) (z 8) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 9) ≤ s at L6
  change d (pt (t 7)) (z 9) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 10) ≤ s at L7
  change d (pt (t 8)) (z 10) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 5) ≤ s at L8
  change d (pt (t 9)) (z 5) ≤ s at R8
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
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (0, 4, 5) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 6, 3) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 7, 4) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (4, 10, 5) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (4, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (4, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (4, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25427_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c c0_2 (joinAt (-2555434) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) (joinAt (2481522) a1 a2) (joinAt (-1314673) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-7518478) a8 a0)) a2 (joinAt (-73912) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (Grid.zero (t 3)) (Grid.zero (t 3)) (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-6011228) a8 c0_2)) a3 (joinAt (-2288945) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-6011228) a8 c0_2)) (joinAt (2481522) a3 a4) (joinAt (-3529706) (joinAt (2481522) a6 a7) (joinAt (-6011228) a8 c0_2)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-4770467) a7 (joinAt (-6011228) a8 c0_2)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-6011228) a8 c0_2) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7)

def row25439 := (Cert.decode 11 "11 bcdef,agc,abghd,achijke,adkf,ae,bhc,cgid,dhj,dik,dje").mesh
theorem reject25439 : ¬FeasibleBelow limit row25439 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 6, 7, 8, 9, 10, 4, 5, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 6) ≤ s at L2
  change d (pt (t 3)) (z 6) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 7) ≤ s at L3
  change d (pt (t 4)) (z 7) ≤ s at R3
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
  change d (pt (t 7)) (z 4) ≤ s at L7
  change d (pt (t 8)) (z 4) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 5) ≤ s at L8
  change d (pt (t 9)) (z 5) ≤ s at R8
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
  have wrap7 : d (pt (t 1+2*π)) (z 0) ≤ s := by rw [wrap]; exact R0
  have short7_1 := Grid.shortcut w lt (by decide +kernel) L7 wrap7 (by unfold unit at *; linarith only [lap,pi_pos,A7,A8,A0])
  have c7_0 : B (t 7) (t 1) (-7251989) := by unfold B unit; unfold unit at short7_1; push_cast; linarith only [lap,short7_1]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (0, 4, 5) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (1, 6, 2) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 7, 3) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (2, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 10, 4) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (3, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25439_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (2481522) a0 a1) (joinAt (-1314673) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) a8) a1 (joinAt (-1048184) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) c7_0) (Grid.zero (t 2)) (Grid.zero (t 2)) (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-6011228) c7_0 a1)) a2 (joinAt (-2288945) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) (joinAt (-6011228) c7_0 a1)) (joinAt (2481522) a2 a3) (joinAt (-3529706) (joinAt (2481522) a5 a6) (joinAt (-6011228) c7_0 a1)) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-4770467) a6 (joinAt (-6011228) c7_0 a1)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) (joinAt (-6011228) c7_0 a1) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7)

def row25451 := (Cert.decode 11 "11 bcde,afc,abfgd,acghije,adjk,bgc,cfhd,dgi,dhj,dike,ej").mesh
theorem reject25451 : ¬FeasibleBelow limit row25451 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 5, 6, 7, 8, 9, 10, 4, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 5) ≤ s at L2
  change d (pt (t 3)) (z 5) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 6) ≤ s at L3
  change d (pt (t 4)) (z 6) ≤ s at R3
  obtain ⟨A4,O4,L4,R4⟩ := parts 4 (by decide)
  change d (pt (t 4)) (z 7) ≤ s at L4
  change d (pt (t 5)) (z 7) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 8) ≤ s at L5
  change d (pt (t 6)) (z 8) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 9) ≤ s at L6
  change d (pt (t 7)) (z 9) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 10) ≤ s at L7
  change d (pt (t 8)) (z 10) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 4) ≤ s at L8
  change d (pt (t 9)) (z 4) ≤ s at R8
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
  have short6_0 := Grid.shortcut w lt (by decide +kernel) L6 R8 (by unfold unit at *; linarith only [lap,pi_pos,A6,A7,A8])
  have c6_8 : B (t 6) (t 0) (-7251989) := by unfold B unit; unfold unit at short6_0; push_cast; linarith only [lap,short6_0]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (1, 5, 2) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 6, 3) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 9, 4) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (4, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25451_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (2481522) a0 a1) (joinAt (-2288945) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) c6_8) a1 (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) (joinAt (-6011228) c6_8 a0)) (Grid.zero (t 2)) (Grid.zero (t 2)) (joinAt (-1048184) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-4770467) (joinAt (-6011228) c6_8 a0) a1)) a2 (joinAt (-2288945) (joinAt (2481522) a4 a5) (joinAt (-4770467) (joinAt (-6011228) c6_8 a0) a1)) (joinAt (2481522) a2 a3) (joinAt (-3529706) a5 (joinAt (-4770467) (joinAt (-6011228) c6_8 a0) a1)) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-4770467) (joinAt (-6011228) c6_8 a0) a1) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) (joinAt (-5036956) a7 (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7)

def row25464 := (Cert.decode 11 "11 bcde,ac,abfd,acfghie,adi,cgd,dfjh,dgjki,dhke,gkh,hji").mesh
theorem reject25464 : ¬FeasibleBelow limit row25464 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 5, 6, 9, 10, 8, 4, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=9) w lt v (by decide +kernel)
    (by unfold v; decide +kernel) (by unfold v; decide +kernel)
  obtain ⟨A0,O0,L0,R0⟩ := parts 0 (by decide)
  change d (pt (t 0)) (z 0) ≤ s at L0
  change d (pt (t 1)) (z 0) ≤ s at R0
  obtain ⟨A1,O1,L1,R1⟩ := parts 1 (by decide)
  change d (pt (t 1)) (z 1) ≤ s at L1
  change d (pt (t 2)) (z 1) ≤ s at R1
  obtain ⟨A2,O2,L2,R2⟩ := parts 2 (by decide)
  change d (pt (t 2)) (z 2) ≤ s at L2
  change d (pt (t 3)) (z 2) ≤ s at R2
  obtain ⟨A3,O3,L3,R3⟩ := parts 3 (by decide)
  change d (pt (t 3)) (z 5) ≤ s at L3
  change d (pt (t 4)) (z 5) ≤ s at R3
  obtain ⟨A4,O4,L4,R4⟩ := parts 4 (by decide)
  change d (pt (t 4)) (z 6) ≤ s at L4
  change d (pt (t 5)) (z 6) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 9) ≤ s at L5
  change d (pt (t 6)) (z 9) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 10) ≤ s at L6
  change d (pt (t 7)) (z 10) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 8) ≤ s at L7
  change d (pt (t 8)) (z 8) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 4) ≤ s at L8
  change d (pt (t 9)) (z 4) ≤ s at R8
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
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 5, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (3, 8, 4) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (6, 9, 7) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (7, 10, 8) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (7, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf25464_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-73912) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) a7) a8) a0 (joinAt (-1314673) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) a8) (joinAt (2481522) a0 a1) (joinAt (-2555434) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) c0_2 (joinAt (-3796195) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8) (joinAt (3988772) c0_2 a3) (joinAt (-5036956) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) (joinAt (-6277717) (joinAt (2481522) a6 a7) a8) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) (joinAt (-7518478) a7 a8) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) a8 (joinAt (8951816) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) a7)

end DiskCover.Plantri.Grid
