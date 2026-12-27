import DiskCovering.N11.Classification.Tables.ELBatch4
import DiskCovering.Certificates.MapDecode
import DiskCovering.N11.Classification.Tables.ELBatch5
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

def row24815 := (Cert.decode 11 "11 bcdef,agc,abghijkd,acke,adf,ae,bhc,cgi,chj,cik,cjd").mesh
theorem reject24815 : ¬FeasibleBelow limit row24815 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 6, 7, 8, 9, 10, 3, 4, 5, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=10) w lt v (by decide +kernel)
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
  change d (pt (t 7)) (z 3) ≤ s at L7
  change d (pt (t 8)) (z 3) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 4) ≤ s at L8
  change d (pt (t 9)) (z 4) ≤ s at R8
  obtain ⟨A9,O9,L9,R9⟩ := parts 9 (by decide)
  change d (pt (t 9)) (z 5) ≤ s at L9
  change d (pt (t 10)) (z 5) ≤ s at R9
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
  have a8 : B (t 8) (t 9) (1240761) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have b8 : B (t 9) (t 8) (0) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have a9 : B (t 9) (t 0) (-8759239) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have b9 : B (t 0) (t 9) (10000000) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have wrap7 : d (pt (t 1+2*π)) (z 0) ≤ s := by rw [wrap]; exact R0
  have short7_1 := Grid.shortcut w lt (by decide +kernel) L7 wrap7 (by unfold unit at *; linarith only [lap,pi_pos,A7,A8,A9,A0])
  have c7_0 : B (t 7) (t 1) (-7251989) := by unfold B unit; unfold unit at short7_1; push_cast; linarith only [lap,short7_1]
  have wrap8 : d (pt (t 1+2*π)) (z 0) ≤ s := by rw [wrap]; exact R0
  have short8_1 := Grid.shortcut w lt (by decide +kernel) L8 wrap8 (by unfold unit at *; linarith only [lap,pi_pos,A8,A9,A0])
  have c8_0 : B (t 8) (t 1) (-7251989) := by unfold B unit; unfold unit at short8_1; push_cast; linarith only [lap,short8_1]
  rw [lap,wrap] at R9
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (0, 4, 5) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (1, 6, 2) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 10, 3) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (2, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (2, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (2, 8, 9) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (2, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9][i]?.getD 0
  exact leaf24815_0 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) a4) a5) a6) (joinAt (-7251989) c7_0 b0) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) c7_0 (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) (joinAt (-6011228) c7_0 a1) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) a3) (joinAt (2481522) a5 a6) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) a3) a4) a6 (joinAt (-1048184) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c7_0 a1) a2) a3) a4) a5) (Grid.zero (t 7)) (Grid.zero (t 7)) b7 a7 (joinAt (-73912) (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a9 a0) a1) a2) a3) a4) a5) a6) (joinAt (2481522) a7 a8)

def row24832 := (Cert.decode 11 "11 bcd,aec,abefghid,aci,bjkfc,cekjg,cfh,cgi,chd,efk,ejf").mesh
theorem reject24832 : ¬FeasibleBelow limit row24832 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 4, 9, 5, 6, 7, 8, 3, 0] : List (Fin 11))[i]?.getD 0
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
  change d (pt (t 3)) (z 9) ≤ s at L3
  change d (pt (t 4)) (z 9) ≤ s at R3
  obtain ⟨A4,O4,L4,R4⟩ := parts 4 (by decide)
  change d (pt (t 4)) (z 5) ≤ s at L4
  change d (pt (t 5)) (z 5) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 6) ≤ s at L5
  change d (pt (t 6)) (z 6) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 7) ≤ s at L6
  change d (pt (t 7)) (z 7) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 8) ≤ s at L7
  change d (pt (t 8)) (z 8) ≤ s at R7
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
  have short2_5 := Grid.shortcut w lt (by decide +kernel) L2 R4 (by unfold unit at *; linarith only [lap,pi_pos,A2,A3,A4])
  have c2_4 : B (t 2) (t 5) (2748011) := by unfold B unit; unfold unit at short2_5; push_cast; linarith only [lap,short2_5]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (1, 4, 2) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 8, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 4, 5) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (2, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (2, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (4, 10, 5) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (4, 9, 10) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (5, 10, 9) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf24832_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (2481522) a0 a1) (joinAt (-2288945) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c2_4 a5) a6) a7) a8) a1 (joinAt (-1048184) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c2_4 a5) a6) a7) (joinAt (-7518478) a8 a0)) (Grid.zero (t 2)) (Grid.zero (t 2)) (joinAt (-73912) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) a2 (joinAt (-1314673) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (2481522) a2 a3) (joinAt (-2555434) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) c2_4 (joinAt (-3796195) (joinAt (2481522) a6 a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (3988772) c2_4 a5) (joinAt (-5036956) a7 (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (5229533) (joinAt (3988772) c2_4 a5) a6) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c2_4 a5) a6) a7)

def row24836 := (Cert.decode 11 "11 bcdef,ac,abgd,acghijke,adkf,ae,chd,dgi,dhj,dik,dje").mesh
theorem reject24836 : ¬FeasibleBelow limit row24836 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 6, 7, 8, 9, 10, 4, 5, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=10) w lt v (by decide +kernel)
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
  change d (pt (t 8)) (z 4) ≤ s at L8
  change d (pt (t 9)) (z 4) ≤ s at R8
  obtain ⟨A9,O9,L9,R9⟩ := parts 9 (by decide)
  change d (pt (t 9)) (z 5) ≤ s at L9
  change d (pt (t 10)) (z 5) ≤ s at R9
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
  have a8 : B (t 8) (t 9) (1240761) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have b8 : B (t 9) (t 8) (0) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have a9 : B (t 9) (t 0) (-8759239) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have b9 : B (t 0) (t 9) (10000000) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  have wrap8 : d (pt (t 1+2*π)) (z 0) ≤ s := by rw [wrap]; exact R0
  have short8_1 := Grid.shortcut w lt (by decide +kernel) L8 wrap8 (by unfold unit at *; linarith only [lap,pi_pos,A8,A9,A0])
  have c8_0 : B (t 8) (t 1) (-7251989) := by unfold B unit; unfold unit at short8_1; push_cast; linarith only [lap,short8_1]
  rw [lap,wrap] at R9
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
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9][i]?.getD 0
  have step0 : B (t 2) (t 1) (-775475) := Grid.cut (775475) (fun tmp =>
    leaf24836_0 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c a0 b0 (Grid.zero (t 1)) (Grid.zero (t 1)) b1 tmp (joinAt (-1048184) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) c8_0) (joinAt (2016236) tmp a2) (joinAt (-2288945) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) c8_0) (joinAt (3256997) (joinAt (2016236) tmp a2) a3) (joinAt (-3529706) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) c8_0) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a2) a3) a4) (joinAt (-4770467) (joinAt (2481522) a6 a7) c8_0) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a2) a3) a4) a5) (joinAt (-6011228) a7 c8_0) (joinAt (6979280) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a2) a3) a4) a5) a6) c8_0 (joinAt (8220041) (joinAt (6979280) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a2) a3) a4) a5) a6) a7) (joinAt (-7518478) a9 a0) (joinAt (9460802) (joinAt (8220041) (joinAt (6979280) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a2) a3) a4) a5) a6) a7) a8))
  have step1 : B (t 3) (t 2) (-697927) := Grid.cut (697927) (fun tmp =>
    leaf24836_1 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (2481522) a0 a1) (joinAt (-775475) step0 b0) a1 step0 (Grid.zero (t 2)) (Grid.zero (t 2)) b2 tmp (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-6011228) c8_0 a1)) (joinAt (1938688) tmp a3) (joinAt (-2288945) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-6011228) c8_0 a1)) (joinAt (3179449) (joinAt (1938688) tmp a3) a4) (joinAt (-3529706) (joinAt (2481522) a6 a7) (joinAt (-6011228) c8_0 a1)) (joinAt (4420210) (joinAt (3179449) (joinAt (1938688) tmp a3) a4) a5) (joinAt (-4770467) a7 (joinAt (-6011228) c8_0 a1)) (joinAt (5660971) (joinAt (4420210) (joinAt (3179449) (joinAt (1938688) tmp a3) a4) a5) a6) (joinAt (-6011228) c8_0 a1) (joinAt (6901732) (joinAt (5660971) (joinAt (4420210) (joinAt (3179449) (joinAt (1938688) tmp a3) a4) a5) a6) a7) (joinAt (-6277717) (joinAt (-7518478) a9 a0) a1) (joinAt (8142493) (joinAt (6901732) (joinAt (5660971) (joinAt (4420210) (joinAt (3179449) (joinAt (1938688) tmp a3) a4) a5) a6) a7) a8))
  have step2 : B (t 4) (t 3) (-775475) := Grid.cut (775475) (fun tmp =>
    leaf24836_2 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c c0_2 (joinAt (-1779959) (joinAt (6979280) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a4) a5) a6) a7) a8) a9) (joinAt (2481522) a1 a2) (joinAt (-1513470) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a4) a5) a6) a7) c8_0) a2 step1 (Grid.zero (t 3)) (Grid.zero (t 3)) b3 tmp (joinAt (-1048184) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2)) (joinAt (2016236) tmp a4) (joinAt (-2288945) (joinAt (2481522) a6 a7) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2)) (joinAt (3256997) (joinAt (2016236) tmp a4) a5) (joinAt (-3529706) a7 (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2)) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a4) a5) a6) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a4) a5) a6) a7) (joinAt (-6011228) a9 c0_2) (joinAt (6979280) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a4) a5) a6) a7) a8))
  have step3 : B (t 5) (t 4) (-775475) := Grid.cut (775475) (fun tmp =>
    leaf24836_3 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (3988772) c0_2 a3) (joinAt (-3020720) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a5) a6) a7) a8) a9) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) (joinAt (-2754231) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a5) a6) a7) c8_0) (joinAt (2481522) a2 a3) (joinAt (-1513470) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a5) a6) a7) (joinAt (-6011228) c8_0 a1)) a3 step2 (Grid.zero (t 4)) (Grid.zero (t 4)) b4 tmp (joinAt (-1048184) (joinAt (2481522) a6 a7) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) a3)) (joinAt (2016236) tmp a5) (joinAt (-2288945) a7 (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) a3)) (joinAt (3256997) (joinAt (2016236) tmp a5) a6) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) a3) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a5) a6) a7) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) (joinAt (5738519) (joinAt (4497758) (joinAt (3256997) (joinAt (2016236) tmp a5) a6) a7) a8))
  have step4 : B (t 6) (t 5) (-853022) := Grid.cut (853022) (fun tmp =>
    leaf24836_4 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) (joinAt (-4183934) (joinAt (4575305) (joinAt (3334544) (joinAt (2093783) tmp a6) a7) a8) a9) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) (joinAt (-3917445) (joinAt (3334544) (joinAt (2093783) tmp a6) a7) c8_0) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-2676684) (joinAt (3334544) (joinAt (2093783) tmp a6) a7) (joinAt (-6011228) c8_0 a1)) (joinAt (2481522) a3 a4) (joinAt (-1550950) step3 step2) a4 step3 (Grid.zero (t 5)) (Grid.zero (t 5)) b5 tmp (joinAt (-1048184) a7 (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) a3) a4)) (joinAt (2093783) tmp a6) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) a3) a4) (joinAt (3334544) (joinAt (2093783) tmp a6) a7) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4) (joinAt (4575305) (joinAt (3334544) (joinAt (2093783) tmp a6) a7) a8))
  have step5 : B (t 7) (t 6) (-775475) := Grid.cut (775475) (fun tmp =>
    leaf24836_5 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) (joinAt (-5502242) (joinAt (3256997) (joinAt (2016236) tmp a7) a8) a9) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) (joinAt (-5235753) (joinAt (2016236) tmp a7) c8_0) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) (joinAt (-3994992) (joinAt (2016236) tmp a7) (joinAt (-6011228) c8_0 a1)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-2754231) (joinAt (2016236) tmp a7) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2)) (joinAt (2481522) a4 a5) (joinAt (-1628497) step4 step3) a5 step4 (Grid.zero (t 6)) (Grid.zero (t 6)) b6 tmp (joinAt (-1048184) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) a3) a4) a5) (joinAt (2016236) tmp a7) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4) a5) (joinAt (3256997) (joinAt (2016236) tmp a7) a8))
  have step6 : B (t 8) (t 7) (-853022) := Grid.cut (853022) (fun tmp =>
    leaf24836_6 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) (joinAt (-6665456) (joinAt (2093783) tmp a8) a9) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) (joinAt (-6398967) tmp c8_0) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) (joinAt (-5158206) tmp (joinAt (-6011228) c8_0 a1)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-3917445) tmp (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2)) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) (joinAt (-2676684) tmp (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) a3)) (joinAt (2481522) a5 a6) (joinAt (-1628497) step5 step4) a6 step5 (Grid.zero (t 7)) (Grid.zero (t 7)) b7 tmp (joinAt (-1048184) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4) a5) a6) (joinAt (2093783) tmp a8))
  have step7 : B (t 9) (t 8) (-775475) := Grid.cut (775475) (fun tmp =>
    leaf24836_7 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (8951816) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) a7) (joinAt (-7983764) tmp a9) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) a7) c8_0 (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) (joinAt (-6011228) c8_0 a1) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-5235753) tmp (joinAt (-6011228) a9 c0_2)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-3994992) tmp (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3)) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-2754231) tmp (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4)) (joinAt (2481522) a6 a7) (joinAt (-1628497) step6 step5) a7 step6 (Grid.zero (t 8)) (Grid.zero (t 8)) b8 tmp)
  have step8 : B (t 0) (t 9) (9146978) := Grid.cut (-9146978) (fun tmp =>
    leaf24836_8 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c b9 tmp (joinAt (9926088) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) a7) a8) (joinAt (-8027464) step7 c8_0) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) a8) (joinAt (-7096894) (joinAt (-6398967) tmp c0_2) step1) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) (joinAt (-6398967) tmp c0_2) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8) (joinAt (-5158206) (joinAt (-6398967) tmp c0_2) a3) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (-3917445) (joinAt (-5158206) (joinAt (-6398967) tmp c0_2) a3) a4) (joinAt (3722283) (joinAt (2481522) a6 a7) a8) (joinAt (-2676684) (joinAt (-3917445) (joinAt (-5158206) (joinAt (-6398967) tmp c0_2) a3) a4) a5) (joinAt (2481522) a7 a8) (joinAt (-1628497) step7 step6) a8 step7 (Grid.zero (t 9)) (Grid.zero (t 9)))
  have step9 : B (t 2) (t 0) (-1094127) := Grid.cut (1094127) (fun tmp =>
    leaf24836_9 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c step8 a9 (joinAt (9146978) b0 step8) (joinAt (-8440587) (joinAt (-7665112) a9 tmp) step0) (joinAt (8371503) step0 (joinAt (9146978) b0 step8)) (joinAt (-7665112) a9 tmp) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) (joinAt (-6424351) (joinAt (-7665112) a9 tmp) a2) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8) (joinAt (-5183590) (joinAt (-6424351) (joinAt (-7665112) a9 tmp) a2) a3) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (-3942829) (joinAt (-5183590) (joinAt (-6424351) (joinAt (-7665112) a9 tmp) a2) a3) a4) (joinAt (3722283) (joinAt (2481522) a6 a7) a8) (joinAt (-2702068) (joinAt (-3942829) (joinAt (-5183590) (joinAt (-6424351) (joinAt (-7665112) a9 tmp) a2) a3) a4) a5) (joinAt (2481522) a7 a8) (joinAt (-1628497) step7 step6) a8 step7 (Grid.zero (t 9)) (Grid.zero (t 9)))
  have step10 : B (t 3) (t 1) (-2040469) := Grid.cut (2040469) (fun tmp =>
    leaf24836_10 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c c0_2 (joinAt (-1792054) step1 step9) tmp (joinAt (-1473402) step1 step0) a2 step1 (Grid.zero (t 3)) (Grid.zero (t 3)) step2 a3 (joinAt (-1550950) step3 step2) (joinAt (2481522) a3 a4) (joinAt (-2729998) (joinAt (2481522) a6 a7) (joinAt (-5211520) c8_0 tmp)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-3970759) a7 (joinAt (-5211520) c8_0 tmp)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-5211520) c8_0 tmp) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-6011228) a9 c0_2) (joinAt (7354924) step1 (joinAt (8052851) step9 step8)))
  have step11 : B (t 4) (t 2) (-2084998) := Grid.cut (2084998) (fun tmp =>
    leaf24836_11 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (3988772) c0_2 a3) (joinAt (-2815944) step2 (joinAt (-2040469) step10 b0)) (joinAt (3325759) a1 tmp) (joinAt (-2815944) step2 step10) tmp (joinAt (-1575183) step2 (joinAt (-799708) step10 a1)) a3 step2 (Grid.zero (t 4)) (Grid.zero (t 4)) step3 a4 (joinAt (-1628497) step4 step3) (joinAt (2481522) a4 a5) (joinAt (-2685469) a7 (joinAt (-3926230) (joinAt (-6011228) c8_0 a1) tmp)) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) (joinAt (-3926230) (joinAt (-6011228) c8_0 a1) tmp) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8))
  have step12 : B (t 5) (t 3) (-2158343) := Grid.cut (2158343) (fun tmp =>
    leaf24836_12 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c c0_2 (joinAt (-2040469) step10 b0) (joinAt (2481522) a1 a2) step10 a2 (joinAt (-844237) a3 step11) (Grid.zero (t 3)) (Grid.zero (t 3)) (joinAt (-844237) step11 a2) a3 (joinAt (-1619712) step3 (joinAt (-844237) step11 a2)) tmp (joinAt (-2472734) step4 (joinAt (-1619712) step3 (joinAt (-844237) step11 a2))) (joinAt (3399104) tmp a5) (joinAt (-3529706) a7 (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2)) (joinAt (4639865) (joinAt (3399104) tmp a5) a6) (joinAt (-4770467) (joinAt (-6011228) c8_0 a1) a2) (joinAt (5880626) (joinAt (4639865) (joinAt (3399104) tmp a5) a6) a7) (joinAt (-6011228) a9 c0_2) (joinAt (7106509) step10 (joinAt (9146978) b0 step8)))
  exact leaf24836_13 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) (joinAt (-4198812) step12 (joinAt (-2040469) step10 b0)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) (joinAt (-4198812) step12 step10) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-3002580) (joinAt (-917582) step12 a3) step11) (joinAt (2481522) a3 a4) step12 a4 (joinAt (-917582) step12 a3) (Grid.zero (t 5)) (Grid.zero (t 5)) step4 a5 (joinAt (-1628497) step5 step4) (joinAt (2481522) a5 a6) (joinAt (-2481519) step6 (joinAt (-1628497) step5 step4)) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4) (joinAt (4948166) step12 (joinAt (7106509) step10 (joinAt (9146978) b0 step8)))

def row24844 := (Cert.decode 11 "11 bcde,ac,abfd,acfghije,adj,ckgd,dfkh,dgi,dhj,die,fg").mesh
theorem reject24844 : ¬FeasibleBelow limit row24844 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 5, 10, 6, 7, 8, 9, 4, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=10) w lt v (by decide +kernel)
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
  change d (pt (t 4)) (z 10) ≤ s at L4
  change d (pt (t 5)) (z 10) ≤ s at R4
  obtain ⟨A5,O5,L5,R5⟩ := parts 5 (by decide)
  change d (pt (t 5)) (z 6) ≤ s at L5
  change d (pt (t 6)) (z 6) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 7) ≤ s at L6
  change d (pt (t 7)) (z 7) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 8) ≤ s at L7
  change d (pt (t 8)) (z 8) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 9) ≤ s at L8
  change d (pt (t 9)) (z 9) ≤ s at R8
  obtain ⟨A9,O9,L9,R9⟩ := parts 9 (by decide)
  change d (pt (t 9)) (z 4) ≤ s at L9
  change d (pt (t 10)) (z 4) ≤ s at R9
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
  have a8 : B (t 8) (t 9) (1240761) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have b8 : B (t 9) (t 8) (0) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have a9 : B (t 9) (t 0) (-8759239) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have b9 : B (t 0) (t 9) (10000000) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  have short3_6 := Grid.shortcut w lt (by decide +kernel) L3 R5 (by unfold unit at *; linarith only [lap,pi_pos,A3,A4,A5])
  have c3_5 : B (t 3) (t 6) (2748011) := by unfold B unit; unfold unit at short3_6; push_cast; linarith only [lap,short3_6]
  rw [lap,wrap] at R9
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 5, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (3, 9, 4) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (5, 10, 6) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9][i]?.getD 0
  exact leaf24844_0 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c c0_2 (joinAt (-2288945) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c3_5 a6) a7) a8) a9) (joinAt (2481522) a1 a2) (joinAt (-1048184) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c3_5 a6) a7) a8) (joinAt (-7518478) a9 a0)) a2 b2 (Grid.zero (t 3)) (Grid.zero (t 3)) b3 a3 (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (-6011228) a9 c0_2)) (joinAt (2481522) a3 a4) (joinAt (-2288945) (joinAt (3722283) (joinAt (2481522) a6 a7) a8) (joinAt (-6011228) a9 c0_2)) c3_5 (joinAt (-3529706) (joinAt (2481522) a7 a8) (joinAt (-6011228) a9 c0_2)) (joinAt (3988772) c3_5 a6) (joinAt (-4770467) a8 (joinAt (-6011228) a9 c0_2)) (joinAt (5229533) (joinAt (3988772) c3_5 a6) a7) (joinAt (-6011228) a9 c0_2) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c3_5 a6) a7) a8)

def row24851 := (Cert.decode 11 "11 bcde,ac,abfd,acfghije,adj,cgd,dfkh,dgki,dhj,die,gh").mesh
theorem reject24851 : ¬FeasibleBelow limit row24851 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 5, 6, 10, 7, 8, 9, 4, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=10) w lt v (by decide +kernel)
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
  change d (pt (t 5)) (z 10) ≤ s at L5
  change d (pt (t 6)) (z 10) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 7) ≤ s at L6
  change d (pt (t 7)) (z 7) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 8) ≤ s at L7
  change d (pt (t 8)) (z 8) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 9) ≤ s at L8
  change d (pt (t 9)) (z 9) ≤ s at R8
  obtain ⟨A9,O9,L9,R9⟩ := parts 9 (by decide)
  change d (pt (t 9)) (z 4) ≤ s at L9
  change d (pt (t 10)) (z 4) ≤ s at R9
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
  have a8 : B (t 8) (t 9) (1240761) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have b8 : B (t 9) (t 8) (0) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have a9 : B (t 9) (t 0) (-8759239) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have b9 : B (t 0) (t 9) (10000000) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  have short4_7 := Grid.shortcut w lt (by decide +kernel) L4 R6 (by unfold unit at *; linarith only [lap,pi_pos,A4,A5,A6])
  have c4_6 : B (t 4) (t 7) (2748011) := by unfold B unit; unfold unit at short4_7; push_cast; linarith only [lap,short4_7]
  rw [lap,wrap] at R9
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 5, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (3, 9, 4) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (6, 10, 7) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9][i]?.getD 0
  exact leaf24851_0 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (3988772) c0_2 a3) (joinAt (-3529706) (joinAt (5229533) (joinAt (3988772) c4_6 a7) a8) a9) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) (joinAt (-2288945) (joinAt (5229533) (joinAt (3988772) c4_6 a7) a8) (joinAt (-7518478) a9 a0)) (joinAt (2481522) a2 a3) (joinAt (-1048184) (joinAt (5229533) (joinAt (3988772) c4_6 a7) a8) (joinAt (-6277717) (joinAt (-7518478) a9 a0) a1)) a3 (joinAt (-781695) (joinAt (5229533) (joinAt (3988772) c4_6 a7) a8) (joinAt (-6011228) a9 c0_2)) (Grid.zero (t 4)) (Grid.zero (t 4)) b4 a4 (joinAt (-1048184) (joinAt (3722283) (joinAt (2481522) a6 a7) a8) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3)) (joinAt (2481522) a4 a5) (joinAt (-2288945) (joinAt (2481522) a7 a8) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3)) c4_6 (joinAt (-3529706) a8 (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3)) (joinAt (3988772) c4_6 a7) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) (joinAt (5229533) (joinAt (3988772) c4_6 a7) a8)

def row24859 := (Cert.decode 11 "11 bcde,ac,abfd,acfghije,adj,cgd,dfh,dgki,dhkj,die,hi").mesh
theorem reject24859 : ¬FeasibleBelow limit row24859 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 5, 6, 7, 10, 8, 9, 4, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=10) w lt v (by decide +kernel)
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
  change d (pt (t 5)) (z 7) ≤ s at L5
  change d (pt (t 6)) (z 7) ≤ s at R5
  obtain ⟨A6,O6,L6,R6⟩ := parts 6 (by decide)
  change d (pt (t 6)) (z 10) ≤ s at L6
  change d (pt (t 7)) (z 10) ≤ s at R6
  obtain ⟨A7,O7,L7,R7⟩ := parts 7 (by decide)
  change d (pt (t 7)) (z 8) ≤ s at L7
  change d (pt (t 8)) (z 8) ≤ s at R7
  obtain ⟨A8,O8,L8,R8⟩ := parts 8 (by decide)
  change d (pt (t 8)) (z 9) ≤ s at L8
  change d (pt (t 9)) (z 9) ≤ s at R8
  obtain ⟨A9,O9,L9,R9⟩ := parts 9 (by decide)
  change d (pt (t 9)) (z 4) ≤ s at L9
  change d (pt (t 10)) (z 4) ≤ s at R9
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
  have a8 : B (t 8) (t 9) (1240761) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have b8 : B (t 9) (t 8) (0) := by unfold B unit; unfold unit at A8; push_cast; linarith only [lap,A8,O8]
  have a9 : B (t 9) (t 0) (-8759239) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have b9 : B (t 0) (t 9) (10000000) := by unfold B unit; unfold unit at A9; push_cast; linarith only [lap,A9,O9]
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  have short5_8 := Grid.shortcut w lt (by decide +kernel) L5 R7 (by unfold unit at *; linarith only [lap,pi_pos,A5,A6,A7])
  have c5_7 : B (t 5) (t 8) (2748011) := by unfold B unit; unfold unit at short5_8; push_cast; linarith only [lap,short5_8]
  rw [lap,wrap] at R9
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 5, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (3, 9, 4) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (7, 10, 8) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9][i]?.getD 0
  exact leaf24859_0 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (7977544) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) c5_7) (joinAt (-7518478) a8 a9) (joinAt (7711055) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) c5_7) (joinAt (-6277717) a8 (joinAt (-7518478) a9 a0)) (joinAt (6470294) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) c5_7) (joinAt (-5036956) a8 (joinAt (-6277717) (joinAt (-7518478) a9 a0) a1)) (joinAt (5229533) (joinAt (2481522) a3 a4) c5_7) (joinAt (-4770467) a8 (joinAt (-6011228) a9 c0_2)) (joinAt (3988772) a4 c5_7) (joinAt (-3529706) a8 (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3)) c5_7 (joinAt (-2288945) a8 (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4)) (joinAt (2481522) a6 a7) (joinAt (-1048184) a8 (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4) a5)) a7 b7 (Grid.zero (t 8)) (Grid.zero (t 8)) (joinAt (-781695) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) a9 c0_2) a3) a4) c5_7) a8

def row24864 := (Cert.decode 11 "11 bcde,ac,abfgd,acgfhijke,adk,chdg,cfd,dfi,dhj,dik,dje").mesh
theorem reject24864 : ¬FeasibleBelow limit row24864 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 5, 7, 8, 9, 10, 4, 0] : List (Fin 11))[i]?.getD 0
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
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 6, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 5, 6) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 10, 4) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 5) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 5, 7) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (3, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf24864_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-73912) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) a7) a8) a0 (joinAt (-1314673) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) a8) (joinAt (2481522) a0 a1) (joinAt (-2555434) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) c0_2 (joinAt (-3796195) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8) (joinAt (3988772) c0_2 a3) (joinAt (-5036956) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) (joinAt (-6277717) (joinAt (2481522) a6 a7) a8) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) (joinAt (-7518478) a7 a8) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) a8 (joinAt (8951816) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) a7)

def row24871 := (Cert.decode 11 "11 bcdef,ac,abged,ace,adcghijkf,aek,che,egi,ehj,eik,ejf").mesh
theorem reject24871 : ¬FeasibleBelow limit row24871 := by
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
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 4, 3) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 6, 4) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (4, 10, 5) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (4, 6, 7) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (4, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (4, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (4, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf24871_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c c0_2 (joinAt (-2555434) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) (joinAt (2481522) a1 a2) (joinAt (-1314673) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-7518478) a8 a0)) a2 (joinAt (-73912) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (Grid.zero (t 3)) (Grid.zero (t 3)) (joinAt (-1048184) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-6011228) a8 c0_2)) a3 (joinAt (-2288945) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-6011228) a8 c0_2)) (joinAt (2481522) a3 a4) (joinAt (-3529706) (joinAt (2481522) a6 a7) (joinAt (-6011228) a8 c0_2)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-4770467) a7 (joinAt (-6011228) a8 c0_2)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-6011228) a8 c0_2) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7)

def row24877 := (Cert.decode 11 "11 bcde,ac,abfd,acfghijke,adkj,cgd,dfh,dgi,dhj,diek,dje").mesh
theorem reject24877 : ¬FeasibleBelow limit row24877 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 2, 5, 6, 7, 8, 9, 4, 0] : List (Fin 11))[i]?.getD 0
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
  have short0_3 := Grid.shortcut w lt (by decide +kernel) L0 R2 (by unfold unit at *; linarith only [lap,pi_pos,A0,A1,A2])
  have c0_2 : B (t 0) (t 3) (2748011) := by unfold B unit; unfold unit at short0_3; push_cast; linarith only [lap,short0_3]
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 5, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (3, 10, 4) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (3, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (3, 9, 10) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (4, 10, 9) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  exact leaf24877_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (Grid.zero (t 0)) (Grid.zero (t 0)) (joinAt (-73912) (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) a7) a8) a0 (joinAt (-1314673) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) a8) (joinAt (2481522) a0 a1) (joinAt (-2555434) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) a8) c0_2 (joinAt (-3796195) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) a8) (joinAt (3988772) c0_2 a3) (joinAt (-5036956) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) a8) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) (joinAt (-6277717) (joinAt (2481522) a6 a7) a8) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) (joinAt (-7518478) a7 a8) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) a8 (joinAt (8951816) (joinAt (7711055) (joinAt (6470294) (joinAt (5229533) (joinAt (3988772) c0_2 a3) a4) a5) a6) a7)

end DiskCover.Plantri.Grid
