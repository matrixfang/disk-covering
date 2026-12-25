import DiskCovering.N11.Classification.Tables.EL33
import DiskCovering.Certificates.MapDecode
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

def row24933 := (Cert.decode 11 "11 bcd,aec,abefghd,achij,bfc,ceg,cfkh,cgkid,dhj,di,gh").mesh
theorem reject24933 : ¬FeasibleBelow limit row24933 := by
  rintro ⟨z,s,lt,w⟩
  let v : ℕ → Fin 11 := fun i => ([0, 1, 4, 5, 6, 10, 7, 8, 9, 3, 0] : List (Fin 11))[i]?.getD 0
  obtain ⟨t,lap,parts⟩ := Grid.order (l:=10) w lt v (by decide +kernel)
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
  change d (pt (t 9)) (z 3) ≤ s at L9
  change d (pt (t 10)) (z 3) ≤ s at R9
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
  have short4_7 := Grid.shortcut w lt (by decide +kernel) L4 R6 (by unfold unit at *; linarith only [lap,pi_pos,A4,A5,A6])
  have c4_6 : B (t 4) (t 7) (2748011) := by unfold B unit; unfold unit at short4_7; push_cast; linarith only [lap,short4_7]
  have short6_0 := Grid.shortcut w lt (by decide +kernel) L6 R9 (by unfold unit at *; linarith only [lap,pi_pos,A6,A7,A8,A9])
  have c6_9 : B (t 6) (t 0) (-7251989) := by unfold B unit; unfold unit at short6_0; push_cast; linarith only [lap,short6_0]
  have short7_0 := Grid.shortcut w lt (by decide +kernel) L7 R9 (by unfold unit at *; linarith only [lap,pi_pos,A7,A8,A9])
  have c7_9 : B (t 7) (t 0) (-7251989) := by unfold B unit; unfold unit at short7_0; push_cast; linarith only [lap,short7_0]
  rw [lap,wrap] at R9
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (1, 4, 2) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (2, 7, 3) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 4, 5) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (2, 6, 7) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (6, 10, 7) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9][i]?.getD 0
  exact leaf24933_0 lt t z p L0 R9 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 L9 R8 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) a4) a5) c6_9 (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) (joinAt (-6011228) c6_9 a0) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) (joinAt (-4770467) (joinAt (-6011228) c6_9 a0) a1) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c6_9 a0) a1) a2) (joinAt (2481522) a4 a5) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c6_9 a0) a1) a2) a3) a5 (joinAt (-1048184) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c6_9 a0) a1) a2) a3) a4) (Grid.zero (t 6)) (Grid.zero (t 6)) b6 (joinAt (459066) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c6_9 a0) a1) a2) a3) c4_6) (joinAt (-73912) a8 (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a9 a0) a1) a2) a3) a4) a5)) (joinAt (1699827) (joinAt (459066) (joinAt (-2288945) (joinAt (-3529706) (joinAt (-4770467) (joinAt (-6011228) c6_9 a0) a1) a2) a3) c4_6) a7) (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a9 a0) a1) a2) a3) a4) a5) (joinAt (2748011) c6_9 b9)
#print axioms reject24933
end DiskCover.Plantri.Grid
