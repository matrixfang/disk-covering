import DiskCovering.N11.Classification.Tables.EL31
import DiskCovering.N11.Classification.Tables.EL32
import DiskCovering.N11.Classification.Tables.EL33
import DiskCovering.Certificates.MapDecode
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

def row24894 := (Cert.decode 11 "11 bcde,afc,abfgd,acghijke,adk,bgc,cfhd,dgi,dhj,dik,dje").mesh
theorem reject24894 : ¬FeasibleBelow limit row24894 := by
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
  rw [lap,wrap] at R8
  obtain ⟨p0,_,f0a,f0b,f0c⟩ := w.2 (0, 1, 2) (by decide +kernel)
  obtain ⟨p1,_,f1a,f1b,f1c⟩ := w.2 (0, 2, 3) (by decide +kernel)
  obtain ⟨p2,_,f2a,f2b,f2c⟩ := w.2 (0, 3, 4) (by decide +kernel)
  obtain ⟨p3,_,f3a,f3b,f3c⟩ := w.2 (1, 5, 2) (by decide +kernel)
  obtain ⟨p4,_,f4a,f4b,f4c⟩ := w.2 (2, 6, 3) (by decide +kernel)
  obtain ⟨p5,_,f5a,f5b,f5c⟩ := w.2 (2, 5, 6) (by decide +kernel)
  obtain ⟨p6,_,f6a,f6b,f6c⟩ := w.2 (3, 10, 4) (by decide +kernel)
  obtain ⟨p7,_,f7a,f7b,f7c⟩ := w.2 (3, 6, 7) (by decide +kernel)
  obtain ⟨p8,_,f8a,f8b,f8c⟩ := w.2 (3, 7, 8) (by decide +kernel)
  obtain ⟨p9,_,f9a,f9b,f9c⟩ := w.2 (3, 8, 9) (by decide +kernel)
  obtain ⟨p10,_,f10a,f10b,f10c⟩ := w.2 (3, 9, 10) (by decide +kernel)
  let p : ℕ → P := fun i => [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10][i]?.getD 0
  have step0 : B (t 1) (t 0) (-876120) := Grid.cut (876120) (fun tmp =>
    leaf24894_0 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (2116881) tmp a1) (joinAt (-1314673) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) a8) a1 (joinAt (-438553) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) (joinAt (-7883119) a8 tmp)) (Grid.zero (t 2)) (Grid.zero (t 2)) (joinAt (-438553) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-6642358) (joinAt (-7883119) a8 tmp) a1)) a2 (joinAt (-1679314) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-6642358) (joinAt (-7883119) a8 tmp) a1)) (joinAt (2481522) a2 a3) (joinAt (-2920075) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-6642358) (joinAt (-7883119) a8 tmp) a1)) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-4160836) (joinAt (2481522) a6 a7) (joinAt (-6642358) (joinAt (-7883119) a8 tmp) a1)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) (joinAt (-5401597) a7 (joinAt (-6642358) (joinAt (-7883119) a8 tmp) a1)) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) (joinAt (-6642358) (joinAt (-7883119) a8 tmp) a1) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7))
  have step1 : B (t 2) (t 1) (-1021976) := Grid.cut (1021976) (fun tmp =>
    leaf24894_1 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c a0 step0 (Grid.zero (t 1)) (Grid.zero (t 1)) (joinAt (-73912) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) a7) (joinAt (-7518478) a8 a0)) tmp (joinAt (-1314673) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (2262737) tmp a2) (joinAt (-2555434) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (3503498) (joinAt (2262737) tmp a2) a3) (joinAt (-3796195) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) tmp a2) a3) a4) (joinAt (-5036956) (joinAt (2481522) a6 a7) (joinAt (-7518478) a8 a0)) (joinAt (5985020) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) tmp a2) a3) a4) a5) (joinAt (-6277717) a7 (joinAt (-7518478) a8 a0)) (joinAt (7225781) (joinAt (5985020) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) tmp a2) a3) a4) a5) a6) (joinAt (-7518478) a8 a0) (joinAt (8466542) (joinAt (7225781) (joinAt (5985020) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) tmp a2) a3) a4) a5) a6) a7))
  have step2 : B (t 3) (t 2) (-1021976) := Grid.cut (1021976) (fun tmp =>
    leaf24894_2 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c a0 step0 (Grid.zero (t 1)) (Grid.zero (t 1)) step1 a1 (joinAt (-1314673) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (2262737) a1 tmp) (joinAt (-2555434) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (3503498) (joinAt (2262737) a1 tmp) a3) (joinAt (-3796195) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) a1 tmp) a3) a4) (joinAt (-5036956) (joinAt (2481522) a6 a7) (joinAt (-7518478) a8 a0)) (joinAt (5985020) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) a1 tmp) a3) a4) a5) (joinAt (-6277717) a7 (joinAt (-7518478) a8 a0)) (joinAt (7225781) (joinAt (5985020) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) a1 tmp) a3) a4) a5) a6) (joinAt (-7518478) a8 a0) (joinAt (8466542) (joinAt (7225781) (joinAt (5985020) (joinAt (4744259) (joinAt (3503498) (joinAt (2262737) a1 tmp) a3) a4) a5) a6) a7))
  have step3 : B (t 4) (t 3) (-949048) := Grid.cut (949048) (fun tmp =>
    leaf24894_3 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c a0 step0 (Grid.zero (t 1)) (Grid.zero (t 1)) step1 a1 (joinAt (-2043952) step2 step1) (joinAt (2481522) a1 a2) (joinAt (-2555434) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (3430570) (joinAt (2481522) a1 a2) tmp) (joinAt (-3796195) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (4671331) (joinAt (3430570) (joinAt (2481522) a1 a2) tmp) a4) (joinAt (-5036956) (joinAt (2481522) a6 a7) (joinAt (-7518478) a8 a0)) (joinAt (5912092) (joinAt (4671331) (joinAt (3430570) (joinAt (2481522) a1 a2) tmp) a4) a5) (joinAt (-6277717) a7 (joinAt (-7518478) a8 a0)) (joinAt (7152853) (joinAt (5912092) (joinAt (4671331) (joinAt (3430570) (joinAt (2481522) a1 a2) tmp) a4) a5) a6) (joinAt (-7518478) a8 a0) (joinAt (8393614) (joinAt (7152853) (joinAt (5912092) (joinAt (4671331) (joinAt (3430570) (joinAt (2481522) a1 a2) tmp) a4) a5) a6) a7))
  have step4 : B (t 5) (t 4) (-876120) := Grid.cut (876120) (fun tmp =>
    leaf24894_4 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) (joinAt (-4160836) (joinAt (4598403) (joinAt (3357642) (joinAt (2116881) tmp a5) a6) a7) a8) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) (joinAt (-2993000) step3 (joinAt (-2043952) step2 step1)) (joinAt (2481522) a2 a3) (joinAt (-1971024) step3 step2) a3 step3 (Grid.zero (t 4)) (Grid.zero (t 4)) (joinAt (-73912) (joinAt (3722283) (joinAt (2481522) a5 a6) a7) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3)) tmp (joinAt (-1314673) (joinAt (2481522) a6 a7) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3)) (joinAt (2116881) tmp a5) (joinAt (-2555434) a7 (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3)) (joinAt (3357642) (joinAt (2116881) tmp a5) a6) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) (joinAt (4598403) (joinAt (3357642) (joinAt (2116881) tmp a5) a6) a7))
  have step5 : B (t 6) (t 5) (-949048) := Grid.cut (949048) (fun tmp =>
    leaf24894_5 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) a4) (joinAt (-5328669) (joinAt (3430570) (joinAt (2189809) tmp a6) a7) a8) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) (joinAt (-4087908) (joinAt (3430570) (joinAt (2189809) tmp a6) a7) (joinAt (-7518478) a8 a0)) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-2847147) (joinAt (3430570) (joinAt (2189809) tmp a6) a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (2481522) a3 a4) (joinAt (-1825168) step4 step3) a4 step4 (Grid.zero (t 5)) (Grid.zero (t 5)) (joinAt (-73912) (joinAt (2481522) a6 a7) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4)) tmp (joinAt (-1314673) a7 (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4)) (joinAt (2189809) tmp a6) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4) (joinAt (3430570) (joinAt (2189809) tmp a6) a7))
  have step6 : B (t 7) (t 6) (-949048) := Grid.cut (949048) (fun tmp =>
    leaf24894_6 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) a4) a5) (joinAt (-6569430) (joinAt (2189809) tmp a7) a8) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) (joinAt (-5328669) (joinAt (2189809) tmp a7) (joinAt (-7518478) a8 a0)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) (joinAt (-4087908) (joinAt (2189809) tmp a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-2847147) (joinAt (2189809) tmp a7) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2)) (joinAt (2481522) a4 a5) (joinAt (-1825168) step5 step4) a5 step5 (Grid.zero (t 6)) (Grid.zero (t 6)) (joinAt (-73912) a7 (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4) a5)) tmp (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4) a5) (joinAt (2189809) tmp a7))
  have step7 : B (t 8) (t 7) (-949048) := Grid.cut (949048) (fun tmp =>
    leaf24894_7 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (8685327) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a0 a1) a2) a3) a4) a5) a6) (joinAt (-7810191) tmp a8) (joinAt (7444566) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a1 a2) a3) a4) a5) a6) (joinAt (-6569430) tmp (joinAt (-7518478) a8 a0)) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) a5) a6) (joinAt (-5328669) tmp (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-4087908) tmp (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2)) (joinAt (3722283) (joinAt (2481522) a4 a5) a6) (joinAt (-2847147) tmp (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3)) (joinAt (2481522) a5 a6) (joinAt (-1898096) step6 step5) a6 step6 (Grid.zero (t 7)) (Grid.zero (t 7)) (joinAt (-73912) (joinAt (-1314673) (joinAt (-2555434) (joinAt (-3796195) (joinAt (-5036956) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) a2) a3) a4) a5) a6) tmp)
  have step8 : B (t 0) (t 8) (9050952) := Grid.cut (-9050952) (fun tmp =>
    leaf24894_8 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (3722283) (joinAt (2481522) a0 a1) a2) (joinAt (-2920072) step2 (joinAt (-1898096) step1 step0)) (joinAt (2481522) a1 a2) (joinAt (-2043952) step2 step1) a2 step2 (Grid.zero (t 3)) (Grid.zero (t 3)) step3 a3 (joinAt (-1825168) step4 step3) (joinAt (2481522) a3 a4) (joinAt (-2847147) (joinAt (2481522) a6 a7) (joinAt (-5328669) (joinAt (-6569430) (joinAt (-7810191) tmp a0) a1) a2)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-4087908) a7 (joinAt (-5328669) (joinAt (-6569430) (joinAt (-7810191) tmp a0) a1) a2)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-5328669) (joinAt (-6569430) (joinAt (-7810191) tmp a0) a1) a2) (joinAt (6203805) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) a7))
  have step9 : B (t 2) (t 0) (-2299201) := Grid.cut (2299201) (fun tmp =>
    leaf24894_9 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (3539962) tmp a2) (joinAt (-2920072) step2 (joinAt (-1898096) step1 step0)) (joinAt (2481522) a1 a2) (joinAt (-2043952) step2 step1) a2 step2 (Grid.zero (t 3)) (Grid.zero (t 3)) step3 a3 (joinAt (-1825168) step4 step3) (joinAt (2481522) a3 a4) (joinAt (-2774216) step5 (joinAt (-1825168) step4 step3)) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) (joinAt (-3978516) a7 (joinAt (-5219277) (joinAt (-6460038) a8 tmp) a2)) (joinAt (4963044) (joinAt (3722283) (joinAt (2481522) a3 a4) a5) a6) (joinAt (-5219277) (joinAt (-6460038) a8 tmp) a2) (joinAt (6130880) step2 (joinAt (7152856) step1 (joinAt (8174832) step0 step8))))
  exact leaf24894_10 lt t z p L0 R8 L1 R0 L2 R1 L3 R2 L4 R3 L5 R4 L6 R5 L7 R6 L8 R7 f0a f0b f0c f1a f1b f1c f2a f2b f2c f3a f3b f3c f4a f4b f4c f5a f5b f5c f6a f6b f6c f7a f7b f7c f8a f8b f8c f9a f9b f9c f10a f10b f10c (joinAt (2481522) a0 a1) step9 a1 (joinAt (-1058440) step9 a0) (Grid.zero (t 2)) (Grid.zero (t 2)) step2 a2 (joinAt (-1971024) step3 step2) (joinAt (2481522) a2 a3) (joinAt (-2847144) step4 (joinAt (-1971024) step3 step2)) (joinAt (3722283) (joinAt (2481522) a2 a3) a4) (joinAt (-3796195) (joinAt (2481522) a6 a7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (4853655) (joinAt (6751751) step9 step8) (joinAt (-1898096) step7 step6)) (joinAt (-5036956) a7 (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1)) (joinAt (5802703) (joinAt (6751751) step9 step8) step7) (joinAt (-6277717) (joinAt (-7518478) a8 a0) a1) (joinAt (6751751) step9 step8)
#print axioms reject24894
end DiskCover.Plantri.Grid
