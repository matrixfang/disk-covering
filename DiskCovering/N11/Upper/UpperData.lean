import DiskCovering.N11.Upper.Arc
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
open Cover11 Finset

variable {z : Z}
theorem range11 (hz : z ∈ box) : 144/1000 ≤ z 56 ∧ z 56 ≤ cap11 := by
  unfold cap11
  constructor <;> linarith only [abs_le.mp (tight56 hz)]
theorem aligned11 (hz : z ∈ box) : Aligned (candidate z) := by
  constructor
  · change ((1,0) : P) = pt 0
    simp [pt]
  intro j
  fin_cases j
  · change (z 0-cos ((-6837039:ℤ)*unit))^2+(z 1-sin ((-6837039:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=-6837039) (x:=100000000) (y:=0) (k:=-40460850) (by decide +kernel)
    have hi0 := endPt (n:=-6837039) (x:=-100000000) (y:=0) (k:=40460849) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 0-cos ((-6837039:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight0 hz)]
    have lo1 := endPt (n:=-6837039) (x:=0) (y:=100000000) (k:=91449000) (by decide +kernel)
    have hi1 := endPt (n:=-6837039) (x:=0) (y:=-100000000) (k:=-91449001) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 1-sin ((-6837039:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight1 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
  · change (z 2-cos ((-5617874:ℤ)*unit))^2+(z 3-sin ((-5617874:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=-5617874) (x:=100000000) (y:=0) (k:=-92558370) (by decide +kernel)
    have hi0 := endPt (n:=-5617874) (x:=-100000000) (y:=0) (k:=92558369) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 2-cos ((-5617874:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight2 hz)]
    have lo1 := endPt (n:=-5617874) (x:=0) (y:=100000000) (k:=37854303) (by decide +kernel)
    have hi1 := endPt (n:=-5617874) (x:=0) (y:=-100000000) (k:=-37854304) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 3-sin ((-5617874:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight3 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
  · change (z 4-cos ((-4382126:ℤ)*unit))^2+(z 5-sin ((-4382126:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=-4382126) (x:=100000000) (y:=0) (k:=-92558370) (by decide +kernel)
    have hi0 := endPt (n:=-4382126) (x:=-100000000) (y:=0) (k:=92558369) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 4-cos ((-4382126:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight4 hz)]
    have lo1 := endPt (n:=-4382126) (x:=0) (y:=100000000) (k:=-37854304) (by decide +kernel)
    have hi1 := endPt (n:=-4382126) (x:=0) (y:=-100000000) (k:=37854303) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 5-sin ((-4382126:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight5 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
  · change (z 6-cos ((-3162961:ℤ)*unit))^2+(z 7-sin ((-3162961:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=-3162961) (x:=100000000) (y:=0) (k:=-40460850) (by decide +kernel)
    have hi0 := endPt (n:=-3162961) (x:=-100000000) (y:=0) (k:=40460849) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 6-cos ((-3162961:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight6 hz)]
    have lo1 := endPt (n:=-3162961) (x:=0) (y:=100000000) (k:=-91449001) (by decide +kernel)
    have hi1 := endPt (n:=-3162961) (x:=0) (y:=-100000000) (k:=91449000) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 7-sin ((-3162961:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight7 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
  · change (z 8-cos ((-2269077:ℤ)*unit))^2+(z 9-sin ((-2269077:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=-2269077) (x:=100000000) (y:=0) (k:=14458465) (by decide +kernel)
    have hi0 := endPt (n:=-2269077) (x:=-100000000) (y:=0) (k:=-14458466) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 8-cos ((-2269077:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight8 hz)]
    have lo1 := endPt (n:=-2269077) (x:=0) (y:=100000000) (k:=-98949244) (by decide +kernel)
    have hi1 := endPt (n:=-2269077) (x:=0) (y:=-100000000) (k:=98949243) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 9-sin ((-2269077:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight9 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
  · change (z 10-cos ((-1184140:ℤ)*unit))^2+(z 11-sin ((-1184140:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=-1184140) (x:=100000000) (y:=0) (k:=73575392) (by decide +kernel)
    have hi0 := endPt (n:=-1184140) (x:=-100000000) (y:=0) (k:=-73575393) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 10-cos ((-1184140:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight10 hz)]
    have lo1 := endPt (n:=-1184140) (x:=0) (y:=100000000) (k:=-67724897) (by decide +kernel)
    have hi1 := endPt (n:=-1184140) (x:=0) (y:=-100000000) (k:=67724896) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 11-sin ((-1184140:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight11 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
  · change d (1,0) (pt ((0:ℤ)*unit)) ≤ 1/1000000; norm_num [d,pt]
  · change (z 12-cos ((1184140:ℤ)*unit))^2+(z 13-sin ((1184140:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=1184140) (x:=100000000) (y:=0) (k:=73575392) (by decide +kernel)
    have hi0 := endPt (n:=1184140) (x:=-100000000) (y:=0) (k:=-73575393) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 12-cos ((1184140:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight12 hz)]
    have lo1 := endPt (n:=1184140) (x:=0) (y:=100000000) (k:=67724896) (by decide +kernel)
    have hi1 := endPt (n:=1184140) (x:=0) (y:=-100000000) (k:=-67724897) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 13-sin ((1184140:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight13 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
  · change (z 14-cos ((2269077:ℤ)*unit))^2+(z 15-sin ((2269077:ℤ)*unit))^2 ≤ 1/1000000
    have lo0 := endPt (n:=2269077) (x:=100000000) (y:=0) (k:=14458465) (by decide +kernel)
    have hi0 := endPt (n:=2269077) (x:=-100000000) (y:=0) (k:=-14458466) (by decide +kernel)
    norm_num at lo0 hi0
    have b0 : |z 14-cos ((2269077:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo0,hi0,abs_le.mp (tight14 hz)]
    have lo1 := endPt (n:=2269077) (x:=0) (y:=100000000) (k:=98949243) (by decide +kernel)
    have hi1 := endPt (n:=2269077) (x:=0) (y:=-100000000) (k:=-98949244) (by decide +kernel)
    norm_num at lo1 hi1
    have b1 : |z 15-sin ((2269077:ℤ)*unit)| ≤ 1/2000 := by
      norm_num; rw [abs_le]; constructor <;> linarith only [lo1,hi1,abs_le.mp (tight15 hz)]
    nlinarith only [sq_le_sq.mpr (b0.trans (le_abs_self _)),sq_le_sq.mpr (b1.trans (le_abs_self _))]
theorem inDisk (hz : z ∈ box) (i : Fin 11) : faces11 z i ∈ D := by
  fin_cases i
  · change (z 16)^2+(z 17)^2 ≤ 1
    nlinarith [abs_le.mp (tight16 hz),abs_le.mp (tight17 hz)]
  · change (z 18)^2+(z 19)^2 ≤ 1
    nlinarith [abs_le.mp (tight18 hz),abs_le.mp (tight19 hz)]
  · change (z 20)^2+(z 21)^2 ≤ 1
    nlinarith [abs_le.mp (tight20 hz),abs_le.mp (tight21 hz)]
  · change (z 22)^2+(z 23)^2 ≤ 1
    nlinarith [abs_le.mp (tight22 hz),abs_le.mp (tight23 hz)]
  · change (z 24)^2+(z 25)^2 ≤ 1
    nlinarith [abs_le.mp (tight24 hz),abs_le.mp (tight25 hz)]
  · change (z 26)^2+(z 27)^2 ≤ 1
    nlinarith [abs_le.mp (tight26 hz),abs_le.mp (tight27 hz)]
  · change (z 28)^2+(z 29)^2 ≤ 1
    nlinarith [abs_le.mp (tight28 hz),abs_le.mp (tight29 hz)]
  · change (z 30)^2+(z 31)^2 ≤ 1
    nlinarith [abs_le.mp (tight30 hz),abs_le.mp (tight31 hz)]
  · change ((385883/1000000:ℝ))^2+((295977/1000000:ℝ))^2 ≤ 1
    norm_num
  · change ((385883/1000000:ℝ))^2+((-295977/1000000:ℝ))^2 ≤ 1
    norm_num
  · change (z 32)^2+(z 33)^2 ≤ 1
    nlinarith [abs_le.mp (tight32 hz),abs_le.mp (tight33 hz)]
theorem allRods (h : Root z) (i : Fin 51) : sq ((candidate z).vec i) ≤ z 56 := by
  have hz := h.1
  fin_cases i
  · exact (contacts h 0 (by change 0 < z 57; linarith only [abs_le.mp (tight57 hz)])).le
  · exact (contacts h 1 (by change 0 < z 58; linarith only [abs_le.mp (tight58 hz)])).le
  · exact (contacts h 2 (by change 0 < z 59; linarith only [abs_le.mp (tight59 hz)])).le
  · exact (contacts h 3 (by change 0 < z 60; linarith only [abs_le.mp (tight60 hz)])).le
  · exact (contacts h 4 (by change 0 < z 61; linarith only [abs_le.mp (tight61 hz)])).le
  · exact (contacts h 5 (by change 0 < z 62; linarith only [abs_le.mp (tight62 hz)])).le
  · exact (contacts h 6 (by change 0 < z 63; linarith only [abs_le.mp (tight63 hz)])).le
  · exact (contacts h 7 (by change 0 < z 64; linarith only [abs_le.mp (tight64 hz)])).le
  · exact (contacts h 8 (by change 0 < z 65; linarith only [abs_le.mp (tight65 hz)])).le
  · exact (contacts h 9 (by change 0 < z 66; linarith only [abs_le.mp (tight66 hz)])).le
  · exact (contacts h 10 (by change 0 < z 67; linarith only [abs_le.mp (tight67 hz)])).le
  · exact (contacts h 11 (by change 0 < z 68; linarith only [abs_le.mp (tight68 hz)])).le
  · exact (contacts h 12 (by change 0 < z 69; linarith only [abs_le.mp (tight69 hz)])).le
  · exact (contacts h 13 (by change 0 < z 70; linarith only [abs_le.mp (tight70 hz)])).le
  · exact (contacts h 14 (by change 0 < z 71; linarith only [abs_le.mp (tight71 hz)])).le
  · exact (contacts h 15 (by change 0 < z 72; linarith only [abs_le.mp (tight72 hz)])).le
  · exact (contacts h 16 (by change 0 < z 73; linarith only [abs_le.mp (tight73 hz)])).le
  · exact (contacts h 17 (by change 0 < z 74; linarith only [abs_le.mp (tight74 hz)])).le
  · exact (contacts h 18 (by change 0 < z 75; linarith only [abs_le.mp (tight75 hz)])).le
  · exact (contacts h 19 (by change 0 < z 76; linarith only [abs_le.mp (tight76 hz)])).le
  · exact (contacts h 20 (by change 0 < z 77; linarith only [abs_le.mp (tight77 hz)])).le
  · exact (contacts h 21 (by change 0 < z 78; linarith only [abs_le.mp (tight78 hz)])).le
  · exact (contacts h 22 (by change 0 < z 79; linarith only [abs_le.mp (tight79 hz)])).le
  · exact (contacts h 23 (by change 0 < z 80; linarith only [abs_le.mp (tight80 hz)])).le
  · exact (contacts h 24 (by change 0 < z 81; linarith only [abs_le.mp (tight81 hz)])).le
  · exact (contacts h 25 (by change 0 < z 82; linarith only [abs_le.mp (tight82 hz)])).le
  · exact (contacts h 26 (by change 0 < z 83; linarith only [abs_le.mp (tight83 hz)])).le
  · exact (contacts h 27 (by change 0 < z 84; linarith only [abs_le.mp (tight84 hz)])).le
  · exact (contacts h 28 (by change 0 < z 85; linarith only [abs_le.mp (tight85 hz)])).le
  · exact (contacts h 29 (by change 0 < z 86; linarith only [abs_le.mp (tight86 hz)])).le
  · exact (contacts h 30 (by change 0 < z 87; linarith only [abs_le.mp (tight87 hz)])).le
  · exact (contacts h 31 (by change 0 < z 88; linarith only [abs_le.mp (tight88 hz)])).le
  · exact (contacts h 32 (by change 0 < z 89; linarith only [abs_le.mp (tight89 hz)])).le
  · exact (contacts h 33 (by change 0 < z 90; linarith only [abs_le.mp (tight90 hz)])).le
  · exact (contacts h 34 (by change 0 < z 91; linarith only [abs_le.mp (tight91 hz)])).le
  · exact (contacts h 35 (by change 0 < z 92; linarith only [abs_le.mp (tight92 hz)])).le
  · exact (contacts h 36 (by change 0 < z 93; linarith only [abs_le.mp (tight93 hz)])).le
  · exact (contacts h 37 (by change 0 < z 94; linarith only [abs_le.mp (tight94 hz)])).le
  · exact (contacts h 38 (by change 0 < z 95; linarith only [abs_le.mp (tight95 hz)])).le
  · exact (contacts h 39 (by change 0 < z 96; linarith only [abs_le.mp (tight96 hz)])).le
  · exact (contacts h 40 (by change 0 < z 97; linarith only [abs_le.mp (tight97 hz)])).le
  · exact (contacts h 41 (by change 0 < z 98; linarith only [abs_le.mp (tight98 hz)])).le
  · change ((385883/1000000:ℝ)-(z 46))^2+((295977/1000000:ℝ)-(z 47))^2 ≤ z 56
    have a0 : |(385883/1000000:ℝ)-(z 46)| ≤ |(385883/1000000:ℝ)-((14942849892695/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight46 hz),le_abs_self ((385883/1000000:ℝ)-((14942849892695/10^14))),neg_le_abs ((385883/1000000:ℝ)-((14942849892695/10^14)))]
    norm_num at a0
    have a1 : |(295977/1000000:ℝ)-(z 47)| ≤ |(295977/1000000:ℝ)-((0/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight47 hz),le_abs_self ((295977/1000000:ℝ)-((0/10^14))),neg_le_abs ((295977/1000000:ℝ)-((0/10^14)))]
    norm_num at a1
    linarith only [sq_le_sq.mpr (a0.trans (le_abs_self _)),sq_le_sq.mpr (a1.trans (le_abs_self _)),(range11 hz).1]
  · change ((385883/1000000:ℝ)-(z 54))^2+((295977/1000000:ℝ)-(z 55))^2 ≤ z 56
    have a0 : |(385883/1000000:ℝ)-(z 54)| ≤ |(385883/1000000:ℝ)-((76470617602339/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight54 hz),le_abs_self ((385883/1000000:ℝ)-((76470617602339/10^14))),neg_le_abs ((385883/1000000:ℝ)-((76470617602339/10^14)))]
    norm_num at a0
    have a1 : |(295977/1000000:ℝ)-(z 55)| ≤ |(295977/1000000:ℝ)-((29836981253180/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight55 hz),le_abs_self ((295977/1000000:ℝ)-((29836981253180/10^14))),neg_le_abs ((295977/1000000:ℝ)-((29836981253180/10^14)))]
    norm_num at a1
    linarith only [sq_le_sq.mpr (a0.trans (le_abs_self _)),sq_le_sq.mpr (a1.trans (le_abs_self _)),(range11 hz).1]
  · change ((385883/1000000:ℝ)-(z 48))^2+((295977/1000000:ℝ)-(z 49))^2 ≤ z 56
    have a0 : |(385883/1000000:ℝ)-(z 48)| ≤ |(385883/1000000:ℝ)-((35578739297353/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight48 hz),le_abs_self ((385883/1000000:ℝ)-((35578739297353/10^14))),neg_le_abs ((385883/1000000:ℝ)-((35578739297353/10^14)))]
    norm_num at a0
    have a1 : |(295977/1000000:ℝ)-(z 49)| ≤ |(295977/1000000:ℝ)-((67361111770932/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight49 hz),le_abs_self ((295977/1000000:ℝ)-((67361111770932/10^14))),neg_le_abs ((295977/1000000:ℝ)-((67361111770932/10^14)))]
    norm_num at a1
    linarith only [sq_le_sq.mpr (a0.trans (le_abs_self _)),sq_le_sq.mpr (a1.trans (le_abs_self _)),(range11 hz).1]
  · change ((385883/1000000:ℝ)-(z 46))^2+((-295977/1000000:ℝ)-(z 47))^2 ≤ z 56
    have a0 : |(385883/1000000:ℝ)-(z 46)| ≤ |(385883/1000000:ℝ)-((14942849892695/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight46 hz),le_abs_self ((385883/1000000:ℝ)-((14942849892695/10^14))),neg_le_abs ((385883/1000000:ℝ)-((14942849892695/10^14)))]
    norm_num at a0
    have a1 : |(-295977/1000000:ℝ)-(z 47)| ≤ |(-295977/1000000:ℝ)-((0/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight47 hz),le_abs_self ((-295977/1000000:ℝ)-((0/10^14))),neg_le_abs ((-295977/1000000:ℝ)-((0/10^14)))]
    norm_num at a1
    linarith only [sq_le_sq.mpr (a0.trans (le_abs_self _)),sq_le_sq.mpr (a1.trans (le_abs_self _)),(range11 hz).1]
  · change ((385883/1000000:ℝ)-(z 50))^2+((-295977/1000000:ℝ)-(z 51))^2 ≤ z 56
    have a0 : |(385883/1000000:ℝ)-(z 50)| ≤ |(385883/1000000:ℝ)-((35578739297353/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight50 hz),le_abs_self ((385883/1000000:ℝ)-((35578739297353/10^14))),neg_le_abs ((385883/1000000:ℝ)-((35578739297353/10^14)))]
    norm_num at a0
    have a1 : |(-295977/1000000:ℝ)-(z 51)| ≤ |(-295977/1000000:ℝ)-((-67361111770933/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight51 hz),le_abs_self ((-295977/1000000:ℝ)-((-67361111770933/10^14))),neg_le_abs ((-295977/1000000:ℝ)-((-67361111770933/10^14)))]
    norm_num at a1
    linarith only [sq_le_sq.mpr (a0.trans (le_abs_self _)),sq_le_sq.mpr (a1.trans (le_abs_self _)),(range11 hz).1]
  · change ((385883/1000000:ℝ)-(z 52))^2+((-295977/1000000:ℝ)-(z 53))^2 ≤ z 56
    have a0 : |(385883/1000000:ℝ)-(z 52)| ≤ |(385883/1000000:ℝ)-((76470617602339/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight52 hz),le_abs_self ((385883/1000000:ℝ)-((76470617602339/10^14))),neg_le_abs ((385883/1000000:ℝ)-((76470617602339/10^14)))]
    norm_num at a0
    have a1 : |(-295977/1000000:ℝ)-(z 53)| ≤ |(-295977/1000000:ℝ)-((-29836981253181/10^14))|+1/10^14 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp (tight53 hz),le_abs_self ((-295977/1000000:ℝ)-((-29836981253181/10^14))),neg_le_abs ((-295977/1000000:ℝ)-((-29836981253181/10^14)))]
    norm_num at a1
    linarith only [sq_le_sq.mpr (a0.trans (le_abs_self _)),sq_le_sq.mpr (a1.trans (le_abs_self _)),(range11 hz).1]
  · exact (contacts h 48 (by change 0 < z 99; linarith only [abs_le.mp (tight99 hz)])).le
  · exact (contacts h 49 (by change 0 < z 100; linarith only [abs_le.mp (tight100 hz)])).le
  · exact (contacts h 50 (by change 0 < z 101; linarith only [abs_le.mp (tight101 hz)])).le
#print axioms allRods
#print axioms aligned11
end DiskCover.Plantri.Grid
