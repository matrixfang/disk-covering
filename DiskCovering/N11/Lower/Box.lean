import DiskCovering.N11.Exact.Frame
import DiskCovering.N11.Lower.Stiff
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
open Cover11 Finset

theorem minorChecks {z : Z} (hz : z ∈ box) : BlockBounds (candidate z) (wt z) (lam z) := by
  constructor
  · exact verifyMinor (narrowSub (tight0 hz) (tight34 hz) (by norm_num)) (narrowSub (tight1 hz) (tight35 hz) (by norm_num)) (narrow (tight57 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight0 hz) (tight40 hz) (by norm_num)) (narrowSub (tight1 hz) (tight41 hz) (by norm_num)) (narrow (tight58 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight2 hz) (tight36 hz) (by norm_num)) (narrowSub (tight3 hz) (tight37 hz) (by norm_num)) (narrow (tight59 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight2 hz) (tight34 hz) (by norm_num)) (narrowSub (tight3 hz) (tight35 hz) (by norm_num)) (narrow (tight60 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight4 hz) (tight42 hz) (by norm_num)) (narrowSub (tight5 hz) (tight43 hz) (by norm_num)) (narrow (tight61 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight4 hz) (tight36 hz) (by norm_num)) (narrowSub (tight5 hz) (tight37 hz) (by norm_num)) (narrow (tight62 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight6 hz) (tight44 hz) (by norm_num)) (narrowSub (tight7 hz) (tight45 hz) (by norm_num)) (narrow (tight63 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight6 hz) (tight42 hz) (by norm_num)) (narrowSub (tight7 hz) (tight43 hz) (by norm_num)) (narrow (tight64 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight8 hz) (tight50 hz) (by norm_num)) (narrowSub (tight9 hz) (tight51 hz) (by norm_num)) (narrow (tight65 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight8 hz) (tight44 hz) (by norm_num)) (narrowSub (tight9 hz) (tight45 hz) (by norm_num)) (narrow (tight66 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight10 hz) (tight52 hz) (by norm_num)) (narrowSub (tight11 hz) (tight53 hz) (by norm_num)) (narrow (tight67 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight10 hz) (tight50 hz) (by norm_num)) (narrowSub (tight11 hz) (tight51 hz) (by norm_num)) (narrow (tight68 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (by norm_num : |(1:ℝ)-1| ≤ 1/10^14) (tight54 hz) (by norm_num)) (narrowSub (by norm_num : |(0:ℝ)-0| ≤ 1/10^14) (tight55 hz) (by norm_num)) (narrow (tight69 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (by norm_num : |(1:ℝ)-1| ≤ 1/10^14) (tight52 hz) (by norm_num)) (narrowSub (by norm_num : |(0:ℝ)-0| ≤ 1/10^14) (tight53 hz) (by norm_num)) (narrow (tight70 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight12 hz) (tight48 hz) (by norm_num)) (narrowSub (tight13 hz) (tight49 hz) (by norm_num)) (narrow (tight71 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight12 hz) (tight54 hz) (by norm_num)) (narrowSub (tight13 hz) (tight55 hz) (by norm_num)) (narrow (tight72 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight14 hz) (tight40 hz) (by norm_num)) (narrowSub (tight15 hz) (tight41 hz) (by norm_num)) (narrow (tight73 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight14 hz) (tight48 hz) (by norm_num)) (narrowSub (tight15 hz) (tight49 hz) (by norm_num)) (narrow (tight74 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight16 hz) (tight34 hz) (by norm_num)) (narrowSub (tight17 hz) (tight35 hz) (by norm_num)) (narrow (tight75 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight16 hz) (tight36 hz) (by norm_num)) (narrowSub (tight17 hz) (tight37 hz) (by norm_num)) (narrow (tight76 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight16 hz) (tight38 hz) (by norm_num)) (narrowSub (tight17 hz) (tight39 hz) (by norm_num)) (narrow (tight77 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight18 hz) (tight34 hz) (by norm_num)) (narrowSub (tight19 hz) (tight35 hz) (by norm_num)) (narrow (tight78 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight18 hz) (tight38 hz) (by norm_num)) (narrowSub (tight19 hz) (tight39 hz) (by norm_num)) (narrow (tight79 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight18 hz) (tight40 hz) (by norm_num)) (narrowSub (tight19 hz) (tight41 hz) (by norm_num)) (narrow (tight80 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight20 hz) (tight36 hz) (by norm_num)) (narrowSub (tight21 hz) (tight37 hz) (by norm_num)) (narrow (tight81 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight20 hz) (tight42 hz) (by norm_num)) (narrowSub (tight21 hz) (tight43 hz) (by norm_num)) (narrow (tight82 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight20 hz) (tight38 hz) (by norm_num)) (narrowSub (tight21 hz) (tight39 hz) (by norm_num)) (narrow (tight83 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight22 hz) (tight38 hz) (by norm_num)) (narrowSub (tight23 hz) (tight39 hz) (by norm_num)) (narrow (tight84 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight22 hz) (tight46 hz) (by norm_num)) (narrowSub (tight23 hz) (tight47 hz) (by norm_num)) (narrow (tight85 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight22 hz) (tight40 hz) (by norm_num)) (narrowSub (tight23 hz) (tight41 hz) (by norm_num)) (narrow (tight86 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight24 hz) (tight38 hz) (by norm_num)) (narrowSub (tight25 hz) (tight39 hz) (by norm_num)) (narrow (tight87 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight24 hz) (tight42 hz) (by norm_num)) (narrowSub (tight25 hz) (tight43 hz) (by norm_num)) (narrow (tight88 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight24 hz) (tight44 hz) (by norm_num)) (narrowSub (tight25 hz) (tight45 hz) (by norm_num)) (narrow (tight89 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight26 hz) (tight38 hz) (by norm_num)) (narrowSub (tight27 hz) (tight39 hz) (by norm_num)) (narrow (tight90 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight26 hz) (tight44 hz) (by norm_num)) (narrowSub (tight27 hz) (tight45 hz) (by norm_num)) (narrow (tight91 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight26 hz) (tight46 hz) (by norm_num)) (narrowSub (tight27 hz) (tight47 hz) (by norm_num)) (narrow (tight92 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight28 hz) (tight40 hz) (by norm_num)) (narrowSub (tight29 hz) (tight41 hz) (by norm_num)) (narrow (tight93 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight28 hz) (tight46 hz) (by norm_num)) (narrowSub (tight29 hz) (tight47 hz) (by norm_num)) (narrow (tight94 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight28 hz) (tight48 hz) (by norm_num)) (narrowSub (tight29 hz) (tight49 hz) (by norm_num)) (narrow (tight95 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight30 hz) (tight44 hz) (by norm_num)) (narrowSub (tight31 hz) (tight45 hz) (by norm_num)) (narrow (tight96 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight30 hz) (tight50 hz) (by norm_num)) (narrowSub (tight31 hz) (tight51 hz) (by norm_num)) (narrow (tight97 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight30 hz) (tight46 hz) (by norm_num)) (narrowSub (tight31 hz) (tight47 hz) (by norm_num)) (narrow (tight98 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change Minor 1 0 _ 0 0 0; simp [Minor]
  · change Minor 1 0 _ 0 0 0; simp [Minor]
  · change Minor 1 0 _ 0 0 0; simp [Minor]
  · change Minor 1 0 _ 0 0 0; simp [Minor]
  · change Minor 1 0 _ 0 0 0; simp [Minor]
  · change Minor 1 0 _ 0 0 0; simp [Minor]
  · exact verifyMinor (narrowSub (tight32 hz) (tight46 hz) (by norm_num)) (narrowSub (tight33 hz) (tight47 hz) (by norm_num)) (narrow (tight99 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight32 hz) (tight52 hz) (by norm_num)) (narrowSub (tight33 hz) (tight53 hz) (by norm_num)) (narrow (tight100 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrowSub (tight32 hz) (tight54 hz) (by norm_num)) (narrowSub (tight33 hz) (tight55 hz) (by norm_num)) (narrow (tight101 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight0 hz) (by norm_num)) (narrow (tight1 hz) (by norm_num)) (narrow (tight102 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight2 hz) (by norm_num)) (narrow (tight3 hz) (by norm_num)) (narrow (tight103 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight4 hz) (by norm_num)) (narrow (tight5 hz) (by norm_num)) (narrow (tight104 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight6 hz) (by norm_num)) (narrow (tight7 hz) (by norm_num)) (narrow (tight105 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight8 hz) (by norm_num)) (narrow (tight9 hz) (by norm_num)) (narrow (tight106 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight10 hz) (by norm_num)) (narrow (tight11 hz) (by norm_num)) (narrow (tight107 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight12 hz) (by norm_num)) (narrow (tight13 hz) (by norm_num)) (narrow (tight108 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact verifyMinor (narrow (tight14 hz) (by norm_num)) (narrow (tight15 hz) (by norm_num)) (narrow (tight109 hz) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms minorChecks
end DiskCover.Plantri.Grid
