import DiskCovering.N11.Lower.Tables.EQ0
import DiskCovering.N11.Lower.Tables.EQ1
import DiskCovering.N11.Lower.Tables.EQ2
import DiskCovering.N11.Lower.Tables.EQ3
import DiskCovering.N11.Lower.Tables.EQ4
import DiskCovering.N11.Lower.Tables.EQ5
import DiskCovering.N11.Lower.Tables.EQ6
import DiskCovering.N11.Lower.Tables.EQ7
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
def blockQ (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2
theorem pinned (x : ℕ → ℝ) : 0 ≤
    blockQ 569761725 401787273 902045549 (x 0-x 40) (x 1-x 41) +
    blockQ 1452432480 (-678361105) 979463996 (x 0-x 46) (x 1-x 47) +
    blockQ 280949615 (-68819693) 1062887022 (x 2-x 42) (x 3-x 43) +
    blockQ 844874075 394600095 569750092 (x 2-x 40) (x 3-x 41) +
    blockQ 844874075 (-394600095) 569750092 (x 4-x 48) (x 5-x 49) +
    blockQ 280949615 68819693 1062887022 (x 4-x 42) (x 5-x 43) +
    blockQ 1452432480 678361105 979463996 (x 6-x 50) (x 7-x 51) +
    blockQ 569761725 (-401787273) 902045549 (x 6-x 48) (x 7-x 49) +
    blockQ 499735181 352405710 791179746 (x 8-x 56) (x 9-x 57) +
    blockQ 743217773 (-489227773) 949190670 (x 8-x 50) (x 9-x 51) +
    blockQ 284210490 61324740 1082038638 (x 10-x 58) (x 11-x 59) +
    blockQ 1273187215 (-9054310) 327594765 (x 10-x 56) (x 11-x 57) +
    blockQ 410225129 (-273337894) 541283906 (0-x 60) (0-x 61) +
    blockQ 410225129 273337894 541283906 (0-x 58) (0-x 59) +
    blockQ 1273187215 9054310 327594765 (x 14-x 54) (x 15-x 55) +
    blockQ 284210490 (-61324740) 1082038638 (x 14-x 60) (x 15-x 61) +
    blockQ 743217773 489227773 949190670 (x 16-x 46) (x 17-x 47) +
    blockQ 499735181 (-352405710) 791179746 (x 16-x 54) (x 17-x 55) +
    blockQ 37170022 (-9105153) 140623836 (x 18-x 40) (x 19-x 41) +
    blockQ 85660493 40008321 57765800 (x 18-x 42) (x 19-x 43) +
    blockQ 96993891 (-45301601) 65408605 (x 18-x 44) (x 19-x 45) +
    blockQ 234218913 (-109392741) 157947856 (x 20-x 40) (x 21-x 41) +
    blockQ 130910198 (-32067090) 495260222 (x 20-x 44) (x 21-x 45) +
    blockQ 184720958 130262877 292450221 (x 20-x 46) (x 21-x 47) +
    blockQ 85660493 (-40008321) 57765800 (x 22-x 42) (x 23-x 43) +
    blockQ 37170022 9105153 140623836 (x 22-x 48) (x 23-x 49) +
    blockQ 96993891 45301601 65408605 (x 22-x 44) (x 23-x 45) +
    blockQ 130156062 91784613 206063250 (x 24-x 44) (x 25-x 45) +
    blockQ 169269999 (-119367116) 267988312 (x 24-x 52) (x 25-x 53) +
    blockQ 134939370 (-33054047) 510503323 (x 24-x 46) (x 25-x 47) +
    blockQ 130910198 32067090 495260222 (x 26-x 44) (x 27-x 45) +
    blockQ 234218913 109392741 157947856 (x 26-x 48) (x 27-x 49) +
    blockQ 184720958 (-130262877) 292450221 (x 26-x 50) (x 27-x 51) +
    blockQ 130156062 (-91784613) 206063250 (x 28-x 44) (x 29-x 45) +
    blockQ 134939370 33054047 510503323 (x 28-x 50) (x 29-x 51) +
    blockQ 169269999 119367116 267988312 (x 28-x 52) (x 29-x 53) +
    blockQ 783710599 (-552660489) 1240768731 (x 30-x 46) (x 31-x 47) +
    blockQ 581614397 (-142468431) 2200357380 (x 30-x 52) (x 31-x 53) +
    blockQ 615557091 405194439 786150580 (x 30-x 54) (x 31-x 55) +
    blockQ 783710599 552660489 1240768731 (x 32-x 50) (x 33-x 51) +
    blockQ 615557091 (-405194439) 786150580 (x 32-x 56) (x 33-x 57) +
    blockQ 581614397 142468431 2200357380 (x 32-x 52) (x 33-x 53) +
    blockQ 771695947 0 198493255 (x 38-x 52) (x 39-x 53) +
    blockQ 337745954 (-225044273) 445649131 (x 38-x 58) (x 39-x 59) +
    blockQ 337745954 225044273 445649131 (x 38-x 60) (x 39-x 61) +
    blockQ 464082250 (-1655758403) 3473823298 (x 0-0) (x 1-0) +
    blockQ 1699915478 (-747584930) 177723308 (x 2-0) (x 3-0) +
    blockQ 1699915478 747584930 177723308 (x 4-0) (x 5-0) +
    blockQ 464082250 1655758403 3473823298 (x 6-0) (x 7-0) +
    blockQ (-146661750) (-536689102) 3447857094 (x 8-0) (x 9-0) +
    blockQ 1522327633 (-1575952397) 1260872951 (x 10-0) (x 11-0) +
    blockQ 1522327633 1575952397 1260872951 (x 14-0) (x 15-0) +
    blockQ (-146661750) 536689102 3447857094 (x 16-0) (x 17-0) := by
  have h := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (pivot0 x) (add_nonneg (pivot1 x) (pivot2 x))) (add_nonneg (add_nonneg (pivot3 x) (pivot4 x)) (add_nonneg (pivot5 x) (pivot6 x)))) (add_nonneg (add_nonneg (pivot7 x) (add_nonneg (pivot8 x) (pivot9 x))) (add_nonneg (add_nonneg (pivot10 x) (pivot11 x)) (add_nonneg (pivot14 x) (pivot15 x))))) (add_nonneg (add_nonneg (add_nonneg (pivot16 x) (add_nonneg (pivot17 x) (pivot38 x))) (add_nonneg (add_nonneg (pivot39 x) (pivot18 x)) (add_nonneg (pivot19 x) (pivot20 x)))) (add_nonneg (add_nonneg (pivot21 x) (add_nonneg (pivot22 x) (pivot23 x))) (add_nonneg (add_nonneg (pivot24 x) (pivot25 x)) (add_nonneg (pivot26 x) (pivot27 x)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (pivot28 x) (add_nonneg (pivot29 x) (pivot30 x))) (add_nonneg (add_nonneg (pivot31 x) (pivot32 x)) (add_nonneg (pivot33 x) (pivot40 x)))) (add_nonneg (add_nonneg (pivot41 x) (add_nonneg (pivot42 x) (pivot43 x))) (add_nonneg (add_nonneg (pivot48 x) (pivot49 x)) (add_nonneg (pivot44 x) (pivot45 x))))) (add_nonneg (add_nonneg (add_nonneg (pivot46 x) (add_nonneg (pivot47 x) (pivot50 x))) (add_nonneg (add_nonneg (pivot51 x) (pivot54 x)) (add_nonneg (pivot55 x) (pivot52 x)))) (add_nonneg (add_nonneg (pivot53 x) (add_nonneg (pivot56 x) (pivot57 x))) (add_nonneg (add_nonneg (pivot58 x) (pivot59 x)) (add_nonneg (pivot60 x) (pivot61 x)))))))
  unfold blockQ
  linarith only [h]
#print axioms pinned
end DiskCover.Plantri.Grid
