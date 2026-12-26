import DiskCovering.N21.Lower.Tables.Pivot21_0
import DiskCovering.N21.Lower.Tables.Pivot21_6
import DiskCovering.N21.Lower.Tables.Pivot21_12
import DiskCovering.N21.Lower.Tables.Pivot21_18
import DiskCovering.N21.Lower.Tables.Pivot21_24
import DiskCovering.N21.Lower.Tables.Pivot21_30
import DiskCovering.N21.Lower.Tables.Pivot21_36
import DiskCovering.N21.Lower.Tables.Pivot21_42
import DiskCovering.N21.Lower.Tables.Pivot21_48
import DiskCovering.N21.Lower.Tables.Pivot21_54
import DiskCovering.N21.Lower.Tables.Pivot21_60
import DiskCovering.N21.Lower.Tables.Pivot21_66
import DiskCovering.N21.Lower.Tables.Pivot21_72
import DiskCovering.N21.Lower.Tables.Pivot21_78
import DiskCovering.N21.Lower.Tables.Pivot21_84
import DiskCovering.N21.Lower.Tables.Pivot21_90
namespace Cover21
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
def blockQ (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2
theorem pinned (x : ℕ → ℝ) : 0 ≤
    blockQ (120565044) (15810110) (213087576) (x 40-x 0) (x 41-x 1) +
    blockQ (179105228) (-39757249) (133570748) (x 40-x 2) (x 41-x 3) +
    blockQ (375637259) (-115076813) (438570593) (0-x 0) (0-x 1) +
    blockQ (375637259) (115076812) (438570593) (0-x 20) (0-x 21) +
    blockQ (210019440) (-58068492) (307594758) (x 42-x 2) (x 43-x 3) +
    blockQ (378338312) (27011962) (213522357) (x 42-x 4) (x 43-x 5) +
    blockQ (180799523) (-54541457) (194256745) (x 44-x 4) (x 45-x 5) +
    blockQ (191141747) (31434906) (123638341) (x 44-x 6) (x 45-x 7) +
    blockQ (274992344) (-10031378) (151600216) (x 46-x 6) (x 47-x 7) +
    blockQ (218059919) (49234817) (353582831) (x 46-x 8) (x 47-x 9) +
    blockQ (387484201) (-3305767) (211946188) (x 48-x 8) (x 49-x 9) +
    blockQ (165547793) (37566592) (268003396) (x 48-x 10) (x 49-x 11) +
    blockQ (168450096) (51630856) (200055448) (x 50-x 10) (x 51-x 11) +
    blockQ (229916725) (-70461914) (275445534) (x 50-x 12) (x 51-x 13) +
    blockQ (229916725) (70461913) (275445534) (x 52-x 12) (x 53-x 13) +
    blockQ (168450096) (-51630857) (200055448) (x 52-x 38) (x 53-x 39) +
    blockQ (191141747) (-31434907) (123638341) (x 54-x 14) (x 55-x 15) +
    blockQ (180799523) (54541456) (194256745) (x 54-x 16) (x 55-x 17) +
    blockQ (274992344) (10031377) (151600216) (x 56-x 14) (x 57-x 15) +
    blockQ (218059919) (-49234818) (353582831) (x 56-x 36) (x 57-x 37) +
    blockQ (378338312) (-27011963) (213522357) (x 58-x 16) (x 59-x 17) +
    blockQ (210019440) (58068491) (307594758) (x 58-x 18) (x 59-x 19) +
    blockQ (179105228) (39757248) (133570748) (x 60-x 18) (x 61-x 19) +
    blockQ (120565044) (-15810111) (213087576) (x 60-x 20) (x 61-x 21) +
    blockQ (387484201) (3305766) (211946188) (x 62-x 36) (x 63-x 37) +
    blockQ (165547793) (-37566593) (268003396) (x 62-x 38) (x 63-x 39) +
    blockQ (363292755) (-80642650) (270931708) (x 64-x 0) (x 65-x 1) +
    blockQ (114422668) (15004640) (202231496) (x 64-x 2) (x 65-x 3) +
    blockQ (388303054) (-1672992) (212322222) (x 64-x 28) (x 65-x 29) +
    blockQ (146748880) (24134117) (94923209) (x 66-x 4) (x 67-x 5) +
    blockQ (96276779) (-29043638) (103442827) (x 66-x 6) (x 67-x 7) +
    blockQ (100142093) (25288480) (155347450) (x 66-x 30) (x 67-x 31) +
    blockQ (120197862) (30353082) (186459366) (x 68-x 4) (x 69-x 5) +
    blockQ (108240218) (-33154762) (126082534) (x 68-x 28) (x 69-x 29) +
    blockQ (165540204) (27224512) (107078210) (x 68-x 30) (x 69-x 31) +
    blockQ (321625519) (-98536728) (375950163) (x 70-x 8) (x 71-x 9) +
    blockQ (222476395) (52515733) (355266695) (x 70-x 22) (x 71-x 23) +
    blockQ (395932576) (-2708106) (216532141) (x 70-x 30) (x 71-x 31) +
    blockQ (65145878) (-19965070) (78046264) (x 72-x 10) (x 73-x 11) +
    blockQ (65828153) (20176682) (78179122) (x 72-x 12) (x 73-x 13) +
    blockQ (109846962) (0) (60056825) (x 72-x 22) (x 73-x 23) +
    blockQ (273796697) (0) (149693357) (x 74-x 12) (x 75-x 13) +
    blockQ (162758631) (49886392) (193296124) (x 74-x 22) (x 75-x 23) +
    blockQ (162758631) (-49886393) (193296124) (x 74-x 34) (x 75-x 35) +
    blockQ (65828153) (-20176683) (78179122) (x 76-x 12) (x 77-x 13) +
    blockQ (109846962) (0) (60056825) (x 76-x 34) (x 77-x 35) +
    blockQ (65145878) (19965069) (78046264) (x 76-x 38) (x 77-x 39) +
    blockQ (96276779) (29043637) (103442827) (x 78-x 14) (x 79-x 15) +
    blockQ (146748880) (-24134118) (94923209) (x 78-x 16) (x 79-x 17) +
    blockQ (100142093) (-25288481) (155347450) (x 78-x 24) (x 79-x 25) +
    blockQ (120197862) (-30353083) (186459366) (x 80-x 16) (x 81-x 17) +
    blockQ (165540204) (-27224513) (107078210) (x 80-x 24) (x 81-x 25) +
    blockQ (108240218) (33154761) (126082534) (x 80-x 26) (x 81-x 27) +
    blockQ (114422668) (-15004641) (202231496) (x 82-x 18) (x 83-x 19) +
    blockQ (363292755) (80642649) (270931708) (x 82-x 20) (x 83-x 21) +
    blockQ (388303054) (1672991) (212322222) (x 82-x 26) (x 83-x 27) +
    blockQ (147521749) (-45216207) (175200431) (x 84-x 22) (x 85-x 23) +
    blockQ (248164827) (0) (135679599) (x 84-x 32) (x 85-x 33) +
    blockQ (147521749) (45216206) (175200431) (x 84-x 34) (x 85-x 35) +
    blockQ (202075501) (61897186) (235385623) (x 86-x 24) (x 87-x 25) +
    blockQ (298902521) (-49157094) (193342441) (x 86-x 26) (x 87-x 27) +
    blockQ (217636131) (-52852712) (343662637) (x 86-x 32) (x 87-x 33) +
    blockQ (395932576) (2708105) (216532141) (x 88-x 24) (x 89-x 25) +
    blockQ (222476395) (-52515734) (355266695) (x 88-x 34) (x 89-x 35) +
    blockQ (321625519) (98536727) (375950163) (x 88-x 36) (x 89-x 37) +
    blockQ (298902521) (49157093) (193342441) (x 90-x 28) (x 91-x 29) +
    blockQ (202075501) (-61897187) (235385623) (x 90-x 30) (x 91-x 31) +
    blockQ (217636131) (52852711) (343662637) (x 90-x 32) (x 91-x 33) +
    blockQ (816360178) (452705536) (201935386) (x 40-0) (x 41-0) +
    blockQ (523813761) (911826475) (1332826740) (x 42-0) (x 43-0) +
    blockQ (-26373706) (131398798) (1129612870) (x 44-0) (x 45-0) +
    blockQ (227036835) (-678864317) (1513802107) (x 46-0) (x 47-0) +
    blockQ (955710562) (-930162577) (782999501) (x 48-0) (x 49-0) +
    blockQ (1446115043) (-326364490) (16464150) (x 50-0) (x 51-0) +
    blockQ (1446115043) (326364489) (16464150) (x 52-0) (x 53-0) +
    blockQ (-26373706) (-131398799) (1129612870) (x 54-0) (x 55-0) +
    blockQ (227036835) (678864316) (1513802107) (x 56-0) (x 57-0) +
    blockQ (523813761) (-911826476) (1332826740) (x 58-0) (x 59-0) +
    blockQ (816360178) (-452705537) (201935386) (x 60-0) (x 61-0) +
    blockQ (955710562) (930162576) (782999501) (x 62-0) (x 63-0) := by
  have h := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (pivot0 x) (pivot1 x)) (add_nonneg (pivot20 x) (add_nonneg (pivot21 x) (pivot40 x)))) (add_nonneg (add_nonneg (pivot41 x) (add_nonneg (pivot2 x) (pivot3 x))) (add_nonneg (pivot42 x) (add_nonneg (pivot43 x) (pivot44 x))))) (add_nonneg (add_nonneg (add_nonneg (pivot45 x) (add_nonneg (pivot46 x) (pivot47 x))) (add_nonneg (pivot48 x) (add_nonneg (pivot49 x) (pivot50 x)))) (add_nonneg (add_nonneg (pivot51 x) (add_nonneg (pivot52 x) (pivot53 x))) (add_nonneg (pivot54 x) (add_nonneg (pivot55 x) (pivot56 x)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (pivot57 x) (pivot58 x)) (add_nonneg (pivot59 x) (add_nonneg (pivot60 x) (pivot61 x)))) (add_nonneg (add_nonneg (pivot18 x) (add_nonneg (pivot19 x) (pivot62 x))) (add_nonneg (pivot63 x) (add_nonneg (pivot64 x) (pivot65 x))))) (add_nonneg (add_nonneg (add_nonneg (pivot82 x) (add_nonneg (pivot83 x) (pivot32 x))) (add_nonneg (pivot33 x) (add_nonneg (pivot72 x) (pivot73 x)))) (add_nonneg (add_nonneg (pivot74 x) (add_nonneg (pivot75 x) (pivot76 x))) (add_nonneg (pivot77 x) (add_nonneg (pivot6 x) (pivot7 x))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (pivot10 x) (pivot11 x)) (add_nonneg (pivot14 x) (add_nonneg (pivot15 x) (pivot26 x)))) (add_nonneg (add_nonneg (pivot27 x) (add_nonneg (pivot28 x) (pivot29 x))) (add_nonneg (pivot38 x) (add_nonneg (pivot39 x) (pivot66 x))))) (add_nonneg (add_nonneg (add_nonneg (pivot67 x) (add_nonneg (pivot68 x) (pivot69 x))) (add_nonneg (pivot4 x) (add_nonneg (pivot5 x) (pivot30 x)))) (add_nonneg (add_nonneg (pivot31 x) (add_nonneg (pivot70 x) (pivot71 x))) (add_nonneg (pivot8 x) (add_nonneg (pivot9 x) (pivot78 x)))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (pivot79 x) (pivot80 x)) (add_nonneg (pivot81 x) (add_nonneg (pivot16 x) (pivot17 x)))) (add_nonneg (add_nonneg (pivot24 x) (add_nonneg (pivot25 x) (pivot88 x))) (add_nonneg (pivot89 x) (add_nonneg (pivot36 x) (pivot37 x))))) (add_nonneg (add_nonneg (add_nonneg (pivot12 x) (add_nonneg (pivot13 x) (pivot22 x))) (add_nonneg (pivot23 x) (add_nonneg (pivot34 x) (pivot35 x)))) (add_nonneg (add_nonneg (pivot84 x) (add_nonneg (pivot85 x) (pivot86 x))) (add_nonneg (pivot87 x) (add_nonneg (pivot90 x) (pivot91 x))))))))
  unfold blockQ
  linarith only [h]
#print axioms pinned
end
end Cover21
