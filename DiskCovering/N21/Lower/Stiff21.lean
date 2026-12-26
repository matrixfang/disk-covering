import DiskCovering.N21.Lower.Pinned21
import DiskCovering.N21.Lower.Tables.Minor21_0
import DiskCovering.N21.Lower.Tables.Minor21_8
import DiskCovering.N21.Lower.Tables.Minor21_16
import DiskCovering.N21.Lower.Tables.Minor21_24
import DiskCovering.N21.Lower.Tables.Minor21_32
import DiskCovering.N21.Lower.Tables.Minor21_40
import DiskCovering.N21.Lower.Tables.Minor21_48
import DiskCovering.N21.Lower.Tables.Minor21_56
import DiskCovering.N21.Lower.Tables.Minor21_64
import DiskCovering.N21.Lower.Tables.Minor21_72
namespace Cover21
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
def shift (Y : Frame) (i : ℕ) := Y i-X i
def component (Y : Frame) (i : ℕ) :=
  if i%2=0 then (shift Y (i/2)).1 else (shift Y (i/2)).2
theorem vec_shift (Y : Frame) (i : Fin 68) :
    vec Y i - vec X i = shift Y (ends i).1 - shift Y (ends i).2 := by
  unfold vec shift
  abel

theorem positive (Y : Frame) (pin : Y 46 = X 46) :
    0 ≤ (∑ i, energy 1 12 (weight i) (vec X i) (vec Y i)) +
      ∑ i, energy (-111/100) 32 (radial i) (arc X i) (arc Y i) := by
  have zero : shift Y 46 = 0 := by unfold shift; rw [pin,sub_self]
  let x := component Y
  rw [expand68,expand12]
  have h0 := mb0.bound (vec Y 0)
  rw [vec_shift] at h0
  change blockQ (120565044) (15810110) (213087576) (x 40-x 0) (x 41-x 1) ≤ _ at h0
  have h1 := mb1.bound (vec Y 1)
  rw [vec_shift] at h1
  change blockQ (179105228) (-39757249) (133570748) (x 40-x 2) (x 41-x 3) ≤ _ at h1
  have h2 := mb2.bound (vec Y 2)
  rw [vec_shift] at h2
  rw [show (ends 2).1 = 46 by decide +kernel,zero] at h2
  change blockQ (375637259) (-115076813) (438570593) (0-x 0) (0-x 1) ≤ _ at h2
  have h3 := mb3.bound (vec Y 3)
  rw [vec_shift] at h3
  rw [show (ends 3).1 = 46 by decide +kernel,zero] at h3
  change blockQ (375637259) (115076812) (438570593) (0-x 20) (0-x 21) ≤ _ at h3
  have h4 := mb4.bound (vec Y 4)
  rw [vec_shift] at h4
  change blockQ (210019440) (-58068492) (307594758) (x 42-x 2) (x 43-x 3) ≤ _ at h4
  have h5 := mb5.bound (vec Y 5)
  rw [vec_shift] at h5
  change blockQ (378338312) (27011962) (213522357) (x 42-x 4) (x 43-x 5) ≤ _ at h5
  have h6 := mb6.bound (vec Y 6)
  rw [vec_shift] at h6
  change blockQ (180799523) (-54541457) (194256745) (x 44-x 4) (x 45-x 5) ≤ _ at h6
  have h7 := mb7.bound (vec Y 7)
  rw [vec_shift] at h7
  change blockQ (191141747) (31434906) (123638341) (x 44-x 6) (x 45-x 7) ≤ _ at h7
  have h8 := mb8.bound (vec Y 8)
  rw [vec_shift] at h8
  change blockQ (274992344) (-10031378) (151600216) (x 46-x 6) (x 47-x 7) ≤ _ at h8
  have h9 := mb9.bound (vec Y 9)
  rw [vec_shift] at h9
  change blockQ (218059919) (49234817) (353582831) (x 46-x 8) (x 47-x 9) ≤ _ at h9
  have h10 := mb10.bound (vec Y 10)
  rw [vec_shift] at h10
  change blockQ (387484201) (-3305767) (211946188) (x 48-x 8) (x 49-x 9) ≤ _ at h10
  have h11 := mb11.bound (vec Y 11)
  rw [vec_shift] at h11
  change blockQ (165547793) (37566592) (268003396) (x 48-x 10) (x 49-x 11) ≤ _ at h11
  have h12 := mb12.bound (vec Y 12)
  rw [vec_shift] at h12
  change blockQ (168450096) (51630856) (200055448) (x 50-x 10) (x 51-x 11) ≤ _ at h12
  have h13 := mb13.bound (vec Y 13)
  rw [vec_shift] at h13
  change blockQ (229916725) (-70461914) (275445534) (x 50-x 12) (x 51-x 13) ≤ _ at h13
  have h14 := mb14.bound (vec Y 14)
  rw [vec_shift] at h14
  change blockQ (229916725) (70461913) (275445534) (x 52-x 12) (x 53-x 13) ≤ _ at h14
  have h15 := mb15.bound (vec Y 15)
  rw [vec_shift] at h15
  change blockQ (168450096) (-51630857) (200055448) (x 52-x 38) (x 53-x 39) ≤ _ at h15
  have h16 := mb16.bound (vec Y 16)
  rw [vec_shift] at h16
  change blockQ (191141747) (-31434907) (123638341) (x 54-x 14) (x 55-x 15) ≤ _ at h16
  have h17 := mb17.bound (vec Y 17)
  rw [vec_shift] at h17
  change blockQ (180799523) (54541456) (194256745) (x 54-x 16) (x 55-x 17) ≤ _ at h17
  have h18 := mb18.bound (vec Y 18)
  rw [vec_shift] at h18
  change blockQ (274992344) (10031377) (151600216) (x 56-x 14) (x 57-x 15) ≤ _ at h18
  have h19 := mb19.bound (vec Y 19)
  rw [vec_shift] at h19
  change blockQ (218059919) (-49234818) (353582831) (x 56-x 36) (x 57-x 37) ≤ _ at h19
  have h20 := mb20.bound (vec Y 20)
  rw [vec_shift] at h20
  change blockQ (378338312) (-27011963) (213522357) (x 58-x 16) (x 59-x 17) ≤ _ at h20
  have h21 := mb21.bound (vec Y 21)
  rw [vec_shift] at h21
  change blockQ (210019440) (58068491) (307594758) (x 58-x 18) (x 59-x 19) ≤ _ at h21
  have h22 := mb22.bound (vec Y 22)
  rw [vec_shift] at h22
  change blockQ (179105228) (39757248) (133570748) (x 60-x 18) (x 61-x 19) ≤ _ at h22
  have h23 := mb23.bound (vec Y 23)
  rw [vec_shift] at h23
  change blockQ (120565044) (-15810111) (213087576) (x 60-x 20) (x 61-x 21) ≤ _ at h23
  have h24 := mb24.bound (vec Y 24)
  rw [vec_shift] at h24
  change blockQ (387484201) (3305766) (211946188) (x 62-x 36) (x 63-x 37) ≤ _ at h24
  have h25 := mb25.bound (vec Y 25)
  rw [vec_shift] at h25
  change blockQ (165547793) (-37566593) (268003396) (x 62-x 38) (x 63-x 39) ≤ _ at h25
  have h26 := mb26.bound (vec Y 26)
  rw [vec_shift] at h26
  change blockQ (363292755) (-80642650) (270931708) (x 64-x 0) (x 65-x 1) ≤ _ at h26
  have h27 := mb27.bound (vec Y 27)
  rw [vec_shift] at h27
  change blockQ (114422668) (15004640) (202231496) (x 64-x 2) (x 65-x 3) ≤ _ at h27
  have h28 := mb28.bound (vec Y 28)
  rw [vec_shift] at h28
  change blockQ (388303054) (-1672992) (212322222) (x 64-x 28) (x 65-x 29) ≤ _ at h28
  have h29 := mb29.bound (vec Y 29)
  rw [vec_shift] at h29
  change blockQ (146748880) (24134117) (94923209) (x 66-x 4) (x 67-x 5) ≤ _ at h29
  have h30 := mb30.bound (vec Y 30)
  rw [vec_shift] at h30
  change blockQ (96276779) (-29043638) (103442827) (x 66-x 6) (x 67-x 7) ≤ _ at h30
  have h31 := mb31.bound (vec Y 31)
  rw [vec_shift] at h31
  change blockQ (100142093) (25288480) (155347450) (x 66-x 30) (x 67-x 31) ≤ _ at h31
  have h32 := mb32.bound (vec Y 32)
  rw [vec_shift] at h32
  change blockQ (120197862) (30353082) (186459366) (x 68-x 4) (x 69-x 5) ≤ _ at h32
  have h33 := mb33.bound (vec Y 33)
  rw [vec_shift] at h33
  change blockQ (108240218) (-33154762) (126082534) (x 68-x 28) (x 69-x 29) ≤ _ at h33
  have h34 := mb34.bound (vec Y 34)
  rw [vec_shift] at h34
  change blockQ (165540204) (27224512) (107078210) (x 68-x 30) (x 69-x 31) ≤ _ at h34
  have h35 := mb35.bound (vec Y 35)
  rw [vec_shift] at h35
  change blockQ (321625519) (-98536728) (375950163) (x 70-x 8) (x 71-x 9) ≤ _ at h35
  have h36 := mb36.bound (vec Y 36)
  rw [vec_shift] at h36
  change blockQ (222476395) (52515733) (355266695) (x 70-x 22) (x 71-x 23) ≤ _ at h36
  have h37 := mb37.bound (vec Y 37)
  rw [vec_shift] at h37
  change blockQ (395932576) (-2708106) (216532141) (x 70-x 30) (x 71-x 31) ≤ _ at h37
  have h38 := mb38.bound (vec Y 38)
  rw [vec_shift] at h38
  change blockQ (65145878) (-19965070) (78046264) (x 72-x 10) (x 73-x 11) ≤ _ at h38
  have h39 := mb39.bound (vec Y 39)
  rw [vec_shift] at h39
  change blockQ (65828153) (20176682) (78179122) (x 72-x 12) (x 73-x 13) ≤ _ at h39
  have h40 := mb40.bound (vec Y 40)
  rw [vec_shift] at h40
  change blockQ (109846962) (0) (60056825) (x 72-x 22) (x 73-x 23) ≤ _ at h40
  have h41 := mb41.bound (vec Y 41)
  rw [vec_shift] at h41
  change blockQ (273796697) (0) (149693357) (x 74-x 12) (x 75-x 13) ≤ _ at h41
  have h42 := mb42.bound (vec Y 42)
  rw [vec_shift] at h42
  change blockQ (162758631) (49886392) (193296124) (x 74-x 22) (x 75-x 23) ≤ _ at h42
  have h43 := mb43.bound (vec Y 43)
  rw [vec_shift] at h43
  change blockQ (162758631) (-49886393) (193296124) (x 74-x 34) (x 75-x 35) ≤ _ at h43
  have h44 := mb44.bound (vec Y 44)
  rw [vec_shift] at h44
  change blockQ (65828153) (-20176683) (78179122) (x 76-x 12) (x 77-x 13) ≤ _ at h44
  have h45 := mb45.bound (vec Y 45)
  rw [vec_shift] at h45
  change blockQ (109846962) (0) (60056825) (x 76-x 34) (x 77-x 35) ≤ _ at h45
  have h46 := mb46.bound (vec Y 46)
  rw [vec_shift] at h46
  change blockQ (65145878) (19965069) (78046264) (x 76-x 38) (x 77-x 39) ≤ _ at h46
  have h47 := mb47.bound (vec Y 47)
  rw [vec_shift] at h47
  change blockQ (96276779) (29043637) (103442827) (x 78-x 14) (x 79-x 15) ≤ _ at h47
  have h48 := mb48.bound (vec Y 48)
  rw [vec_shift] at h48
  change blockQ (146748880) (-24134118) (94923209) (x 78-x 16) (x 79-x 17) ≤ _ at h48
  have h49 := mb49.bound (vec Y 49)
  rw [vec_shift] at h49
  change blockQ (100142093) (-25288481) (155347450) (x 78-x 24) (x 79-x 25) ≤ _ at h49
  have h50 := mb50.bound (vec Y 50)
  rw [vec_shift] at h50
  change blockQ (120197862) (-30353083) (186459366) (x 80-x 16) (x 81-x 17) ≤ _ at h50
  have h51 := mb51.bound (vec Y 51)
  rw [vec_shift] at h51
  change blockQ (165540204) (-27224513) (107078210) (x 80-x 24) (x 81-x 25) ≤ _ at h51
  have h52 := mb52.bound (vec Y 52)
  rw [vec_shift] at h52
  change blockQ (108240218) (33154761) (126082534) (x 80-x 26) (x 81-x 27) ≤ _ at h52
  have h53 := mb53.bound (vec Y 53)
  rw [vec_shift] at h53
  change blockQ (114422668) (-15004641) (202231496) (x 82-x 18) (x 83-x 19) ≤ _ at h53
  have h54 := mb54.bound (vec Y 54)
  rw [vec_shift] at h54
  change blockQ (363292755) (80642649) (270931708) (x 82-x 20) (x 83-x 21) ≤ _ at h54
  have h55 := mb55.bound (vec Y 55)
  rw [vec_shift] at h55
  change blockQ (388303054) (1672991) (212322222) (x 82-x 26) (x 83-x 27) ≤ _ at h55
  have h56 := mb56.bound (vec Y 56)
  rw [vec_shift] at h56
  change blockQ (147521749) (-45216207) (175200431) (x 84-x 22) (x 85-x 23) ≤ _ at h56
  have h57 := mb57.bound (vec Y 57)
  rw [vec_shift] at h57
  change blockQ (248164827) (0) (135679599) (x 84-x 32) (x 85-x 33) ≤ _ at h57
  have h58 := mb58.bound (vec Y 58)
  rw [vec_shift] at h58
  change blockQ (147521749) (45216206) (175200431) (x 84-x 34) (x 85-x 35) ≤ _ at h58
  have h59 := mb59.bound (vec Y 59)
  rw [vec_shift] at h59
  change blockQ (202075501) (61897186) (235385623) (x 86-x 24) (x 87-x 25) ≤ _ at h59
  have h60 := mb60.bound (vec Y 60)
  rw [vec_shift] at h60
  change blockQ (298902521) (-49157094) (193342441) (x 86-x 26) (x 87-x 27) ≤ _ at h60
  have h61 := mb61.bound (vec Y 61)
  rw [vec_shift] at h61
  change blockQ (217636131) (-52852712) (343662637) (x 86-x 32) (x 87-x 33) ≤ _ at h61
  have h62 := mb62.bound (vec Y 62)
  rw [vec_shift] at h62
  change blockQ (395932576) (2708105) (216532141) (x 88-x 24) (x 89-x 25) ≤ _ at h62
  have h63 := mb63.bound (vec Y 63)
  rw [vec_shift] at h63
  change blockQ (222476395) (-52515734) (355266695) (x 88-x 34) (x 89-x 35) ≤ _ at h63
  have h64 := mb64.bound (vec Y 64)
  rw [vec_shift] at h64
  change blockQ (321625519) (98536727) (375950163) (x 88-x 36) (x 89-x 37) ≤ _ at h64
  have h65 := mb65.bound (vec Y 65)
  rw [vec_shift] at h65
  change blockQ (298902521) (49157093) (193342441) (x 90-x 28) (x 91-x 29) ≤ _ at h65
  have h66 := mb66.bound (vec Y 66)
  rw [vec_shift] at h66
  change blockQ (202075501) (-61897187) (235385623) (x 90-x 30) (x 91-x 31) ≤ _ at h66
  have h67 := mb67.bound (vec Y 67)
  rw [vec_shift] at h67
  change blockQ (217636131) (52852711) (343662637) (x 90-x 32) (x 91-x 33) ≤ _ at h67
  have h68 := mb68.bound (arc Y 0)
  change blockQ (816360178) (452705536) (201935386) (x 40) (x 41) ≤ _ at h68
  have h69 := mb69.bound (arc Y 1)
  change blockQ (523813761) (911826475) (1332826740) (x 42) (x 43) ≤ _ at h69
  have h70 := mb70.bound (arc Y 2)
  change blockQ (-26373706) (131398798) (1129612870) (x 44) (x 45) ≤ _ at h70
  have h71 := mb71.bound (arc Y 3)
  change blockQ (227036835) (-678864317) (1513802107) (x 46) (x 47) ≤ _ at h71
  have h72 := mb72.bound (arc Y 4)
  change blockQ (955710562) (-930162577) (782999501) (x 48) (x 49) ≤ _ at h72
  have h73 := mb73.bound (arc Y 5)
  change blockQ (1446115043) (-326364490) (16464150) (x 50) (x 51) ≤ _ at h73
  have h74 := mb74.bound (arc Y 6)
  change blockQ (1446115043) (326364489) (16464150) (x 52) (x 53) ≤ _ at h74
  have h75 := mb75.bound (arc Y 7)
  change blockQ (-26373706) (-131398799) (1129612870) (x 54) (x 55) ≤ _ at h75
  have h76 := mb76.bound (arc Y 8)
  change blockQ (227036835) (678864316) (1513802107) (x 56) (x 57) ≤ _ at h76
  have h77 := mb77.bound (arc Y 9)
  change blockQ (523813761) (-911826476) (1332826740) (x 58) (x 59) ≤ _ at h77
  have h78 := mb78.bound (arc Y 10)
  change blockQ (816360178) (-452705537) (201935386) (x 60) (x 61) ≤ _ at h78
  have h79 := mb79.bound (arc Y 11)
  change blockQ (955710562) (930162576) (782999501) (x 62) (x 63) ≤ _ at h79
  have acc1 := add_le_add h0 h1
  have acc2 := add_le_add acc1 h2
  have acc3 := add_le_add acc2 h3
  have acc4 := add_le_add acc3 h4
  have acc5 := add_le_add acc4 h5
  have acc6 := add_le_add acc5 h6
  have acc7 := add_le_add acc6 h7
  have acc8 := add_le_add acc7 h8
  have acc9 := add_le_add acc8 h9
  have acc10 := add_le_add acc9 h10
  have acc11 := add_le_add acc10 h11
  have acc12 := add_le_add acc11 h12
  have acc13 := add_le_add acc12 h13
  have acc14 := add_le_add acc13 h14
  have acc15 := add_le_add acc14 h15
  have acc16 := add_le_add acc15 h16
  have acc17 := add_le_add acc16 h17
  have acc18 := add_le_add acc17 h18
  have acc19 := add_le_add acc18 h19
  have acc20 := add_le_add acc19 h20
  have acc21 := add_le_add acc20 h21
  have acc22 := add_le_add acc21 h22
  have acc23 := add_le_add acc22 h23
  have acc24 := add_le_add acc23 h24
  have acc25 := add_le_add acc24 h25
  have acc26 := add_le_add acc25 h26
  have acc27 := add_le_add acc26 h27
  have acc28 := add_le_add acc27 h28
  have acc29 := add_le_add acc28 h29
  have acc30 := add_le_add acc29 h30
  have acc31 := add_le_add acc30 h31
  have acc32 := add_le_add acc31 h32
  have acc33 := add_le_add acc32 h33
  have acc34 := add_le_add acc33 h34
  have acc35 := add_le_add acc34 h35
  have acc36 := add_le_add acc35 h36
  have acc37 := add_le_add acc36 h37
  have acc38 := add_le_add acc37 h38
  have acc39 := add_le_add acc38 h39
  have acc40 := add_le_add acc39 h40
  have acc41 := add_le_add acc40 h41
  have acc42 := add_le_add acc41 h42
  have acc43 := add_le_add acc42 h43
  have acc44 := add_le_add acc43 h44
  have acc45 := add_le_add acc44 h45
  have acc46 := add_le_add acc45 h46
  have acc47 := add_le_add acc46 h47
  have acc48 := add_le_add acc47 h48
  have acc49 := add_le_add acc48 h49
  have acc50 := add_le_add acc49 h50
  have acc51 := add_le_add acc50 h51
  have acc52 := add_le_add acc51 h52
  have acc53 := add_le_add acc52 h53
  have acc54 := add_le_add acc53 h54
  have acc55 := add_le_add acc54 h55
  have acc56 := add_le_add acc55 h56
  have acc57 := add_le_add acc56 h57
  have acc58 := add_le_add acc57 h58
  have acc59 := add_le_add acc58 h59
  have acc60 := add_le_add acc59 h60
  have acc61 := add_le_add acc60 h61
  have acc62 := add_le_add acc61 h62
  have acc63 := add_le_add acc62 h63
  have acc64 := add_le_add acc63 h64
  have acc65 := add_le_add acc64 h65
  have acc66 := add_le_add acc65 h66
  have acc67 := add_le_add acc66 h67
  have acc69 := add_le_add h68 h69
  have acc70 := add_le_add acc69 h70
  have acc71 := add_le_add acc70 h71
  have acc72 := add_le_add acc71 h72
  have acc73 := add_le_add acc72 h73
  have acc74 := add_le_add acc73 h74
  have acc75 := add_le_add acc74 h75
  have acc76 := add_le_add acc75 h76
  have acc77 := add_le_add acc76 h77
  have acc78 := add_le_add acc77 h78
  have acc79 := add_le_add acc78 h79
  have all := add_le_add acc67 acc79
  apply le_trans _ all
  have h := pinned x
  simp only [sub_zero,← add_assoc] at h ⊢
  exact h

theorem stiff21 (Y : Frame) (pin : Y 46 = X 46) :
    111/100 * (∑ j, radial j*d (arc X j) (arc Y j)) ≤
      (∑ i, weight i*d (vec X i) (vec Y i)) +
      3*(∑ i, weight i*(loss (vec X i) (vec Y i))^2) +
      8*(∑ j, radial j*(loss (arc X j) (arc Y j))^2) := by
  have h := positive Y pin
  have rod (i : Fin 68) : energy 1 12 (weight i) (vec X i) (vec Y i) =
      10^10*(weight i*d (vec X i) (vec Y i)) +
      3*10^10*(weight i*(loss (vec X i) (vec Y i))^2) := by unfold energy; ring
  have rim (j : Fin 12) : energy (-111/100) 32 (radial j) (arc X j) (arc Y j) =
      (-111/100)*10^10*(radial j*d (arc X j) (arc Y j)) +
      8*10^10*(radial j*(loss (arc X j) (arc Y j))^2) := by unfold energy; ring
  simp only [rod,rim,sum_add_distrib,← mul_sum] at h
  linarith only [h]
#print axioms stiff21
end
end Cover21
