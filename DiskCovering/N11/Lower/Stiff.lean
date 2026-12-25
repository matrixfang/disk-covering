import DiskCovering.N11.Lower.Minor
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

open Finset
private theorem expand51 (f : Fin 51 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [← add_assoc]
  rfl
private theorem expand9 (f : Fin 9 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [← add_assoc]
  rfl
structure BlockBounds (X : Frame11) (w : Fin 51 → ℝ) (l : Fin 9 → ℝ) : Prop where
  b0 : Minor 1 (w 0) (X.vec 0) 569761725 401787273 902045549
  b1 : Minor 1 (w 1) (X.vec 1) 1452432480 (-678361105) 979463996
  b2 : Minor 1 (w 2) (X.vec 2) 280949615 (-68819693) 1062887022
  b3 : Minor 1 (w 3) (X.vec 3) 844874075 394600095 569750092
  b4 : Minor 1 (w 4) (X.vec 4) 844874075 (-394600095) 569750092
  b5 : Minor 1 (w 5) (X.vec 5) 280949615 68819693 1062887022
  b6 : Minor 1 (w 6) (X.vec 6) 1452432480 678361105 979463996
  b7 : Minor 1 (w 7) (X.vec 7) 569761725 (-401787273) 902045549
  b8 : Minor 1 (w 8) (X.vec 8) 499735181 352405710 791179746
  b9 : Minor 1 (w 9) (X.vec 9) 743217773 (-489227773) 949190670
  b10 : Minor 1 (w 10) (X.vec 10) 284210490 61324740 1082038638
  b11 : Minor 1 (w 11) (X.vec 11) 1273187215 (-9054310) 327594765
  b12 : Minor 1 (w 12) (X.vec 12) 410225129 (-273337894) 541283906
  b13 : Minor 1 (w 13) (X.vec 13) 410225129 273337894 541283906
  b14 : Minor 1 (w 14) (X.vec 14) 1273187215 9054310 327594765
  b15 : Minor 1 (w 15) (X.vec 15) 284210490 (-61324740) 1082038638
  b16 : Minor 1 (w 16) (X.vec 16) 743217773 489227773 949190670
  b17 : Minor 1 (w 17) (X.vec 17) 499735181 (-352405710) 791179746
  b18 : Minor 1 (w 18) (X.vec 18) 37170022 (-9105153) 140623836
  b19 : Minor 1 (w 19) (X.vec 19) 85660493 40008321 57765800
  b20 : Minor 1 (w 20) (X.vec 20) 96993891 (-45301601) 65408605
  b21 : Minor 1 (w 21) (X.vec 21) 234218913 (-109392741) 157947856
  b22 : Minor 1 (w 22) (X.vec 22) 130910198 (-32067090) 495260222
  b23 : Minor 1 (w 23) (X.vec 23) 184720958 130262877 292450221
  b24 : Minor 1 (w 24) (X.vec 24) 85660493 (-40008321) 57765800
  b25 : Minor 1 (w 25) (X.vec 25) 37170022 9105153 140623836
  b26 : Minor 1 (w 26) (X.vec 26) 96993891 45301601 65408605
  b27 : Minor 1 (w 27) (X.vec 27) 130156062 91784613 206063250
  b28 : Minor 1 (w 28) (X.vec 28) 169269999 (-119367116) 267988312
  b29 : Minor 1 (w 29) (X.vec 29) 134939370 (-33054047) 510503323
  b30 : Minor 1 (w 30) (X.vec 30) 130910198 32067090 495260222
  b31 : Minor 1 (w 31) (X.vec 31) 234218913 109392741 157947856
  b32 : Minor 1 (w 32) (X.vec 32) 184720958 (-130262877) 292450221
  b33 : Minor 1 (w 33) (X.vec 33) 130156062 (-91784613) 206063250
  b34 : Minor 1 (w 34) (X.vec 34) 134939370 33054047 510503323
  b35 : Minor 1 (w 35) (X.vec 35) 169269999 119367116 267988312
  b36 : Minor 1 (w 36) (X.vec 36) 783710599 (-552660489) 1240768731
  b37 : Minor 1 (w 37) (X.vec 37) 581614397 (-142468431) 2200357380
  b38 : Minor 1 (w 38) (X.vec 38) 615557091 405194439 786150580
  b39 : Minor 1 (w 39) (X.vec 39) 783710599 552660489 1240768731
  b40 : Minor 1 (w 40) (X.vec 40) 615557091 (-405194439) 786150580
  b41 : Minor 1 (w 41) (X.vec 41) 581614397 142468431 2200357380
  b42 : Minor 1 (w 42) (X.vec 42) 0 0 0
  b43 : Minor 1 (w 43) (X.vec 43) 0 0 0
  b44 : Minor 1 (w 44) (X.vec 44) 0 0 0
  b45 : Minor 1 (w 45) (X.vec 45) 0 0 0
  b46 : Minor 1 (w 46) (X.vec 46) 0 0 0
  b47 : Minor 1 (w 47) (X.vec 47) 0 0 0
  b48 : Minor 1 (w 48) (X.vec 48) 771695947 0 198493255
  b49 : Minor 1 (w 49) (X.vec 49) 337745954 (-225044273) 445649131
  b50 : Minor 1 (w 50) (X.vec 50) 337745954 225044273 445649131
  b51 : Minor (-6/5) (l 0) (X.rim 0) 464082250 (-1655758403) 3473823298
  b52 : Minor (-6/5) (l 1) (X.rim 1) 1699915478 (-747584930) 177723308
  b53 : Minor (-6/5) (l 2) (X.rim 2) 1699915478 747584930 177723308
  b54 : Minor (-6/5) (l 3) (X.rim 3) 464082250 1655758403 3473823298
  b55 : Minor (-6/5) (l 4) (X.rim 4) (-146661750) (-536689102) 3447857094
  b56 : Minor (-6/5) (l 5) (X.rim 5) 1522327633 (-1575952397) 1260872951
  b58 : Minor (-6/5) (l 7) (X.rim 7) 1522327633 1575952397 1260872951
  b59 : Minor (-6/5) (l 8) (X.rim 8) (-146661750) 536689102 3447857094
theorem stiff {X : Frame11} {w : Fin 51 → ℝ} {l : Fin 9 → ℝ}
    (box : BlockBounds X w l) (Y : Frame11) (fix : Y.rim 6 = X.rim 6) :
    6/5 * (∑ j, l j*d (X.rim j) (Y.rim j)) ≤ (∑ i, w i*d (X.vec i) (Y.vec i)) +
    5*((∑ i, w i*(loss (X.vec i) (Y.vec i))^2) +
        ∑ j, l j*(loss (X.rim j) (Y.rim j))^2) := by
  apply energy_stiff
  have zero : delta X Y 6 = 0 := by
    change Y.rim 6-X.rim 6 = 0
    rw [fix,sub_self]
  let x := coords X Y
  have h0 := box.b0.bound (Y.vec 0)
  rw [vec_delta] at h0
  change blockQ 569761725 401787273 902045549 (x 0-x 40) (x 1-x 41) ≤ _ at h0
  have h1 := box.b1.bound (Y.vec 1)
  rw [vec_delta] at h1
  change blockQ 1452432480 (-678361105) 979463996 (x 0-x 46) (x 1-x 47) ≤ _ at h1
  have h2 := box.b2.bound (Y.vec 2)
  rw [vec_delta] at h2
  change blockQ 280949615 (-68819693) 1062887022 (x 2-x 42) (x 3-x 43) ≤ _ at h2
  have h3 := box.b3.bound (Y.vec 3)
  rw [vec_delta] at h3
  change blockQ 844874075 394600095 569750092 (x 2-x 40) (x 3-x 41) ≤ _ at h3
  have h4 := box.b4.bound (Y.vec 4)
  rw [vec_delta] at h4
  change blockQ 844874075 (-394600095) 569750092 (x 4-x 48) (x 5-x 49) ≤ _ at h4
  have h5 := box.b5.bound (Y.vec 5)
  rw [vec_delta] at h5
  change blockQ 280949615 68819693 1062887022 (x 4-x 42) (x 5-x 43) ≤ _ at h5
  have h6 := box.b6.bound (Y.vec 6)
  rw [vec_delta] at h6
  change blockQ 1452432480 678361105 979463996 (x 6-x 50) (x 7-x 51) ≤ _ at h6
  have h7 := box.b7.bound (Y.vec 7)
  rw [vec_delta] at h7
  change blockQ 569761725 (-401787273) 902045549 (x 6-x 48) (x 7-x 49) ≤ _ at h7
  have h8 := box.b8.bound (Y.vec 8)
  rw [vec_delta] at h8
  change blockQ 499735181 352405710 791179746 (x 8-x 56) (x 9-x 57) ≤ _ at h8
  have h9 := box.b9.bound (Y.vec 9)
  rw [vec_delta] at h9
  change blockQ 743217773 (-489227773) 949190670 (x 8-x 50) (x 9-x 51) ≤ _ at h9
  have h10 := box.b10.bound (Y.vec 10)
  rw [vec_delta] at h10
  change blockQ 284210490 61324740 1082038638 (x 10-x 58) (x 11-x 59) ≤ _ at h10
  have h11 := box.b11.bound (Y.vec 11)
  rw [vec_delta] at h11
  change blockQ 1273187215 (-9054310) 327594765 (x 10-x 56) (x 11-x 57) ≤ _ at h11
  have h12 := box.b12.bound (Y.vec 12)
  rw [vec_delta] at h12
  rw [show node 12 = 6 by decide +kernel,zero] at h12
  change blockQ 410225129 (-273337894) 541283906 (0-x 60) (0-x 61) ≤ _ at h12
  have h13 := box.b13.bound (Y.vec 13)
  rw [vec_delta] at h13
  rw [show node 13 = 6 by decide +kernel,zero] at h13
  change blockQ 410225129 273337894 541283906 (0-x 58) (0-x 59) ≤ _ at h13
  have h14 := box.b14.bound (Y.vec 14)
  rw [vec_delta] at h14
  change blockQ 1273187215 9054310 327594765 (x 14-x 54) (x 15-x 55) ≤ _ at h14
  have h15 := box.b15.bound (Y.vec 15)
  rw [vec_delta] at h15
  change blockQ 284210490 (-61324740) 1082038638 (x 14-x 60) (x 15-x 61) ≤ _ at h15
  have h16 := box.b16.bound (Y.vec 16)
  rw [vec_delta] at h16
  change blockQ 743217773 489227773 949190670 (x 16-x 46) (x 17-x 47) ≤ _ at h16
  have h17 := box.b17.bound (Y.vec 17)
  rw [vec_delta] at h17
  change blockQ 499735181 (-352405710) 791179746 (x 16-x 54) (x 17-x 55) ≤ _ at h17
  have h18 := box.b18.bound (Y.vec 18)
  rw [vec_delta] at h18
  change blockQ 37170022 (-9105153) 140623836 (x 18-x 40) (x 19-x 41) ≤ _ at h18
  have h19 := box.b19.bound (Y.vec 19)
  rw [vec_delta] at h19
  change blockQ 85660493 40008321 57765800 (x 18-x 42) (x 19-x 43) ≤ _ at h19
  have h20 := box.b20.bound (Y.vec 20)
  rw [vec_delta] at h20
  change blockQ 96993891 (-45301601) 65408605 (x 18-x 44) (x 19-x 45) ≤ _ at h20
  have h21 := box.b21.bound (Y.vec 21)
  rw [vec_delta] at h21
  change blockQ 234218913 (-109392741) 157947856 (x 20-x 40) (x 21-x 41) ≤ _ at h21
  have h22 := box.b22.bound (Y.vec 22)
  rw [vec_delta] at h22
  change blockQ 130910198 (-32067090) 495260222 (x 20-x 44) (x 21-x 45) ≤ _ at h22
  have h23 := box.b23.bound (Y.vec 23)
  rw [vec_delta] at h23
  change blockQ 184720958 130262877 292450221 (x 20-x 46) (x 21-x 47) ≤ _ at h23
  have h24 := box.b24.bound (Y.vec 24)
  rw [vec_delta] at h24
  change blockQ 85660493 (-40008321) 57765800 (x 22-x 42) (x 23-x 43) ≤ _ at h24
  have h25 := box.b25.bound (Y.vec 25)
  rw [vec_delta] at h25
  change blockQ 37170022 9105153 140623836 (x 22-x 48) (x 23-x 49) ≤ _ at h25
  have h26 := box.b26.bound (Y.vec 26)
  rw [vec_delta] at h26
  change blockQ 96993891 45301601 65408605 (x 22-x 44) (x 23-x 45) ≤ _ at h26
  have h27 := box.b27.bound (Y.vec 27)
  rw [vec_delta] at h27
  change blockQ 130156062 91784613 206063250 (x 24-x 44) (x 25-x 45) ≤ _ at h27
  have h28 := box.b28.bound (Y.vec 28)
  rw [vec_delta] at h28
  change blockQ 169269999 (-119367116) 267988312 (x 24-x 52) (x 25-x 53) ≤ _ at h28
  have h29 := box.b29.bound (Y.vec 29)
  rw [vec_delta] at h29
  change blockQ 134939370 (-33054047) 510503323 (x 24-x 46) (x 25-x 47) ≤ _ at h29
  have h30 := box.b30.bound (Y.vec 30)
  rw [vec_delta] at h30
  change blockQ 130910198 32067090 495260222 (x 26-x 44) (x 27-x 45) ≤ _ at h30
  have h31 := box.b31.bound (Y.vec 31)
  rw [vec_delta] at h31
  change blockQ 234218913 109392741 157947856 (x 26-x 48) (x 27-x 49) ≤ _ at h31
  have h32 := box.b32.bound (Y.vec 32)
  rw [vec_delta] at h32
  change blockQ 184720958 (-130262877) 292450221 (x 26-x 50) (x 27-x 51) ≤ _ at h32
  have h33 := box.b33.bound (Y.vec 33)
  rw [vec_delta] at h33
  change blockQ 130156062 (-91784613) 206063250 (x 28-x 44) (x 29-x 45) ≤ _ at h33
  have h34 := box.b34.bound (Y.vec 34)
  rw [vec_delta] at h34
  change blockQ 134939370 33054047 510503323 (x 28-x 50) (x 29-x 51) ≤ _ at h34
  have h35 := box.b35.bound (Y.vec 35)
  rw [vec_delta] at h35
  change blockQ 169269999 119367116 267988312 (x 28-x 52) (x 29-x 53) ≤ _ at h35
  have h36 := box.b36.bound (Y.vec 36)
  rw [vec_delta] at h36
  change blockQ 783710599 (-552660489) 1240768731 (x 30-x 46) (x 31-x 47) ≤ _ at h36
  have h37 := box.b37.bound (Y.vec 37)
  rw [vec_delta] at h37
  change blockQ 581614397 (-142468431) 2200357380 (x 30-x 52) (x 31-x 53) ≤ _ at h37
  have h38 := box.b38.bound (Y.vec 38)
  rw [vec_delta] at h38
  change blockQ 615557091 405194439 786150580 (x 30-x 54) (x 31-x 55) ≤ _ at h38
  have h39 := box.b39.bound (Y.vec 39)
  rw [vec_delta] at h39
  change blockQ 783710599 552660489 1240768731 (x 32-x 50) (x 33-x 51) ≤ _ at h39
  have h40 := box.b40.bound (Y.vec 40)
  rw [vec_delta] at h40
  change blockQ 615557091 (-405194439) 786150580 (x 32-x 56) (x 33-x 57) ≤ _ at h40
  have h41 := box.b41.bound (Y.vec 41)
  rw [vec_delta] at h41
  change blockQ 581614397 142468431 2200357380 (x 32-x 52) (x 33-x 53) ≤ _ at h41
  have h42 := box.b42.bound (Y.vec 42)
  rw [vec_delta] at h42
  simp only [blockQ,Prod.fst_zero,Prod.snd_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,mul_zero,add_zero] at h42
  have h43 := box.b43.bound (Y.vec 43)
  rw [vec_delta] at h43
  simp only [blockQ,Prod.fst_zero,Prod.snd_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,mul_zero,add_zero] at h43
  have h44 := box.b44.bound (Y.vec 44)
  rw [vec_delta] at h44
  simp only [blockQ,Prod.fst_zero,Prod.snd_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,mul_zero,add_zero] at h44
  have h45 := box.b45.bound (Y.vec 45)
  rw [vec_delta] at h45
  simp only [blockQ,Prod.fst_zero,Prod.snd_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,mul_zero,add_zero] at h45
  have h46 := box.b46.bound (Y.vec 46)
  rw [vec_delta] at h46
  simp only [blockQ,Prod.fst_zero,Prod.snd_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,mul_zero,add_zero] at h46
  have h47 := box.b47.bound (Y.vec 47)
  rw [vec_delta] at h47
  simp only [blockQ,Prod.fst_zero,Prod.snd_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,mul_zero,add_zero] at h47
  have h48 := box.b48.bound (Y.vec 48)
  rw [vec_delta] at h48
  change blockQ 771695947 0 198493255 (x 38-x 52) (x 39-x 53) ≤ _ at h48
  have h49 := box.b49.bound (Y.vec 49)
  rw [vec_delta] at h49
  change blockQ 337745954 (-225044273) 445649131 (x 38-x 58) (x 39-x 59) ≤ _ at h49
  have h50 := box.b50.bound (Y.vec 50)
  rw [vec_delta] at h50
  change blockQ 337745954 225044273 445649131 (x 38-x 60) (x 39-x 61) ≤ _ at h50
  have h51 := box.b51.bound (Y.rim 0)
  change blockQ 464082250 (-1655758403) 3473823298 (x 0) (x 1) ≤ _ at h51
  have h52 := box.b52.bound (Y.rim 1)
  change blockQ 1699915478 (-747584930) 177723308 (x 2) (x 3) ≤ _ at h52
  have h53 := box.b53.bound (Y.rim 2)
  change blockQ 1699915478 747584930 177723308 (x 4) (x 5) ≤ _ at h53
  have h54 := box.b54.bound (Y.rim 3)
  change blockQ 464082250 1655758403 3473823298 (x 6) (x 7) ≤ _ at h54
  have h55 := box.b55.bound (Y.rim 4)
  change blockQ (-146661750) (-536689102) 3447857094 (x 8) (x 9) ≤ _ at h55
  have h56 := box.b56.bound (Y.rim 5)
  change blockQ 1522327633 (-1575952397) 1260872951 (x 10) (x 11) ≤ _ at h56
  have h57 : 0 ≤ energy (-6/5) (l 6) (X.rim 6) (Y.rim 6) := by simp [fix,energy,d,loss,dot]
  have h58 := box.b58.bound (Y.rim 7)
  change blockQ 1522327633 1575952397 1260872951 (x 14) (x 15) ≤ _ at h58
  have h59 := box.b59.bound (Y.rim 8)
  change blockQ (-146661750) 536689102 3447857094 (x 16) (x 17) ≤ _ at h59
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
  have acc52 := add_le_add h51 h52
  have acc53 := add_le_add acc52 h53
  have acc54 := add_le_add acc53 h54
  have acc55 := add_le_add acc54 h55
  have acc56 := add_le_add acc55 h56
  have acc57 := add_le_add acc56 h57
  have acc58 := add_le_add acc57 h58
  have acc59 := add_le_add acc58 h59
  have sum := add_le_add acc50 acc59
  rw [expand51,expand9]
  apply le_trans _ sum
  have a := pinned x
  simp only [sub_zero,add_zero,← add_assoc] at a ⊢
  exact a
#print axioms stiff
end DiskCover.Plantri.Grid
