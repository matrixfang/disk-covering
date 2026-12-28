import DiskCovering.N22.Lower.Impossible22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel Energy
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

theorem weakEdge {y z : Points} {i j : ℕ} {w m : ℝ}
    (lt : dist2 (y i) (y j) ≤ candidate^2)
    (eq : dist2 (z i) (z j) = candidate^2)
    (p : 0 < m) (h : m ≤ 10^10*w) :
    m*dist2 (delta y z i) (delta y z j) +
      10^10*(w*force (delta y z) z i j+w*force (delta y z) z j i) ≤ 0 := by
  have pos : 0 < w := by linarith
  have sq : 0 ≤ dist2 (delta y z i) (delta y z j) := by unfold dist2; positivity
  have e := mul_le_mul_of_nonneg_right h sq
  have t := mul_le_mul_of_nonneg_left (lt.trans_eq eq.symm) (show 0 ≤ 10^10*w by positivity)
  simp only [force,work,delta,dist2] at t e ⊢
  linarith only [t,e]

structure Short (y : Points) : Prop where
  h0_28 : dist2 (y 0) (y 28) ≤ candidate^2
  h0_29 : dist2 (y 0) (y 29) ≤ candidate^2
  h0_42 : dist2 (y 0) (y 42) ≤ candidate^2
  h1_29 : dist2 (y 1) (y 29) ≤ candidate^2
  h1_30 : dist2 (y 1) (y 30) ≤ candidate^2
  h1_42 : dist2 (y 1) (y 42) ≤ candidate^2
  h2_30 : dist2 (y 2) (y 30) ≤ candidate^2
  h2_31 : dist2 (y 2) (y 31) ≤ candidate^2
  h2_43 : dist2 (y 2) (y 43) ≤ candidate^2
  h3_31 : dist2 (y 3) (y 31) ≤ candidate^2
  h3_32 : dist2 (y 3) (y 32) ≤ candidate^2
  h3_43 : dist2 (y 3) (y 43) ≤ candidate^2
  h4_32 : dist2 (y 4) (y 32) ≤ candidate^2
  h4_33 : dist2 (y 4) (y 33) ≤ candidate^2
  h4_44 : dist2 (y 4) (y 44) ≤ candidate^2
  h5_33 : dist2 (y 5) (y 33) ≤ candidate^2
  h5_34 : dist2 (y 5) (y 34) ≤ candidate^2
  h5_44 : dist2 (y 5) (y 44) ≤ candidate^2
  h6_34 : dist2 (y 6) (y 34) ≤ candidate^2
  h6_35 : dist2 (y 6) (y 35) ≤ candidate^2
  h6_45 : dist2 (y 6) (y 45) ≤ candidate^2
  h7_35 : dist2 (y 7) (y 35) ≤ candidate^2
  h7_36 : dist2 (y 7) (y 36) ≤ candidate^2
  h7_45 : dist2 (y 7) (y 45) ≤ candidate^2
  h8_36 : dist2 (y 8) (y 36) ≤ candidate^2
  h8_37 : dist2 (y 8) (y 37) ≤ candidate^2
  h8_46 : dist2 (y 8) (y 46) ≤ candidate^2
  h9_37 : dist2 (y 9) (y 37) ≤ candidate^2
  h9_38 : dist2 (y 9) (y 38) ≤ candidate^2
  h9_46 : dist2 (y 9) (y 46) ≤ candidate^2
  h10_38 : dist2 (y 10) (y 38) ≤ candidate^2
  h10_39 : dist2 (y 10) (y 39) ≤ candidate^2
  h10_47 : dist2 (y 10) (y 47) ≤ candidate^2
  h11_39 : dist2 (y 11) (y 39) ≤ candidate^2
  h11_40 : dist2 (y 11) (y 40) ≤ candidate^2
  h11_47 : dist2 (y 11) (y 47) ≤ candidate^2
  h12_40 : dist2 (y 12) (y 40) ≤ candidate^2
  h12_41 : dist2 (y 12) (y 41) ≤ candidate^2
  h12_48 : dist2 (y 12) (y 48) ≤ candidate^2
  h13_28 : dist2 (y 13) (y 28) ≤ candidate^2
  h13_41 : dist2 (y 13) (y 41) ≤ candidate^2
  h13_48 : dist2 (y 13) (y 48) ≤ candidate^2
  h14_28 : dist2 (y 14) (y 28) ≤ candidate^2
  h14_42 : dist2 (y 14) (y 42) ≤ candidate^2
  h14_48 : dist2 (y 14) (y 48) ≤ candidate^2
  h15_40 : dist2 (y 15) (y 40) ≤ candidate^2
  h15_47 : dist2 (y 15) (y 47) ≤ candidate^2
  h15_48 : dist2 (y 15) (y 48) ≤ candidate^2
  h16_38 : dist2 (y 16) (y 38) ≤ candidate^2
  h16_46 : dist2 (y 16) (y 46) ≤ candidate^2
  h16_47 : dist2 (y 16) (y 47) ≤ candidate^2
  h17_36 : dist2 (y 17) (y 36) ≤ candidate^2
  h17_45 : dist2 (y 17) (y 45) ≤ candidate^2
  h17_46 : dist2 (y 17) (y 46) ≤ candidate^2
  h18_34 : dist2 (y 18) (y 34) ≤ candidate^2
  h18_44 : dist2 (y 18) (y 44) ≤ candidate^2
  h18_45 : dist2 (y 18) (y 45) ≤ candidate^2
  h19_32 : dist2 (y 19) (y 32) ≤ candidate^2
  h19_43 : dist2 (y 19) (y 43) ≤ candidate^2
  h19_44 : dist2 (y 19) (y 44) ≤ candidate^2
  h20_30 : dist2 (y 20) (y 30) ≤ candidate^2
  h20_42 : dist2 (y 20) (y 42) ≤ candidate^2
  h20_43 : dist2 (y 20) (y 43) ≤ candidate^2
  h21_42 : dist2 (y 21) (y 42) ≤ candidate^2
  h21_43 : dist2 (y 21) (y 43) ≤ candidate^2
  h21_49 : dist2 (y 21) (y 49) ≤ candidate^2
  h22_43 : dist2 (y 22) (y 43) ≤ candidate^2
  h22_44 : dist2 (y 22) (y 44) ≤ candidate^2
  h22_49 : dist2 (y 22) (y 49) ≤ candidate^2
  h23_44 : dist2 (y 23) (y 44) ≤ candidate^2
  h23_45 : dist2 (y 23) (y 45) ≤ candidate^2
  h23_49 : dist2 (y 23) (y 49) ≤ candidate^2
  h24_45 : dist2 (y 24) (y 45) ≤ candidate^2
  h24_46 : dist2 (y 24) (y 46) ≤ candidate^2
  h24_49 : dist2 (y 24) (y 49) ≤ candidate^2
  h25_42 : dist2 (y 25) (y 42) ≤ candidate^2
  h25_48 : dist2 (y 25) (y 48) ≤ candidate^2
  h25_49 : dist2 (y 25) (y 49) ≤ candidate^2
  h26_47 : dist2 (y 26) (y 47) ≤ candidate^2
  h26_48 : dist2 (y 26) (y 48) ≤ candidate^2
  h26_49 : dist2 (y 26) (y 49) ≤ candidate^2
  h27_46 : dist2 (y 27) (y 46) ≤ candidate^2
  h27_47 : dist2 (y 27) (y 47) ≤ candidate^2
  h27_49 : dist2 (y 27) (y 49) ≤ candidate^2
  h28_50 : dist2 (y 28) (y 50) ≤ candidate^2
  h28_51 : dist2 (y 28) (y 51) ≤ candidate^2
  h29_51 : dist2 (y 29) (y 51) ≤ candidate^2
  h29_52 : dist2 (y 29) (y 52) ≤ candidate^2
  h30_52 : dist2 (y 30) (y 52) ≤ candidate^2
  h30_53 : dist2 (y 30) (y 53) ≤ candidate^2
  h31_53 : dist2 (y 31) (y 53) ≤ candidate^2
  h31_54 : dist2 (y 31) (y 54) ≤ candidate^2
  h32_54 : dist2 (y 32) (y 54) ≤ candidate^2
  h32_55 : dist2 (y 32) (y 55) ≤ candidate^2
  h33_55 : dist2 (y 33) (y 55) ≤ candidate^2
  h33_56 : dist2 (y 33) (y 56) ≤ candidate^2
  h34_56 : dist2 (y 34) (y 56) ≤ candidate^2
  h34_57 : dist2 (y 34) (y 57) ≤ candidate^2
  h35_57 : dist2 (y 35) (y 57) ≤ candidate^2
  h35_58 : dist2 (y 35) (y 58) ≤ candidate^2
  h36_58 : dist2 (y 36) (y 58) ≤ candidate^2
  h36_59 : dist2 (y 36) (y 59) ≤ candidate^2
  h37_59 : dist2 (y 37) (y 59) ≤ candidate^2
  h37_60 : dist2 (y 37) (y 60) ≤ candidate^2
  h38_60 : dist2 (y 38) (y 60) ≤ candidate^2
  h38_61 : dist2 (y 38) (y 61) ≤ candidate^2
  h39_61 : dist2 (y 39) (y 61) ≤ candidate^2
  h39_62 : dist2 (y 39) (y 62) ≤ candidate^2
  h40_62 : dist2 (y 40) (y 62) ≤ candidate^2
  h40_63 : dist2 (y 40) (y 63) ≤ candidate^2
  h41_50 : dist2 (y 41) (y 50) ≤ candidate^2
  h41_63 : dist2 (y 41) (y 63) ≤ candidate^2
theorem nonexpanding (y : Points) (t : ℝ) (hy : Short y) :
    rods (delta y (frame t)) + 10^10*stress (delta y (frame t)) (frame t) ≤ 0 := by
  obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := weights
  have r0_28 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h0_28 (unit0_28 t) (by norm_num) b2
  have r0_29 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h0_29 (unit0_29 t) (by norm_num) b2
  have r0_42 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h0_42 (unit0_42 t) (by norm_num) b3
  have r1_29 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h1_29 (unit1_29 t) (by norm_num) b2
  have r1_30 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h1_30 (unit1_30 t) (by norm_num) b2
  have r1_42 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h1_42 (unit1_42 t) (by norm_num) b3
  have r2_30 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h2_30 (unit2_30 t) (by norm_num) b2
  have r2_31 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h2_31 (unit2_31 t) (by norm_num) b2
  have r2_43 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h2_43 (unit2_43 t) (by norm_num) b3
  have r3_31 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h3_31 (unit3_31 t) (by norm_num) b2
  have r3_32 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h3_32 (unit3_32 t) (by norm_num) b2
  have r3_43 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h3_43 (unit3_43 t) (by norm_num) b3
  have r4_32 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h4_32 (unit4_32 t) (by norm_num) b2
  have r4_33 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h4_33 (unit4_33 t) (by norm_num) b2
  have r4_44 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h4_44 (unit4_44 t) (by norm_num) b3
  have r5_33 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h5_33 (unit5_33 t) (by norm_num) b2
  have r5_34 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h5_34 (unit5_34 t) (by norm_num) b2
  have r5_44 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h5_44 (unit5_44 t) (by norm_num) b3
  have r6_34 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h6_34 (unit6_34 t) (by norm_num) b2
  have r6_35 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h6_35 (unit6_35 t) (by norm_num) b2
  have r6_45 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h6_45 (unit6_45 t) (by norm_num) b3
  have r7_35 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h7_35 (unit7_35 t) (by norm_num) b2
  have r7_36 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h7_36 (unit7_36 t) (by norm_num) b2
  have r7_45 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h7_45 (unit7_45 t) (by norm_num) b3
  have r8_36 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h8_36 (unit8_36 t) (by norm_num) b2
  have r8_37 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h8_37 (unit8_37 t) (by norm_num) b2
  have r8_46 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h8_46 (unit8_46 t) (by norm_num) b3
  have r9_37 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h9_37 (unit9_37 t) (by norm_num) b2
  have r9_38 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h9_38 (unit9_38 t) (by norm_num) b2
  have r9_46 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h9_46 (unit9_46 t) (by norm_num) b3
  have r10_38 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h10_38 (unit10_38 t) (by norm_num) b2
  have r10_39 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h10_39 (unit10_39 t) (by norm_num) b2
  have r10_47 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h10_47 (unit10_47 t) (by norm_num) b3
  have r11_39 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h11_39 (unit11_39 t) (by norm_num) b2
  have r11_40 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h11_40 (unit11_40 t) (by norm_num) b2
  have r11_47 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h11_47 (unit11_47 t) (by norm_num) b3
  have r12_40 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h12_40 (unit12_40 t) (by norm_num) b2
  have r12_41 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h12_41 (unit12_41 t) (by norm_num) b2
  have r12_48 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h12_48 (unit12_48 t) (by norm_num) b3
  have r13_28 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h13_28 (unit13_28 t) (by norm_num) b2
  have r13_41 := weakEdge (w:=(a-1)) (m:=2469796037) hy.h13_41 (unit13_41 t) (by norm_num) b2
  have r13_48 := weakEdge (w:=(a*(a-1))) (m:=3079785283) hy.h13_48 (unit13_48 t) (by norm_num) b3
  have r14_28 := weakEdge (w:=(a*e)) (m:=14178947925) hy.h14_28 (unit14_28 t) (by norm_num) b4
  have r14_42 := weakEdge (w:=e) (m:=11370633395) hy.h14_42 (unit14_42 t) (by norm_num) b5
  have r14_48 := weakEdge (w:=e) (m:=11370633395) hy.h14_48 (unit14_48 t) (by norm_num) b5
  have r15_40 := weakEdge (w:=(a*e)) (m:=14178947925) hy.h15_40 (unit15_40 t) (by norm_num) b4
  have r15_47 := weakEdge (w:=e) (m:=11370633395) hy.h15_47 (unit15_47 t) (by norm_num) b5
  have r15_48 := weakEdge (w:=e) (m:=11370633395) hy.h15_48 (unit15_48 t) (by norm_num) b5
  have r16_38 := weakEdge (w:=(a*e)) (m:=14178947925) hy.h16_38 (unit16_38 t) (by norm_num) b4
  have r16_46 := weakEdge (w:=e) (m:=11370633395) hy.h16_46 (unit16_46 t) (by norm_num) b5
  have r16_47 := weakEdge (w:=e) (m:=11370633395) hy.h16_47 (unit16_47 t) (by norm_num) b5
  have r17_36 := weakEdge (w:=(a*e)) (m:=14178947925) hy.h17_36 (unit17_36 t) (by norm_num) b4
  have r17_45 := weakEdge (w:=e) (m:=11370633395) hy.h17_45 (unit17_45 t) (by norm_num) b5
  have r17_46 := weakEdge (w:=e) (m:=11370633395) hy.h17_46 (unit17_46 t) (by norm_num) b5
  have r18_34 := weakEdge (w:=(a*e)) (m:=14178947925) hy.h18_34 (unit18_34 t) (by norm_num) b4
  have r18_44 := weakEdge (w:=e) (m:=11370633395) hy.h18_44 (unit18_44 t) (by norm_num) b5
  have r18_45 := weakEdge (w:=e) (m:=11370633395) hy.h18_45 (unit18_45 t) (by norm_num) b5
  have r19_32 := weakEdge (w:=(a*e)) (m:=14178947925) hy.h19_32 (unit19_32 t) (by norm_num) b4
  have r19_43 := weakEdge (w:=e) (m:=11370633395) hy.h19_43 (unit19_43 t) (by norm_num) b5
  have r19_44 := weakEdge (w:=e) (m:=11370633395) hy.h19_44 (unit19_44 t) (by norm_num) b5
  have r20_30 := weakEdge (w:=(a*e)) (m:=14178947925) hy.h20_30 (unit20_30 t) (by norm_num) b4
  have r20_42 := weakEdge (w:=e) (m:=11370633395) hy.h20_42 (unit20_42 t) (by norm_num) b5
  have r20_43 := weakEdge (w:=e) (m:=11370633395) hy.h20_43 (unit20_43 t) (by norm_num) b5
  have r21_42 := weakEdge (w:=f) (m:=5888099813) hy.h21_42 (unit21_42 t) (by norm_num) b6
  have r21_43 := weakEdge (w:=f) (m:=5888099813) hy.h21_43 (unit21_43 t) (by norm_num) b6
  have r21_49 := weakEdge (w:=(a*f)) (m:=7342340372) hy.h21_49 (unit21_49 t) (by norm_num) b7
  have r22_43 := weakEdge (w:=f) (m:=5888099813) hy.h22_43 (unit22_43 t) (by norm_num) b6
  have r22_44 := weakEdge (w:=f) (m:=5888099813) hy.h22_44 (unit22_44 t) (by norm_num) b6
  have r22_49 := weakEdge (w:=(a*f)) (m:=7342340372) hy.h22_49 (unit22_49 t) (by norm_num) b7
  have r23_44 := weakEdge (w:=f) (m:=5888099813) hy.h23_44 (unit23_44 t) (by norm_num) b6
  have r23_45 := weakEdge (w:=f) (m:=5888099813) hy.h23_45 (unit23_45 t) (by norm_num) b6
  have r23_49 := weakEdge (w:=(a*f)) (m:=7342340372) hy.h23_49 (unit23_49 t) (by norm_num) b7
  have r24_45 := weakEdge (w:=f) (m:=5888099813) hy.h24_45 (unit24_45 t) (by norm_num) b6
  have r24_46 := weakEdge (w:=f) (m:=5888099813) hy.h24_46 (unit24_46 t) (by norm_num) b6
  have r24_49 := weakEdge (w:=(a*f)) (m:=7342340372) hy.h24_49 (unit24_49 t) (by norm_num) b7
  have r25_42 := weakEdge (w:=f) (m:=5888099813) hy.h25_42 (unit25_42 t) (by norm_num) b6
  have r25_48 := weakEdge (w:=f) (m:=5888099813) hy.h25_48 (unit25_48 t) (by norm_num) b6
  have r25_49 := weakEdge (w:=(a*f)) (m:=7342340372) hy.h25_49 (unit25_49 t) (by norm_num) b7
  have r26_47 := weakEdge (w:=f) (m:=5888099813) hy.h26_47 (unit26_47 t) (by norm_num) b6
  have r26_48 := weakEdge (w:=f) (m:=5888099813) hy.h26_48 (unit26_48 t) (by norm_num) b6
  have r26_49 := weakEdge (w:=(a*f)) (m:=7342340372) hy.h26_49 (unit26_49 t) (by norm_num) b7
  have r27_46 := weakEdge (w:=f) (m:=5888099813) hy.h27_46 (unit27_46 t) (by norm_num) b6
  have r27_47 := weakEdge (w:=f) (m:=5888099813) hy.h27_47 (unit27_47 t) (by norm_num) b6
  have r27_49 := weakEdge (w:=(a*f)) (m:=7342340372) hy.h27_49 (unit27_49 t) (by norm_num) b7
  have r28_50 := weakEdge (w:=b) (m:=13840429432) hy.h28_50 (unit28_50 t) (by norm_num) b1
  have r28_51 := weakEdge (w:=b) (m:=13840429432) hy.h28_51 (unit28_51 t) (by norm_num) b1
  have r29_51 := weakEdge (w:=1) (m:=10000000000) hy.h29_51 (unit29_51 t) (by norm_num) (by norm_num)
  have r29_52 := weakEdge (w:=1) (m:=10000000000) hy.h29_52 (unit29_52 t) (by norm_num) (by norm_num)
  have r30_52 := weakEdge (w:=b) (m:=13840429432) hy.h30_52 (unit30_52 t) (by norm_num) b1
  have r30_53 := weakEdge (w:=b) (m:=13840429432) hy.h30_53 (unit30_53 t) (by norm_num) b1
  have r31_53 := weakEdge (w:=1) (m:=10000000000) hy.h31_53 (unit31_53 t) (by norm_num) (by norm_num)
  have r31_54 := weakEdge (w:=1) (m:=10000000000) hy.h31_54 (unit31_54 t) (by norm_num) (by norm_num)
  have r32_54 := weakEdge (w:=b) (m:=13840429432) hy.h32_54 (unit32_54 t) (by norm_num) b1
  have r32_55 := weakEdge (w:=b) (m:=13840429432) hy.h32_55 (unit32_55 t) (by norm_num) b1
  have r33_55 := weakEdge (w:=1) (m:=10000000000) hy.h33_55 (unit33_55 t) (by norm_num) (by norm_num)
  have r33_56 := weakEdge (w:=1) (m:=10000000000) hy.h33_56 (unit33_56 t) (by norm_num) (by norm_num)
  have r34_56 := weakEdge (w:=b) (m:=13840429432) hy.h34_56 (unit34_56 t) (by norm_num) b1
  have r34_57 := weakEdge (w:=b) (m:=13840429432) hy.h34_57 (unit34_57 t) (by norm_num) b1
  have r35_57 := weakEdge (w:=1) (m:=10000000000) hy.h35_57 (unit35_57 t) (by norm_num) (by norm_num)
  have r35_58 := weakEdge (w:=1) (m:=10000000000) hy.h35_58 (unit35_58 t) (by norm_num) (by norm_num)
  have r36_58 := weakEdge (w:=b) (m:=13840429432) hy.h36_58 (unit36_58 t) (by norm_num) b1
  have r36_59 := weakEdge (w:=b) (m:=13840429432) hy.h36_59 (unit36_59 t) (by norm_num) b1
  have r37_59 := weakEdge (w:=1) (m:=10000000000) hy.h37_59 (unit37_59 t) (by norm_num) (by norm_num)
  have r37_60 := weakEdge (w:=1) (m:=10000000000) hy.h37_60 (unit37_60 t) (by norm_num) (by norm_num)
  have r38_60 := weakEdge (w:=b) (m:=13840429432) hy.h38_60 (unit38_60 t) (by norm_num) b1
  have r38_61 := weakEdge (w:=b) (m:=13840429432) hy.h38_61 (unit38_61 t) (by norm_num) b1
  have r39_61 := weakEdge (w:=1) (m:=10000000000) hy.h39_61 (unit39_61 t) (by norm_num) (by norm_num)
  have r39_62 := weakEdge (w:=1) (m:=10000000000) hy.h39_62 (unit39_62 t) (by norm_num) (by norm_num)
  have r40_62 := weakEdge (w:=b) (m:=13840429432) hy.h40_62 (unit40_62 t) (by norm_num) b1
  have r40_63 := weakEdge (w:=b) (m:=13840429432) hy.h40_63 (unit40_63 t) (by norm_num) b1
  have r41_50 := weakEdge (w:=1) (m:=10000000000) hy.h41_50 (unit41_50 t) (by norm_num) (by norm_num)
  have r41_63 := weakEdge (w:=1) (m:=10000000000) hy.h41_63 (unit41_63 t) (by norm_num) (by norm_num)
  unfold rods stress
  linear_combination r0_28 + r0_29 + r0_42 + r1_29 + r1_30 + r1_42 + r2_30 + r2_31 + r2_43 + r3_31 + r3_32 + r3_43 + r4_32 + r4_33 + r4_44 + r5_33 + r5_34 + r5_44 + r6_34 + r6_35 + r6_45 + r7_35 + r7_36 + r7_45 + r8_36 + r8_37 + r8_46 + r9_37 + r9_38 + r9_46 + r10_38 + r10_39 + r10_47 + r11_39 + r11_40 + r11_47 + r12_40 + r12_41 + r12_48 + r13_28 + r13_41 + r13_48 + r14_28 + r14_42 + r14_48 + r15_40 + r15_47 + r15_48 + r16_38 + r16_46 + r16_47 + r17_36 + r17_45 + r17_46 + r18_34 + r18_44 + r18_45 + r19_32 + r19_43 + r19_44 + r20_30 + r20_42 + r20_43 + r21_42 + r21_43 + r21_49 + r22_43 + r22_44 + r22_49 + r23_44 + r23_45 + r23_49 + r24_45 + r24_46 + r24_49 + r25_42 + r25_48 + r25_49 + r26_47 + r26_48 + r26_49 + r27_46 + r27_47 + r27_49 + r28_50 + r28_51 + r29_51 + r29_52 + r30_52 + r30_53 + r31_53 + r31_54 + r32_54 + r32_55 + r33_55 + r33_56 + r34_56 + r34_57 + r35_57 + r35_58 + r36_58 + r36_59 + r37_59 + r37_60 + r38_60 + r38_61 + r39_61 + r39_62 + r40_62 + r40_63 + r41_50 + r41_63

theorem margin (t : ℝ) (u : ℕ → ℝ) (a : Window t u) (h : u 0=0) :
    (10:ℝ)^10*load*totalRad u + 7000*shiftSq u ≤ cost (fun i => motion (phase t i) (u i)) := by
  have main : budget u + slack u ≤ cost (fun i => motion (phase t i) (u i)) := by
    unfold budget slack cost
    linear_combination row0 t u a + row1 t u a + row2 t u a + row3 t u a + row4 t u a + row5 t u a + row6 t u a + row7 t u a + row8 t u a + row9 t u a + row10 t u a + row11 t u a + row12 t u a
  rw [quadEnergy u h,slackEnergy] at main
  have sq : 0 ≤ shiftSq u := by unfold shiftSq; positivity
  have rad : 0 ≤ totalRad u := by
    unfold totalRad
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((radialBound (u 0)).1) (radialBound (u 1)).1) (radialBound (u 2)).1) (radialBound (u 3)).1) (radialBound (u 4)).1) (radialBound (u 5)).1) (radialBound (u 6)).1) (radialBound (u 7)).1) (radialBound (u 8)).1) (radialBound (u 9)).1) (radialBound (u 10)).1) (radialBound (u 11)).1) (radialBound (u 12)).1) (radialBound (u 13)).1
  have le : (10:ℝ)^10*load ≤ 3840429441 := by
    unfold load b
    linarith [aRange.2,a2Range.1]
  linarith only [main,sq,mul_le_mul_of_nonneg_right le rad,BoundaryNonneg u]

end
end DiskCover.TwentyTwo.Stress
