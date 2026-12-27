import DiskCovering.N22.Lower.Rods22
import DiskCovering.N22.Lower.Balance22
import DiskCovering.N22.Lower.Units22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel Energy
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

structure Strict (y : Points) : Prop where
  h0_28 : dist2 (y 0) (y 28) < candidate^2
  h0_29 : dist2 (y 0) (y 29) < candidate^2
  h0_42 : dist2 (y 0) (y 42) < candidate^2
  h1_29 : dist2 (y 1) (y 29) < candidate^2
  h1_30 : dist2 (y 1) (y 30) < candidate^2
  h1_42 : dist2 (y 1) (y 42) < candidate^2
  h2_30 : dist2 (y 2) (y 30) < candidate^2
  h2_31 : dist2 (y 2) (y 31) < candidate^2
  h2_43 : dist2 (y 2) (y 43) < candidate^2
  h3_31 : dist2 (y 3) (y 31) < candidate^2
  h3_32 : dist2 (y 3) (y 32) < candidate^2
  h3_43 : dist2 (y 3) (y 43) < candidate^2
  h4_32 : dist2 (y 4) (y 32) < candidate^2
  h4_33 : dist2 (y 4) (y 33) < candidate^2
  h4_44 : dist2 (y 4) (y 44) < candidate^2
  h5_33 : dist2 (y 5) (y 33) < candidate^2
  h5_34 : dist2 (y 5) (y 34) < candidate^2
  h5_44 : dist2 (y 5) (y 44) < candidate^2
  h6_34 : dist2 (y 6) (y 34) < candidate^2
  h6_35 : dist2 (y 6) (y 35) < candidate^2
  h6_45 : dist2 (y 6) (y 45) < candidate^2
  h7_35 : dist2 (y 7) (y 35) < candidate^2
  h7_36 : dist2 (y 7) (y 36) < candidate^2
  h7_45 : dist2 (y 7) (y 45) < candidate^2
  h8_36 : dist2 (y 8) (y 36) < candidate^2
  h8_37 : dist2 (y 8) (y 37) < candidate^2
  h8_46 : dist2 (y 8) (y 46) < candidate^2
  h9_37 : dist2 (y 9) (y 37) < candidate^2
  h9_38 : dist2 (y 9) (y 38) < candidate^2
  h9_46 : dist2 (y 9) (y 46) < candidate^2
  h10_38 : dist2 (y 10) (y 38) < candidate^2
  h10_39 : dist2 (y 10) (y 39) < candidate^2
  h10_47 : dist2 (y 10) (y 47) < candidate^2
  h11_39 : dist2 (y 11) (y 39) < candidate^2
  h11_40 : dist2 (y 11) (y 40) < candidate^2
  h11_47 : dist2 (y 11) (y 47) < candidate^2
  h12_40 : dist2 (y 12) (y 40) < candidate^2
  h12_41 : dist2 (y 12) (y 41) < candidate^2
  h12_48 : dist2 (y 12) (y 48) < candidate^2
  h13_28 : dist2 (y 13) (y 28) < candidate^2
  h13_41 : dist2 (y 13) (y 41) < candidate^2
  h13_48 : dist2 (y 13) (y 48) < candidate^2
  h14_28 : dist2 (y 14) (y 28) < candidate^2
  h14_42 : dist2 (y 14) (y 42) < candidate^2
  h14_48 : dist2 (y 14) (y 48) < candidate^2
  h15_40 : dist2 (y 15) (y 40) < candidate^2
  h15_47 : dist2 (y 15) (y 47) < candidate^2
  h15_48 : dist2 (y 15) (y 48) < candidate^2
  h16_38 : dist2 (y 16) (y 38) < candidate^2
  h16_46 : dist2 (y 16) (y 46) < candidate^2
  h16_47 : dist2 (y 16) (y 47) < candidate^2
  h17_36 : dist2 (y 17) (y 36) < candidate^2
  h17_45 : dist2 (y 17) (y 45) < candidate^2
  h17_46 : dist2 (y 17) (y 46) < candidate^2
  h18_34 : dist2 (y 18) (y 34) < candidate^2
  h18_44 : dist2 (y 18) (y 44) < candidate^2
  h18_45 : dist2 (y 18) (y 45) < candidate^2
  h19_32 : dist2 (y 19) (y 32) < candidate^2
  h19_43 : dist2 (y 19) (y 43) < candidate^2
  h19_44 : dist2 (y 19) (y 44) < candidate^2
  h20_30 : dist2 (y 20) (y 30) < candidate^2
  h20_42 : dist2 (y 20) (y 42) < candidate^2
  h20_43 : dist2 (y 20) (y 43) < candidate^2
  h21_42 : dist2 (y 21) (y 42) < candidate^2
  h21_43 : dist2 (y 21) (y 43) < candidate^2
  h21_49 : dist2 (y 21) (y 49) < candidate^2
  h22_43 : dist2 (y 22) (y 43) < candidate^2
  h22_44 : dist2 (y 22) (y 44) < candidate^2
  h22_49 : dist2 (y 22) (y 49) < candidate^2
  h23_44 : dist2 (y 23) (y 44) < candidate^2
  h23_45 : dist2 (y 23) (y 45) < candidate^2
  h23_49 : dist2 (y 23) (y 49) < candidate^2
  h24_45 : dist2 (y 24) (y 45) < candidate^2
  h24_46 : dist2 (y 24) (y 46) < candidate^2
  h24_49 : dist2 (y 24) (y 49) < candidate^2
  h25_42 : dist2 (y 25) (y 42) < candidate^2
  h25_48 : dist2 (y 25) (y 48) < candidate^2
  h25_49 : dist2 (y 25) (y 49) < candidate^2
  h26_47 : dist2 (y 26) (y 47) < candidate^2
  h26_48 : dist2 (y 26) (y 48) < candidate^2
  h26_49 : dist2 (y 26) (y 49) < candidate^2
  h27_46 : dist2 (y 27) (y 46) < candidate^2
  h27_47 : dist2 (y 27) (y 47) < candidate^2
  h27_49 : dist2 (y 27) (y 49) < candidate^2
  h28_50 : dist2 (y 28) (y 50) < candidate^2
  h28_51 : dist2 (y 28) (y 51) < candidate^2
  h29_51 : dist2 (y 29) (y 51) < candidate^2
  h29_52 : dist2 (y 29) (y 52) < candidate^2
  h30_52 : dist2 (y 30) (y 52) < candidate^2
  h30_53 : dist2 (y 30) (y 53) < candidate^2
  h31_53 : dist2 (y 31) (y 53) < candidate^2
  h31_54 : dist2 (y 31) (y 54) < candidate^2
  h32_54 : dist2 (y 32) (y 54) < candidate^2
  h32_55 : dist2 (y 32) (y 55) < candidate^2
  h33_55 : dist2 (y 33) (y 55) < candidate^2
  h33_56 : dist2 (y 33) (y 56) < candidate^2
  h34_56 : dist2 (y 34) (y 56) < candidate^2
  h34_57 : dist2 (y 34) (y 57) < candidate^2
  h35_57 : dist2 (y 35) (y 57) < candidate^2
  h35_58 : dist2 (y 35) (y 58) < candidate^2
  h36_58 : dist2 (y 36) (y 58) < candidate^2
  h36_59 : dist2 (y 36) (y 59) < candidate^2
  h37_59 : dist2 (y 37) (y 59) < candidate^2
  h37_60 : dist2 (y 37) (y 60) < candidate^2
  h38_60 : dist2 (y 38) (y 60) < candidate^2
  h38_61 : dist2 (y 38) (y 61) < candidate^2
  h39_61 : dist2 (y 39) (y 61) < candidate^2
  h39_62 : dist2 (y 39) (y 62) < candidate^2
  h40_62 : dist2 (y 40) (y 62) < candidate^2
  h40_63 : dist2 (y 40) (y 63) < candidate^2
  h41_50 : dist2 (y 41) (y 50) < candidate^2
  h41_63 : dist2 (y 41) (y 63) < candidate^2
def stress (d z : Points) :=
  ((a-1)*force d z 0 28+(a-1)*force d z 28 0)
 + ((a-1)*force d z 0 29+(a-1)*force d z 29 0)
 + ((a*(a-1))*force d z 0 42+(a*(a-1))*force d z 42 0)
 + ((a-1)*force d z 1 29+(a-1)*force d z 29 1)
 + ((a-1)*force d z 1 30+(a-1)*force d z 30 1)
 + ((a*(a-1))*force d z 1 42+(a*(a-1))*force d z 42 1)
 + ((a-1)*force d z 2 30+(a-1)*force d z 30 2)
 + ((a-1)*force d z 2 31+(a-1)*force d z 31 2)
 + ((a*(a-1))*force d z 2 43+(a*(a-1))*force d z 43 2)
 + ((a-1)*force d z 3 31+(a-1)*force d z 31 3)
 + ((a-1)*force d z 3 32+(a-1)*force d z 32 3)
 + ((a*(a-1))*force d z 3 43+(a*(a-1))*force d z 43 3)
 + ((a-1)*force d z 4 32+(a-1)*force d z 32 4)
 + ((a-1)*force d z 4 33+(a-1)*force d z 33 4)
 + ((a*(a-1))*force d z 4 44+(a*(a-1))*force d z 44 4)
 + ((a-1)*force d z 5 33+(a-1)*force d z 33 5)
 + ((a-1)*force d z 5 34+(a-1)*force d z 34 5)
 + ((a*(a-1))*force d z 5 44+(a*(a-1))*force d z 44 5)
 + ((a-1)*force d z 6 34+(a-1)*force d z 34 6)
 + ((a-1)*force d z 6 35+(a-1)*force d z 35 6)
 + ((a*(a-1))*force d z 6 45+(a*(a-1))*force d z 45 6)
 + ((a-1)*force d z 7 35+(a-1)*force d z 35 7)
 + ((a-1)*force d z 7 36+(a-1)*force d z 36 7)
 + ((a*(a-1))*force d z 7 45+(a*(a-1))*force d z 45 7)
 + ((a-1)*force d z 8 36+(a-1)*force d z 36 8)
 + ((a-1)*force d z 8 37+(a-1)*force d z 37 8)
 + ((a*(a-1))*force d z 8 46+(a*(a-1))*force d z 46 8)
 + ((a-1)*force d z 9 37+(a-1)*force d z 37 9)
 + ((a-1)*force d z 9 38+(a-1)*force d z 38 9)
 + ((a*(a-1))*force d z 9 46+(a*(a-1))*force d z 46 9)
 + ((a-1)*force d z 10 38+(a-1)*force d z 38 10)
 + ((a-1)*force d z 10 39+(a-1)*force d z 39 10)
 + ((a*(a-1))*force d z 10 47+(a*(a-1))*force d z 47 10)
 + ((a-1)*force d z 11 39+(a-1)*force d z 39 11)
 + ((a-1)*force d z 11 40+(a-1)*force d z 40 11)
 + ((a*(a-1))*force d z 11 47+(a*(a-1))*force d z 47 11)
 + ((a-1)*force d z 12 40+(a-1)*force d z 40 12)
 + ((a-1)*force d z 12 41+(a-1)*force d z 41 12)
 + ((a*(a-1))*force d z 12 48+(a*(a-1))*force d z 48 12)
 + ((a-1)*force d z 13 28+(a-1)*force d z 28 13)
 + ((a-1)*force d z 13 41+(a-1)*force d z 41 13)
 + ((a*(a-1))*force d z 13 48+(a*(a-1))*force d z 48 13)
 + ((a*e)*force d z 14 28+(a*e)*force d z 28 14)
 + (e*force d z 14 42+e*force d z 42 14)
 + (e*force d z 14 48+e*force d z 48 14)
 + ((a*e)*force d z 15 40+(a*e)*force d z 40 15)
 + (e*force d z 15 47+e*force d z 47 15)
 + (e*force d z 15 48+e*force d z 48 15)
 + ((a*e)*force d z 16 38+(a*e)*force d z 38 16)
 + (e*force d z 16 46+e*force d z 46 16)
 + (e*force d z 16 47+e*force d z 47 16)
 + ((a*e)*force d z 17 36+(a*e)*force d z 36 17)
 + (e*force d z 17 45+e*force d z 45 17)
 + (e*force d z 17 46+e*force d z 46 17)
 + ((a*e)*force d z 18 34+(a*e)*force d z 34 18)
 + (e*force d z 18 44+e*force d z 44 18)
 + (e*force d z 18 45+e*force d z 45 18)
 + ((a*e)*force d z 19 32+(a*e)*force d z 32 19)
 + (e*force d z 19 43+e*force d z 43 19)
 + (e*force d z 19 44+e*force d z 44 19)
 + ((a*e)*force d z 20 30+(a*e)*force d z 30 20)
 + (e*force d z 20 42+e*force d z 42 20)
 + (e*force d z 20 43+e*force d z 43 20)
 + (f*force d z 21 42+f*force d z 42 21)
 + (f*force d z 21 43+f*force d z 43 21)
 + ((a*f)*force d z 21 49+(a*f)*force d z 49 21)
 + (f*force d z 22 43+f*force d z 43 22)
 + (f*force d z 22 44+f*force d z 44 22)
 + ((a*f)*force d z 22 49+(a*f)*force d z 49 22)
 + (f*force d z 23 44+f*force d z 44 23)
 + (f*force d z 23 45+f*force d z 45 23)
 + ((a*f)*force d z 23 49+(a*f)*force d z 49 23)
 + (f*force d z 24 45+f*force d z 45 24)
 + (f*force d z 24 46+f*force d z 46 24)
 + ((a*f)*force d z 24 49+(a*f)*force d z 49 24)
 + (f*force d z 25 42+f*force d z 42 25)
 + (f*force d z 25 48+f*force d z 48 25)
 + ((a*f)*force d z 25 49+(a*f)*force d z 49 25)
 + (f*force d z 26 47+f*force d z 47 26)
 + (f*force d z 26 48+f*force d z 48 26)
 + ((a*f)*force d z 26 49+(a*f)*force d z 49 26)
 + (f*force d z 27 46+f*force d z 46 27)
 + (f*force d z 27 47+f*force d z 47 27)
 + ((a*f)*force d z 27 49+(a*f)*force d z 49 27)
 + (b*force d z 28 50+b*force d z 50 28)
 + (b*force d z 28 51+b*force d z 51 28)
 + (1*force d z 29 51+1*force d z 51 29)
 + (1*force d z 29 52+1*force d z 52 29)
 + (b*force d z 30 52+b*force d z 52 30)
 + (b*force d z 30 53+b*force d z 53 30)
 + (1*force d z 31 53+1*force d z 53 31)
 + (1*force d z 31 54+1*force d z 54 31)
 + (b*force d z 32 54+b*force d z 54 32)
 + (b*force d z 32 55+b*force d z 55 32)
 + (1*force d z 33 55+1*force d z 55 33)
 + (1*force d z 33 56+1*force d z 56 33)
 + (b*force d z 34 56+b*force d z 56 34)
 + (b*force d z 34 57+b*force d z 57 34)
 + (1*force d z 35 57+1*force d z 57 35)
 + (1*force d z 35 58+1*force d z 58 35)
 + (b*force d z 36 58+b*force d z 58 36)
 + (b*force d z 36 59+b*force d z 59 36)
 + (1*force d z 37 59+1*force d z 59 37)
 + (1*force d z 37 60+1*force d z 60 37)
 + (b*force d z 38 60+b*force d z 60 38)
 + (b*force d z 38 61+b*force d z 61 38)
 + (1*force d z 39 61+1*force d z 61 39)
 + (1*force d z 39 62+1*force d z 62 39)
 + (b*force d z 40 62+b*force d z 62 40)
 + (b*force d z 40 63+b*force d z 63 40)
 + (1*force d z 41 50+1*force d z 50 41)
 + (1*force d z 41 63+1*force d z 63 41)

theorem shorter (y : Points) (t : ℝ) (hy : Strict y) :
    rods (delta y (frame t)) + 10^10*stress (delta y (frame t)) (frame t) < 0 := by
  obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := weights
  have r0_28 := edge (w:=(a-1)) (m:=2469796037) hy.h0_28 (unit0_28 t) (by norm_num) b2
  have r0_29 := edge (w:=(a-1)) (m:=2469796037) hy.h0_29 (unit0_29 t) (by norm_num) b2
  have r0_42 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h0_42 (unit0_42 t) (by norm_num) b3
  have r1_29 := edge (w:=(a-1)) (m:=2469796037) hy.h1_29 (unit1_29 t) (by norm_num) b2
  have r1_30 := edge (w:=(a-1)) (m:=2469796037) hy.h1_30 (unit1_30 t) (by norm_num) b2
  have r1_42 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h1_42 (unit1_42 t) (by norm_num) b3
  have r2_30 := edge (w:=(a-1)) (m:=2469796037) hy.h2_30 (unit2_30 t) (by norm_num) b2
  have r2_31 := edge (w:=(a-1)) (m:=2469796037) hy.h2_31 (unit2_31 t) (by norm_num) b2
  have r2_43 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h2_43 (unit2_43 t) (by norm_num) b3
  have r3_31 := edge (w:=(a-1)) (m:=2469796037) hy.h3_31 (unit3_31 t) (by norm_num) b2
  have r3_32 := edge (w:=(a-1)) (m:=2469796037) hy.h3_32 (unit3_32 t) (by norm_num) b2
  have r3_43 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h3_43 (unit3_43 t) (by norm_num) b3
  have r4_32 := edge (w:=(a-1)) (m:=2469796037) hy.h4_32 (unit4_32 t) (by norm_num) b2
  have r4_33 := edge (w:=(a-1)) (m:=2469796037) hy.h4_33 (unit4_33 t) (by norm_num) b2
  have r4_44 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h4_44 (unit4_44 t) (by norm_num) b3
  have r5_33 := edge (w:=(a-1)) (m:=2469796037) hy.h5_33 (unit5_33 t) (by norm_num) b2
  have r5_34 := edge (w:=(a-1)) (m:=2469796037) hy.h5_34 (unit5_34 t) (by norm_num) b2
  have r5_44 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h5_44 (unit5_44 t) (by norm_num) b3
  have r6_34 := edge (w:=(a-1)) (m:=2469796037) hy.h6_34 (unit6_34 t) (by norm_num) b2
  have r6_35 := edge (w:=(a-1)) (m:=2469796037) hy.h6_35 (unit6_35 t) (by norm_num) b2
  have r6_45 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h6_45 (unit6_45 t) (by norm_num) b3
  have r7_35 := edge (w:=(a-1)) (m:=2469796037) hy.h7_35 (unit7_35 t) (by norm_num) b2
  have r7_36 := edge (w:=(a-1)) (m:=2469796037) hy.h7_36 (unit7_36 t) (by norm_num) b2
  have r7_45 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h7_45 (unit7_45 t) (by norm_num) b3
  have r8_36 := edge (w:=(a-1)) (m:=2469796037) hy.h8_36 (unit8_36 t) (by norm_num) b2
  have r8_37 := edge (w:=(a-1)) (m:=2469796037) hy.h8_37 (unit8_37 t) (by norm_num) b2
  have r8_46 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h8_46 (unit8_46 t) (by norm_num) b3
  have r9_37 := edge (w:=(a-1)) (m:=2469796037) hy.h9_37 (unit9_37 t) (by norm_num) b2
  have r9_38 := edge (w:=(a-1)) (m:=2469796037) hy.h9_38 (unit9_38 t) (by norm_num) b2
  have r9_46 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h9_46 (unit9_46 t) (by norm_num) b3
  have r10_38 := edge (w:=(a-1)) (m:=2469796037) hy.h10_38 (unit10_38 t) (by norm_num) b2
  have r10_39 := edge (w:=(a-1)) (m:=2469796037) hy.h10_39 (unit10_39 t) (by norm_num) b2
  have r10_47 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h10_47 (unit10_47 t) (by norm_num) b3
  have r11_39 := edge (w:=(a-1)) (m:=2469796037) hy.h11_39 (unit11_39 t) (by norm_num) b2
  have r11_40 := edge (w:=(a-1)) (m:=2469796037) hy.h11_40 (unit11_40 t) (by norm_num) b2
  have r11_47 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h11_47 (unit11_47 t) (by norm_num) b3
  have r12_40 := edge (w:=(a-1)) (m:=2469796037) hy.h12_40 (unit12_40 t) (by norm_num) b2
  have r12_41 := edge (w:=(a-1)) (m:=2469796037) hy.h12_41 (unit12_41 t) (by norm_num) b2
  have r12_48 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h12_48 (unit12_48 t) (by norm_num) b3
  have r13_28 := edge (w:=(a-1)) (m:=2469796037) hy.h13_28 (unit13_28 t) (by norm_num) b2
  have r13_41 := edge (w:=(a-1)) (m:=2469796037) hy.h13_41 (unit13_41 t) (by norm_num) b2
  have r13_48 := edge (w:=(a*(a-1))) (m:=3079785283) hy.h13_48 (unit13_48 t) (by norm_num) b3
  have r14_28 := edge (w:=(a*e)) (m:=14178947925) hy.h14_28 (unit14_28 t) (by norm_num) b4
  have r14_42 := edge (w:=e) (m:=11370633395) hy.h14_42 (unit14_42 t) (by norm_num) b5
  have r14_48 := edge (w:=e) (m:=11370633395) hy.h14_48 (unit14_48 t) (by norm_num) b5
  have r15_40 := edge (w:=(a*e)) (m:=14178947925) hy.h15_40 (unit15_40 t) (by norm_num) b4
  have r15_47 := edge (w:=e) (m:=11370633395) hy.h15_47 (unit15_47 t) (by norm_num) b5
  have r15_48 := edge (w:=e) (m:=11370633395) hy.h15_48 (unit15_48 t) (by norm_num) b5
  have r16_38 := edge (w:=(a*e)) (m:=14178947925) hy.h16_38 (unit16_38 t) (by norm_num) b4
  have r16_46 := edge (w:=e) (m:=11370633395) hy.h16_46 (unit16_46 t) (by norm_num) b5
  have r16_47 := edge (w:=e) (m:=11370633395) hy.h16_47 (unit16_47 t) (by norm_num) b5
  have r17_36 := edge (w:=(a*e)) (m:=14178947925) hy.h17_36 (unit17_36 t) (by norm_num) b4
  have r17_45 := edge (w:=e) (m:=11370633395) hy.h17_45 (unit17_45 t) (by norm_num) b5
  have r17_46 := edge (w:=e) (m:=11370633395) hy.h17_46 (unit17_46 t) (by norm_num) b5
  have r18_34 := edge (w:=(a*e)) (m:=14178947925) hy.h18_34 (unit18_34 t) (by norm_num) b4
  have r18_44 := edge (w:=e) (m:=11370633395) hy.h18_44 (unit18_44 t) (by norm_num) b5
  have r18_45 := edge (w:=e) (m:=11370633395) hy.h18_45 (unit18_45 t) (by norm_num) b5
  have r19_32 := edge (w:=(a*e)) (m:=14178947925) hy.h19_32 (unit19_32 t) (by norm_num) b4
  have r19_43 := edge (w:=e) (m:=11370633395) hy.h19_43 (unit19_43 t) (by norm_num) b5
  have r19_44 := edge (w:=e) (m:=11370633395) hy.h19_44 (unit19_44 t) (by norm_num) b5
  have r20_30 := edge (w:=(a*e)) (m:=14178947925) hy.h20_30 (unit20_30 t) (by norm_num) b4
  have r20_42 := edge (w:=e) (m:=11370633395) hy.h20_42 (unit20_42 t) (by norm_num) b5
  have r20_43 := edge (w:=e) (m:=11370633395) hy.h20_43 (unit20_43 t) (by norm_num) b5
  have r21_42 := edge (w:=f) (m:=5888099813) hy.h21_42 (unit21_42 t) (by norm_num) b6
  have r21_43 := edge (w:=f) (m:=5888099813) hy.h21_43 (unit21_43 t) (by norm_num) b6
  have r21_49 := edge (w:=(a*f)) (m:=7342340372) hy.h21_49 (unit21_49 t) (by norm_num) b7
  have r22_43 := edge (w:=f) (m:=5888099813) hy.h22_43 (unit22_43 t) (by norm_num) b6
  have r22_44 := edge (w:=f) (m:=5888099813) hy.h22_44 (unit22_44 t) (by norm_num) b6
  have r22_49 := edge (w:=(a*f)) (m:=7342340372) hy.h22_49 (unit22_49 t) (by norm_num) b7
  have r23_44 := edge (w:=f) (m:=5888099813) hy.h23_44 (unit23_44 t) (by norm_num) b6
  have r23_45 := edge (w:=f) (m:=5888099813) hy.h23_45 (unit23_45 t) (by norm_num) b6
  have r23_49 := edge (w:=(a*f)) (m:=7342340372) hy.h23_49 (unit23_49 t) (by norm_num) b7
  have r24_45 := edge (w:=f) (m:=5888099813) hy.h24_45 (unit24_45 t) (by norm_num) b6
  have r24_46 := edge (w:=f) (m:=5888099813) hy.h24_46 (unit24_46 t) (by norm_num) b6
  have r24_49 := edge (w:=(a*f)) (m:=7342340372) hy.h24_49 (unit24_49 t) (by norm_num) b7
  have r25_42 := edge (w:=f) (m:=5888099813) hy.h25_42 (unit25_42 t) (by norm_num) b6
  have r25_48 := edge (w:=f) (m:=5888099813) hy.h25_48 (unit25_48 t) (by norm_num) b6
  have r25_49 := edge (w:=(a*f)) (m:=7342340372) hy.h25_49 (unit25_49 t) (by norm_num) b7
  have r26_47 := edge (w:=f) (m:=5888099813) hy.h26_47 (unit26_47 t) (by norm_num) b6
  have r26_48 := edge (w:=f) (m:=5888099813) hy.h26_48 (unit26_48 t) (by norm_num) b6
  have r26_49 := edge (w:=(a*f)) (m:=7342340372) hy.h26_49 (unit26_49 t) (by norm_num) b7
  have r27_46 := edge (w:=f) (m:=5888099813) hy.h27_46 (unit27_46 t) (by norm_num) b6
  have r27_47 := edge (w:=f) (m:=5888099813) hy.h27_47 (unit27_47 t) (by norm_num) b6
  have r27_49 := edge (w:=(a*f)) (m:=7342340372) hy.h27_49 (unit27_49 t) (by norm_num) b7
  have r28_50 := edge (w:=b) (m:=13840429432) hy.h28_50 (unit28_50 t) (by norm_num) b1
  have r28_51 := edge (w:=b) (m:=13840429432) hy.h28_51 (unit28_51 t) (by norm_num) b1
  have r29_51 := edge (w:=1) (m:=10000000000) hy.h29_51 (unit29_51 t) (by norm_num) (by norm_num)
  have r29_52 := edge (w:=1) (m:=10000000000) hy.h29_52 (unit29_52 t) (by norm_num) (by norm_num)
  have r30_52 := edge (w:=b) (m:=13840429432) hy.h30_52 (unit30_52 t) (by norm_num) b1
  have r30_53 := edge (w:=b) (m:=13840429432) hy.h30_53 (unit30_53 t) (by norm_num) b1
  have r31_53 := edge (w:=1) (m:=10000000000) hy.h31_53 (unit31_53 t) (by norm_num) (by norm_num)
  have r31_54 := edge (w:=1) (m:=10000000000) hy.h31_54 (unit31_54 t) (by norm_num) (by norm_num)
  have r32_54 := edge (w:=b) (m:=13840429432) hy.h32_54 (unit32_54 t) (by norm_num) b1
  have r32_55 := edge (w:=b) (m:=13840429432) hy.h32_55 (unit32_55 t) (by norm_num) b1
  have r33_55 := edge (w:=1) (m:=10000000000) hy.h33_55 (unit33_55 t) (by norm_num) (by norm_num)
  have r33_56 := edge (w:=1) (m:=10000000000) hy.h33_56 (unit33_56 t) (by norm_num) (by norm_num)
  have r34_56 := edge (w:=b) (m:=13840429432) hy.h34_56 (unit34_56 t) (by norm_num) b1
  have r34_57 := edge (w:=b) (m:=13840429432) hy.h34_57 (unit34_57 t) (by norm_num) b1
  have r35_57 := edge (w:=1) (m:=10000000000) hy.h35_57 (unit35_57 t) (by norm_num) (by norm_num)
  have r35_58 := edge (w:=1) (m:=10000000000) hy.h35_58 (unit35_58 t) (by norm_num) (by norm_num)
  have r36_58 := edge (w:=b) (m:=13840429432) hy.h36_58 (unit36_58 t) (by norm_num) b1
  have r36_59 := edge (w:=b) (m:=13840429432) hy.h36_59 (unit36_59 t) (by norm_num) b1
  have r37_59 := edge (w:=1) (m:=10000000000) hy.h37_59 (unit37_59 t) (by norm_num) (by norm_num)
  have r37_60 := edge (w:=1) (m:=10000000000) hy.h37_60 (unit37_60 t) (by norm_num) (by norm_num)
  have r38_60 := edge (w:=b) (m:=13840429432) hy.h38_60 (unit38_60 t) (by norm_num) b1
  have r38_61 := edge (w:=b) (m:=13840429432) hy.h38_61 (unit38_61 t) (by norm_num) b1
  have r39_61 := edge (w:=1) (m:=10000000000) hy.h39_61 (unit39_61 t) (by norm_num) (by norm_num)
  have r39_62 := edge (w:=1) (m:=10000000000) hy.h39_62 (unit39_62 t) (by norm_num) (by norm_num)
  have r40_62 := edge (w:=b) (m:=13840429432) hy.h40_62 (unit40_62 t) (by norm_num) b1
  have r40_63 := edge (w:=b) (m:=13840429432) hy.h40_63 (unit40_63 t) (by norm_num) b1
  have r41_50 := edge (w:=1) (m:=10000000000) hy.h41_50 (unit41_50 t) (by norm_num) (by norm_num)
  have r41_63 := edge (w:=1) (m:=10000000000) hy.h41_63 (unit41_63 t) (by norm_num) (by norm_num)
  unfold rods stress
  linear_combination r0_28 + r0_29 + r0_42 + r1_29 + r1_30 + r1_42 + r2_30 + r2_31 + r2_43 + r3_31 + r3_32 + r3_43 + r4_32 + r4_33 + r4_44 + r5_33 + r5_34 + r5_44 + r6_34 + r6_35 + r6_45 + r7_35 + r7_36 + r7_45 + r8_36 + r8_37 + r8_46 + r9_37 + r9_38 + r9_46 + r10_38 + r10_39 + r10_47 + r11_39 + r11_40 + r11_47 + r12_40 + r12_41 + r12_48 + r13_28 + r13_41 + r13_48 + r14_28 + r14_42 + r14_48 + r15_40 + r15_47 + r15_48 + r16_38 + r16_46 + r16_47 + r17_36 + r17_45 + r17_46 + r18_34 + r18_44 + r18_45 + r19_32 + r19_43 + r19_44 + r20_30 + r20_42 + r20_43 + r21_42 + r21_43 + r21_49 + r22_43 + r22_44 + r22_49 + r23_44 + r23_45 + r23_49 + r24_45 + r24_46 + r24_49 + r25_42 + r25_48 + r25_49 + r26_47 + r26_48 + r26_49 + r27_46 + r27_47 + r27_49 + r28_50 + r28_51 + r29_51 + r29_52 + r30_52 + r30_53 + r31_53 + r31_54 + r32_54 + r32_55 + r33_55 + r33_56 + r34_56 + r34_57 + r35_57 + r35_58 + r36_58 + r36_59 + r37_59 + r37_60 + r38_60 + r38_61 + r39_61 + r39_62 + r40_62 + r40_63 + r41_50 + r41_63

theorem cancel (d : Points) (t : ℝ) :
    stress d (frame t) = load*(work (d 50) (frame t 50) + work (d 51) (frame t 51) + work (d 52) (frame t 52) + work (d 53) (frame t 53) + work (d 54) (frame t 54) + work (d 55) (frame t 55) + work (d 56) (frame t 56) + work (d 57) (frame t 57) + work (d 58) (frame t 58) + work (d 59) (frame t 59) + work (d 60) (frame t 60) + work (d 61) (frame t 61) + work (d 62) (frame t 62) + work (d 63) (frame t 63)) := by
  unfold stress
  linear_combination balance0 d t + balance1 d t + balance2 d t + balance3 d t + balance4 d t + balance5 d t + balance6 d t + balance7 d t + balance8 d t + balance9 d t + balance10 d t + balance11 d t + balance12 d t + balance13 d t + balance14 d t + balance15 d t + balance16 d t + balance17 d t + balance18 d t + balance19 d t + balance20 d t + balance21 d t + balance22 d t + balance23 d t + balance24 d t + balance25 d t + balance26 d t + balance27 d t + balance28 d t + balance29 d t + balance30 d t + balance31 d t + balance32 d t + balance33 d t + balance34 d t + balance35 d t + balance36 d t + balance37 d t + balance38 d t + balance39 d t + balance40 d t + balance41 d t + balance42 d t + balance43 d t + balance44 d t + balance45 d t + balance46 d t + balance47 d t + balance48 d t + balance49 d t + balance50 d t + balance51 d t + balance52 d t + balance53 d t + balance54 d t + balance55 d t + balance56 d t + balance57 d t + balance58 d t + balance59 d t + balance60 d t + balance61 d t + balance62 d t + balance63 d t

theorem collapse (t : ℝ) (u : ℕ → ℝ) (d : Points)
    (hd : ∀ i < 14, d (50+i) = motion (phase t i) (u i)) :
    stress d (frame t) = -(load*totalRad u) := by
  have r (i : ℕ) (hi : i < 14) :
      work (d (50+i)) (frame t (50+i)) = -radial (u i) := by
    rw [hd i hi,anchor t i hi,anchorWork]
  rw [cancel]
  unfold totalRad
  linear_combination load * r 0 (by decide) + load * r 1 (by decide) + load * r 2 (by decide) + load * r 3 (by decide) + load * r 4 (by decide) + load * r 5 (by decide) + load * r 6 (by decide) + load * r 7 (by decide) + load * r 8 (by decide) + load * r 9 (by decide) + load * r 10 (by decide) + load * r 11 (by decide) + load * r 12 (by decide) + load * r 13 (by decide)

theorem impossible (t : ℝ) (u : ℕ → ℝ) (hw : Window t u) (h0 : u 0 = 0)
    (y : Points) (hy : Strict y)
    (hd : ∀ i < 14, delta y (frame t) (50+i) = motion (phase t i) (u i)) : False := by
  have sh := shorter y t hy
  rw [collapse t u _ hd] at sh
  have le := combined (delta y (frame t))
  have eq : cost (fun i => delta y (frame t) (50+i)) = cost (fun i => motion (phase t i) (u i)) := by
    unfold cost net0 net1 net2 net3 net4 net5 net6 net7 net8 net9 net10 net11 net12
    simp only [hd 0 (by decide),hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),hd 4 (by decide),hd 5 (by decide),hd 6 (by decide),hd 7 (by decide),hd 8 (by decide),hd 9 (by decide),hd 10 (by decide),hd 11 (by decide),hd 12 (by decide),hd 13 (by decide)]
  rw [eq] at le
  linarith only [sh,le,capEnergy t u hw h0]
end
end DiskCover.TwentyTwo.Stress
