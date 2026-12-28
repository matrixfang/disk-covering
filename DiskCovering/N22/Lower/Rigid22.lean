import DiskCovering.N22.Lower.Margin22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

private theorem branch {a b : ℝ} {P Q : Prop}
    (h : 0 ≤ a ∧ (a ≤ 0 → P)) (k : 0 ≤ b ∧ (b ≤ 0 → Q)) :
    0 ≤ a+b ∧ (a+b ≤ 0 → P ∧ Q) :=
  ⟨add_nonneg h.1 k.1, fun e => ⟨h.2 (by linarith only [k.1,e]), k.2 (by linarith only [h.1,e])⟩⟩

private theorem leaf (w : ℝ) (hw : 0 < w) (x y : Vec) :
    0 ≤ w * dist2 x y ∧ (w * dist2 x y ≤ 0 → x = y) := by
  unfold dist2
  refine ⟨by positivity, fun h => ?_⟩
  have e := nonpos_of_mul_nonpos_right h hw
  apply Prod.ext
  · nlinarith only [e, sq_nonneg (x.2-y.2)]
  · nlinarith only [e, sq_nonneg (x.1-y.1)]

theorem connectedRods (v : Points) (hv : rods v ≤ 0) (fix : v 50 = (0,0)) :
    ∀ i < 64, v i = (0,0) := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0_28, h0_29⟩, h0_42⟩, h1_29⟩, h1_30⟩, h1_42⟩, h2_30⟩, h2_31⟩, h2_43⟩, h3_31⟩, h3_32⟩, h3_43⟩, h4_32⟩, h4_33⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h4_44, h5_33⟩, h5_34⟩, h5_44⟩, h6_34⟩, h6_35⟩, h6_45⟩, h7_35⟩, h7_36⟩, h7_45⟩, h8_36⟩, h8_37⟩, h8_46⟩, h9_37⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h9_38, h9_46⟩, h10_38⟩, h10_39⟩, h10_47⟩, h11_39⟩, h11_40⟩, h11_47⟩, h12_40⟩, h12_41⟩, h12_48⟩, h13_28⟩, h13_41⟩, h13_48⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h14_28, h14_42⟩, h14_48⟩, h15_40⟩, h15_47⟩, h15_48⟩, h16_38⟩, h16_46⟩, h16_47⟩, h17_36⟩, h17_45⟩, h17_46⟩, h18_34⟩, h18_44⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h18_45, h19_32⟩, h19_43⟩, h19_44⟩, h20_30⟩, h20_42⟩, h20_43⟩, h21_42⟩, h21_43⟩, h21_49⟩, h22_43⟩, h22_44⟩, h22_49⟩, h23_44⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h23_45, h23_49⟩, h24_45⟩, h24_46⟩, h24_49⟩, h25_42⟩, h25_48⟩, h25_49⟩, h26_47⟩, h26_48⟩, h26_49⟩, h27_46⟩, h27_47⟩, h27_49⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h28_50, h28_51⟩, h29_51⟩, h29_52⟩, h30_52⟩, h30_53⟩, h31_53⟩, h31_54⟩, h32_54⟩, h32_55⟩, h33_55⟩, h33_56⟩, h34_56⟩, h34_57⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h35_57, h35_58⟩, h36_58⟩, h36_59⟩, h37_59⟩, h37_60⟩, h38_60⟩, h38_61⟩, h39_61⟩, h39_62⟩, h40_62⟩, h40_63⟩, h41_50⟩, h41_63⟩⟩ := (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 2469796037 (by norm_num) (v 0) (v 28)) (leaf 2469796037 (by norm_num) (v 0) (v 29))) (leaf 3079785283 (by norm_num) (v 0) (v 42))) (leaf 2469796037 (by norm_num) (v 1) (v 29))) (leaf 2469796037 (by norm_num) (v 1) (v 30))) (leaf 3079785283 (by norm_num) (v 1) (v 42))) (leaf 2469796037 (by norm_num) (v 2) (v 30))) (leaf 2469796037 (by norm_num) (v 2) (v 31))) (leaf 3079785283 (by norm_num) (v 2) (v 43))) (leaf 2469796037 (by norm_num) (v 3) (v 31))) (leaf 2469796037 (by norm_num) (v 3) (v 32))) (leaf 3079785283 (by norm_num) (v 3) (v 43))) (leaf 2469796037 (by norm_num) (v 4) (v 32))) (leaf 2469796037 (by norm_num) (v 4) (v 33))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 3079785283 (by norm_num) (v 4) (v 44)) (leaf 2469796037 (by norm_num) (v 5) (v 33))) (leaf 2469796037 (by norm_num) (v 5) (v 34))) (leaf 3079785283 (by norm_num) (v 5) (v 44))) (leaf 2469796037 (by norm_num) (v 6) (v 34))) (leaf 2469796037 (by norm_num) (v 6) (v 35))) (leaf 3079785283 (by norm_num) (v 6) (v 45))) (leaf 2469796037 (by norm_num) (v 7) (v 35))) (leaf 2469796037 (by norm_num) (v 7) (v 36))) (leaf 3079785283 (by norm_num) (v 7) (v 45))) (leaf 2469796037 (by norm_num) (v 8) (v 36))) (leaf 2469796037 (by norm_num) (v 8) (v 37))) (leaf 3079785283 (by norm_num) (v 8) (v 46))) (leaf 2469796037 (by norm_num) (v 9) (v 37)))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 2469796037 (by norm_num) (v 9) (v 38)) (leaf 3079785283 (by norm_num) (v 9) (v 46))) (leaf 2469796037 (by norm_num) (v 10) (v 38))) (leaf 2469796037 (by norm_num) (v 10) (v 39))) (leaf 3079785283 (by norm_num) (v 10) (v 47))) (leaf 2469796037 (by norm_num) (v 11) (v 39))) (leaf 2469796037 (by norm_num) (v 11) (v 40))) (leaf 3079785283 (by norm_num) (v 11) (v 47))) (leaf 2469796037 (by norm_num) (v 12) (v 40))) (leaf 2469796037 (by norm_num) (v 12) (v 41))) (leaf 3079785283 (by norm_num) (v 12) (v 48))) (leaf 2469796037 (by norm_num) (v 13) (v 28))) (leaf 2469796037 (by norm_num) (v 13) (v 41))) (leaf 3079785283 (by norm_num) (v 13) (v 48)))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 14178947925 (by norm_num) (v 14) (v 28)) (leaf 11370633395 (by norm_num) (v 14) (v 42))) (leaf 11370633395 (by norm_num) (v 14) (v 48))) (leaf 14178947925 (by norm_num) (v 15) (v 40))) (leaf 11370633395 (by norm_num) (v 15) (v 47))) (leaf 11370633395 (by norm_num) (v 15) (v 48))) (leaf 14178947925 (by norm_num) (v 16) (v 38))) (leaf 11370633395 (by norm_num) (v 16) (v 46))) (leaf 11370633395 (by norm_num) (v 16) (v 47))) (leaf 14178947925 (by norm_num) (v 17) (v 36))) (leaf 11370633395 (by norm_num) (v 17) (v 45))) (leaf 11370633395 (by norm_num) (v 17) (v 46))) (leaf 14178947925 (by norm_num) (v 18) (v 34))) (leaf 11370633395 (by norm_num) (v 18) (v 44)))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 11370633395 (by norm_num) (v 18) (v 45)) (leaf 14178947925 (by norm_num) (v 19) (v 32))) (leaf 11370633395 (by norm_num) (v 19) (v 43))) (leaf 11370633395 (by norm_num) (v 19) (v 44))) (leaf 14178947925 (by norm_num) (v 20) (v 30))) (leaf 11370633395 (by norm_num) (v 20) (v 42))) (leaf 11370633395 (by norm_num) (v 20) (v 43))) (leaf 5888099813 (by norm_num) (v 21) (v 42))) (leaf 5888099813 (by norm_num) (v 21) (v 43))) (leaf 7342340372 (by norm_num) (v 21) (v 49))) (leaf 5888099813 (by norm_num) (v 22) (v 43))) (leaf 5888099813 (by norm_num) (v 22) (v 44))) (leaf 7342340372 (by norm_num) (v 22) (v 49))) (leaf 5888099813 (by norm_num) (v 23) (v 44)))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 5888099813 (by norm_num) (v 23) (v 45)) (leaf 7342340372 (by norm_num) (v 23) (v 49))) (leaf 5888099813 (by norm_num) (v 24) (v 45))) (leaf 5888099813 (by norm_num) (v 24) (v 46))) (leaf 7342340372 (by norm_num) (v 24) (v 49))) (leaf 5888099813 (by norm_num) (v 25) (v 42))) (leaf 5888099813 (by norm_num) (v 25) (v 48))) (leaf 7342340372 (by norm_num) (v 25) (v 49))) (leaf 5888099813 (by norm_num) (v 26) (v 47))) (leaf 5888099813 (by norm_num) (v 26) (v 48))) (leaf 7342340372 (by norm_num) (v 26) (v 49))) (leaf 5888099813 (by norm_num) (v 27) (v 46))) (leaf 5888099813 (by norm_num) (v 27) (v 47))) (leaf 7342340372 (by norm_num) (v 27) (v 49)))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 13840429432 (by norm_num) (v 28) (v 50)) (leaf 13840429432 (by norm_num) (v 28) (v 51))) (leaf 10000000000 (by norm_num) (v 29) (v 51))) (leaf 10000000000 (by norm_num) (v 29) (v 52))) (leaf 13840429432 (by norm_num) (v 30) (v 52))) (leaf 13840429432 (by norm_num) (v 30) (v 53))) (leaf 10000000000 (by norm_num) (v 31) (v 53))) (leaf 10000000000 (by norm_num) (v 31) (v 54))) (leaf 13840429432 (by norm_num) (v 32) (v 54))) (leaf 13840429432 (by norm_num) (v 32) (v 55))) (leaf 10000000000 (by norm_num) (v 33) (v 55))) (leaf 10000000000 (by norm_num) (v 33) (v 56))) (leaf 13840429432 (by norm_num) (v 34) (v 56))) (leaf 13840429432 (by norm_num) (v 34) (v 57)))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 10000000000 (by norm_num) (v 35) (v 57)) (leaf 10000000000 (by norm_num) (v 35) (v 58))) (leaf 13840429432 (by norm_num) (v 36) (v 58))) (leaf 13840429432 (by norm_num) (v 36) (v 59))) (leaf 10000000000 (by norm_num) (v 37) (v 59))) (leaf 10000000000 (by norm_num) (v 37) (v 60))) (leaf 13840429432 (by norm_num) (v 38) (v 60))) (leaf 13840429432 (by norm_num) (v 38) (v 61))) (leaf 10000000000 (by norm_num) (v 39) (v 61))) (leaf 10000000000 (by norm_num) (v 39) (v 62))) (leaf 13840429432 (by norm_num) (v 40) (v 62))) (leaf 13840429432 (by norm_num) (v 40) (v 63))) (leaf 10000000000 (by norm_num) (v 41) (v 50))) (leaf 10000000000 (by norm_num) (v 41) (v 63)))).2 hv
  have v50 := fix
  have v28 : v 28 = (0,0) := h28_50.trans v50
  have v51 : v 51 = (0,0) := h28_51.symm.trans v28
  have v29 : v 29 = (0,0) := h29_51.trans v51
  have v52 : v 52 = (0,0) := h29_52.symm.trans v29
  have v30 : v 30 = (0,0) := h30_52.trans v52
  have v53 : v 53 = (0,0) := h30_53.symm.trans v30
  have v31 : v 31 = (0,0) := h31_53.trans v53
  have v54 : v 54 = (0,0) := h31_54.symm.trans v31
  have v32 : v 32 = (0,0) := h32_54.trans v54
  have v55 : v 55 = (0,0) := h32_55.symm.trans v32
  have v33 : v 33 = (0,0) := h33_55.trans v55
  have v56 : v 56 = (0,0) := h33_56.symm.trans v33
  have v34 : v 34 = (0,0) := h34_56.trans v56
  have v57 : v 57 = (0,0) := h34_57.symm.trans v34
  have v35 : v 35 = (0,0) := h35_57.trans v57
  have v58 : v 58 = (0,0) := h35_58.symm.trans v35
  have v36 : v 36 = (0,0) := h36_58.trans v58
  have v59 : v 59 = (0,0) := h36_59.symm.trans v36
  have v37 : v 37 = (0,0) := h37_59.trans v59
  have v60 : v 60 = (0,0) := h37_60.symm.trans v37
  have v38 : v 38 = (0,0) := h38_60.trans v60
  have v61 : v 61 = (0,0) := h38_61.symm.trans v38
  have v39 : v 39 = (0,0) := h39_61.trans v61
  have v62 : v 62 = (0,0) := h39_62.symm.trans v39
  have v40 : v 40 = (0,0) := h40_62.trans v62
  have v63 : v 63 = (0,0) := h40_63.symm.trans v40
  have v41 : v 41 = (0,0) := h41_50.trans v50
  have v0 : v 0 = (0,0) := h0_28.trans v28
  have v42 : v 42 = (0,0) := h0_42.symm.trans v0
  have v1 : v 1 = (0,0) := h1_29.trans v29
  have v2 : v 2 = (0,0) := h2_30.trans v30
  have v43 : v 43 = (0,0) := h2_43.symm.trans v2
  have v3 : v 3 = (0,0) := h3_31.trans v31
  have v4 : v 4 = (0,0) := h4_32.trans v32
  have v44 : v 44 = (0,0) := h4_44.symm.trans v4
  have v5 : v 5 = (0,0) := h5_33.trans v33
  have v6 : v 6 = (0,0) := h6_34.trans v34
  have v45 : v 45 = (0,0) := h6_45.symm.trans v6
  have v7 : v 7 = (0,0) := h7_35.trans v35
  have v8 : v 8 = (0,0) := h8_36.trans v36
  have v46 : v 46 = (0,0) := h8_46.symm.trans v8
  have v9 : v 9 = (0,0) := h9_37.trans v37
  have v10 : v 10 = (0,0) := h10_38.trans v38
  have v47 : v 47 = (0,0) := h10_47.symm.trans v10
  have v11 : v 11 = (0,0) := h11_39.trans v39
  have v12 : v 12 = (0,0) := h12_40.trans v40
  have v48 : v 48 = (0,0) := h12_48.symm.trans v12
  have v13 : v 13 = (0,0) := h13_28.trans v28
  have v14 : v 14 = (0,0) := h14_28.trans v28
  have v15 : v 15 = (0,0) := h15_40.trans v40
  have v16 : v 16 = (0,0) := h16_38.trans v38
  have v17 : v 17 = (0,0) := h17_36.trans v36
  have v18 : v 18 = (0,0) := h18_34.trans v34
  have v19 : v 19 = (0,0) := h19_32.trans v32
  have v20 : v 20 = (0,0) := h20_30.trans v30
  have v21 : v 21 = (0,0) := h21_42.trans v42
  have v49 : v 49 = (0,0) := h21_49.symm.trans v21
  have v22 : v 22 = (0,0) := h22_43.trans v43
  have v23 : v 23 = (0,0) := h23_44.trans v44
  have v24 : v 24 = (0,0) := h24_45.trans v45
  have v25 : v 25 = (0,0) := h25_42.trans v42
  have v26 : v 26 = (0,0) := h26_47.trans v47
  have v27 : v 27 = (0,0) := h27_46.trans v46
  intro i hi
  interval_cases i
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7
  · exact v8
  · exact v9
  · exact v10
  · exact v11
  · exact v12
  · exact v13
  · exact v14
  · exact v15
  · exact v16
  · exact v17
  · exact v18
  · exact v19
  · exact v20
  · exact v21
  · exact v22
  · exact v23
  · exact v24
  · exact v25
  · exact v26
  · exact v27
  · exact v28
  · exact v29
  · exact v30
  · exact v31
  · exact v32
  · exact v33
  · exact v34
  · exact v35
  · exact v36
  · exact v37
  · exact v38
  · exact v39
  · exact v40
  · exact v41
  · exact v42
  · exact v43
  · exact v44
  · exact v45
  · exact v46
  · exact v47
  · exact v48
  · exact v49
  · exact v50
  · exact v51
  · exact v52
  · exact v53
  · exact v54
  · exact v55
  · exact v56
  · exact v57
  · exact v58
  · exact v59
  · exact v60
  · exact v61
  · exact v62
  · exact v63

theorem noMotion (u : ℕ → ℝ) (h : shiftSq u ≤ 0) : ∀ i < 14, u i = 0 := by
  unfold shiftSq at h
  have pos := (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (sq_nonneg (u 0)) (sq_nonneg (u 1))) (sq_nonneg (u 2))) (sq_nonneg (u 3))) (sq_nonneg (u 4))) (sq_nonneg (u 5))) (sq_nonneg (u 6))) (sq_nonneg (u 7))) (sq_nonneg (u 8))) (sq_nonneg (u 9))) (sq_nonneg (u 10))) (sq_nonneg (u 11))) (sq_nonneg (u 12))) (sq_nonneg (u 13)))
  intro i hi
  interval_cases i <;> apply sq_eq_zero_iff.mp <;> linarith only [pos,h]

theorem rigid (t : ℝ) (u : ℕ → ℝ) (hw : Window t u) (h0 : u 0 = 0)
    (y : Points) (hy : Short y)
    (hd : ∀ i < 14, delta y (frame t) (50+i) = motion (phase t i) (u i)) :
    ∀ i < 64, y i = frame t i := by
  have sh := nonexpanding y t hy
  rw [collapse t u _ hd] at sh
  have le := combined (delta y (frame t))
  have eq : cost (fun i => delta y (frame t) (50+i)) = cost (fun i => motion (phase t i) (u i)) := by
    unfold cost net0 net1 net2 net3 net4 net5 net6 net7 net8 net9 net10 net11 net12
    simp only [hd 0 (by decide),hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),hd 4 (by decide),hd 5 (by decide),hd 6 (by decide),hd 7 (by decide),hd 8 (by decide),hd 9 (by decide),hd 10 (by decide),hd 11 (by decide),hd 12 (by decide),hd 13 (by decide)]
  rw [eq] at le
  have zero := noMotion u (by linarith only [sh,le,margin t u hw h0])
  have rad : totalRad u = 0 := by
    unfold totalRad
    simp only [zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide),zero 4 (by decide),zero 5 (by decide),zero 6 (by decide),zero 7 (by decide),zero 8 (by decide),zero 9 (by decide),zero 10 (by decide),zero 11 (by decide),zero 12 (by decide),zero 13 (by decide)]
    simp [radial]
  rw [rad,mul_zero,neg_zero,mul_zero,add_zero] at sh
  have fix : delta y (frame t) 50 = (0,0) := by
    have h := hd 0 (by decide)
    simpa [motion,h0] using h
  intro i hi
  have e := connectedRods _ sh fix i hi
  simpa [delta, Prod.ext_iff, sub_eq_zero] using e

end
end DiskCover.TwentyTwo.Stress
