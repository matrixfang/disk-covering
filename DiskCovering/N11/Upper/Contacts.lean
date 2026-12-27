import DiskCovering.N11.Exact.Frame
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real Cover11 Finset

variable {z : Z}

private theorem unit_of_eq {x y : ℝ} (e : (-1) + (1) * x * x + (1) * y * y = 0) :
    sq ((x, y) : P) = 1 := by
  change x ^ 2 + y ^ 2 = 1; linarith

private theorem sq_of_eq {s x y cx cy : ℝ}
    (e : (-1) * s + (1) * x * x + (-2) * x * cx + (1) * cx * cx +
      (1) * y * y + (-2) * y * cy + (1) * cy * cy = 0) :
    sq (((x, y) : P) - (cx, cy)) = s := by
  change (x - cx) ^ 2 + (y - cy) ^ 2 = s; linarith

private theorem sq_of_pin1 {s cx cy : ℝ}
    (e : (-1) * s + (1) + (-2) * cx + (1) * cx * cx + (1) * cy * cy = 0) :
    sq (((1, 0) : P) - (cx, cy)) = s := by
  change (1 - cx) ^ 2 + (0 - cy) ^ 2 = s; linarith

theorem ge_q400_of_tight {x : ℝ} {n : ℕ} [n.AtLeastTwo]
    (h : |x - ((OfNat.ofNat n : ℝ) / 10^14)| ≤ 1 / 10^14)
    (hn : 250000000001 ≤ OfNat.ofNat n) : 1 / 400 ≤ x := by
  have hn' : (250000000001 : ℝ) ≤ (OfNat.ofNat n : ℝ) := by
    rw [← Nat.cast_ofNat (n := 250000000001), ← Nat.cast_ofNat (n := n)]
    exact_mod_cast hn
  linarith [abs_le.mp h]

theorem pos_of_tight {x : ℝ} {n : ℕ} [n.AtLeastTwo]
    (h : |x - ((OfNat.ofNat n : ℝ) / 10^14)| ≤ 1 / 10^14)
    (hn : 2 ≤ OfNat.ofNat n) : 0 < x := by
  have hn' : (2 : ℝ) ≤ (OfNat.ofNat n : ℝ) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_ofNat (n := n)]
    exact_mod_cast hn
  linarith [abs_le.mp h]

private theorem nonneg_of_tight {x : ℝ} {n : ℕ} [n.AtLeastTwo]
    (h : |x - ((OfNat.ofNat n : ℝ) / 10^14)| ≤ 1 / 10^14)
    (hn : 2 ≤ OfNat.ofNat n) : 0 ≤ x :=
  (pos_of_tight h hn).le

theorem pinned_unit (h : Root z) : UnitRim (candidate z) := by
  intro i; fin_cases i
  · exact unit_of_eq (congrFun h.2 45)
  · exact unit_of_eq (congrFun h.2 46)
  · exact unit_of_eq (congrFun h.2 47)
  · exact unit_of_eq (congrFun h.2 48)
  · exact unit_of_eq (congrFun h.2 49)
  · exact unit_of_eq (congrFun h.2 50)
  · change (1:ℝ)^2+0^2=1; norm_num
  · exact unit_of_eq (congrFun h.2 51)
  · exact unit_of_eq (congrFun h.2 52)

theorem contacts (h : Root z) (i : Fin 51) (pos : 0 < wt z i) : sq ((candidate z).vec i) = z 56 := by
  fin_cases i
  · exact sq_of_eq (congrFun h.2 0)
  · exact sq_of_eq (congrFun h.2 1)
  · exact sq_of_eq (congrFun h.2 2)
  · exact sq_of_eq (congrFun h.2 3)
  · exact sq_of_eq (congrFun h.2 4)
  · exact sq_of_eq (congrFun h.2 5)
  · exact sq_of_eq (congrFun h.2 6)
  · exact sq_of_eq (congrFun h.2 7)
  · exact sq_of_eq (congrFun h.2 8)
  · exact sq_of_eq (congrFun h.2 9)
  · exact sq_of_eq (congrFun h.2 10)
  · exact sq_of_eq (congrFun h.2 11)
  · exact sq_of_pin1 (congrFun h.2 12)
  · exact sq_of_pin1 (congrFun h.2 13)
  · exact sq_of_eq (congrFun h.2 14)
  · exact sq_of_eq (congrFun h.2 15)
  · exact sq_of_eq (congrFun h.2 16)
  · exact sq_of_eq (congrFun h.2 17)
  · exact sq_of_eq (congrFun h.2 18)
  · exact sq_of_eq (congrFun h.2 19)
  · exact sq_of_eq (congrFun h.2 20)
  · exact sq_of_eq (congrFun h.2 21)
  · exact sq_of_eq (congrFun h.2 22)
  · exact sq_of_eq (congrFun h.2 23)
  · exact sq_of_eq (congrFun h.2 24)
  · exact sq_of_eq (congrFun h.2 25)
  · exact sq_of_eq (congrFun h.2 26)
  · exact sq_of_eq (congrFun h.2 27)
  · exact sq_of_eq (congrFun h.2 28)
  · exact sq_of_eq (congrFun h.2 29)
  · exact sq_of_eq (congrFun h.2 30)
  · exact sq_of_eq (congrFun h.2 31)
  · exact sq_of_eq (congrFun h.2 32)
  · exact sq_of_eq (congrFun h.2 33)
  · exact sq_of_eq (congrFun h.2 34)
  · exact sq_of_eq (congrFun h.2 35)
  · exact sq_of_eq (congrFun h.2 36)
  · exact sq_of_eq (congrFun h.2 37)
  · exact sq_of_eq (congrFun h.2 38)
  · exact sq_of_eq (congrFun h.2 39)
  · exact sq_of_eq (congrFun h.2 40)
  · exact sq_of_eq (congrFun h.2 41)
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact (lt_irrefl (0:ℝ) pos).elim
  · exact sq_of_eq (congrFun h.2 42)
  · exact sq_of_eq (congrFun h.2 43)
  · exact sq_of_eq (congrFun h.2 44)

theorem positive_weights (hz : z ∈ box) (i : Fin 51) : wt z i = 0 ∨ 1/400 ≤ wt z i := by
  fin_cases i
  · exact Or.inr (ge_q400_of_tight (tight57 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight58 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight59 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight60 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight61 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight62 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight63 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight64 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight65 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight66 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight67 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight68 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight69 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight70 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight71 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight72 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight73 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight74 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight75 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight76 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight77 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight78 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight79 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight80 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight81 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight82 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight83 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight84 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight85 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight86 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight87 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight88 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight89 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight90 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight91 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight92 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight93 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight94 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight95 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight96 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight97 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight98 hz) (by decide))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (ge_q400_of_tight (tight99 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight100 hz) (by decide))
  · exact Or.inr (ge_q400_of_tight (tight101 hz) (by decide))

theorem lambda_pos (hz : z ∈ box) (i : Fin 9) : 0 ≤ lam z i := by
  fin_cases i
  · exact nonneg_of_tight (tight102 hz) (by decide)
  · exact nonneg_of_tight (tight103 hz) (by decide)
  · exact nonneg_of_tight (tight104 hz) (by decide)
  · exact nonneg_of_tight (tight105 hz) (by decide)
  · exact nonneg_of_tight (tight106 hz) (by decide)
  · exact nonneg_of_tight (tight107 hz) (by decide)
  · exact le_rfl
  · exact nonneg_of_tight (tight108 hz) (by decide)
  · exact nonneg_of_tight (tight109 hz) (by decide)

theorem lambda_sum (hz : z ∈ box) : ∑ i, lam z i ≤ 3/20 := by
  rw [unfold9]
  change z 102+z 103+z 104+z 105+z 106+z 107+0+z 108+z 109 ≤ 3/20
  linarith only [abs_le.mp (tight102 hz),abs_le.mp (tight103 hz),abs_le.mp (tight104 hz),abs_le.mp (tight105 hz),abs_le.mp (tight106 hz),abs_le.mp (tight107 hz),abs_le.mp (tight108 hz),abs_le.mp (tight109 hz)]

end DiskCover.Plantri.Grid
