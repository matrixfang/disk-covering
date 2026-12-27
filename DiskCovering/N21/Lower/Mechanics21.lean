import DiskCovering.N21.Lower.Weights21
import DiskCovering.N21.Lower.BlockBound
import DiskCovering.N21.Upper.Rods21

namespace Cover21
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
abbrev Frame := ℕ → P
def X : Frame
  | 0 => (solution 0,solution 1)
  | 1 => (solution 2,solution 3)
  | 2 => (solution 4,solution 5)
  | 3 => (solution 6,solution 7)
  | 4 => (solution 8,solution 9)
  | 5 => (solution 10,solution 11)
  | 6 => (solution 12,solution 13)
  | 7 => (solution 14,solution 15)
  | 8 => (solution 16,solution 17)
  | 9 => (solution 18,solution 19)
  | 10 => (solution 20,solution 21)
  | 11 => (solution 22,solution 23)
  | 12 => (solution 24,solution 25)
  | 13 => (solution 26,solution 27)
  | 14 => (solution 28,solution 29)
  | 15 => (solution 30,solution 31)
  | 16 => (solution 32,solution 33)
  | 17 => (solution 34,solution 35)
  | 18 => (solution 36,solution 37)
  | 19 => (solution 38,solution 39)
  | 20 => (solution 40,solution 41)
  | 21 => (solution 42,solution 43)
  | 22 => (solution 44,solution 45)
  | 23 => (solution 46,solution 47)
  | 24 => (solution 48,solution 49)
  | 25 => (solution 50,solution 51)
  | 26 => (solution 52,solution 53)
  | 27 => (solution 54,solution 55)
  | 28 => (solution 56,solution 57)
  | 29 => (solution 58,solution 59)
  | 30 => (solution 60,solution 61)
  | 31 => (solution 62,solution 63)
  | 32 => (solution 64,solution 65)
  | 33 => (solution 66,solution 67)
  | 34 => (solution 68,solution 69)
  | 35 => (solution 70,solution 71)
  | 36 => (solution 72,solution 73)
  | 37 => (solution 74,solution 75)
  | 38 => (solution 76,solution 77)
  | 39 => (solution 78,solution 79)
  | 40 => (solution 80,solution 81)
  | 41 => (solution 82,solution 83)
  | 42 => (solution 84,solution 85)
  | 43 => (solution 86,solution 87)
  | 44 => (solution 88,solution 89)
  | 45 => (solution 90,solution 91)
  | _ => (1,0)
def ends (i : Fin 68) := ([(20, 0), (20, 1), (46, 0), (46, 10), (21, 1), (21, 2), (22, 2), (22, 3), (23, 3), (23, 4), (24, 4), (24, 5), (25, 5), (25, 6), (26, 6), (26, 19), (27, 7), (27, 8), (28, 7), (28, 18), (29, 8), (29, 9), (30, 9), (30, 10), (31, 18), (31, 19), (32, 0), (32, 1), (32, 14), (33, 2), (33, 3), (33, 15), (34, 2), (34, 14), (34, 15), (35, 4), (35, 11), (35, 15), (36, 5), (36, 6), (36, 11), (37, 6), (37, 11), (37, 17), (38, 6), (38, 17), (38, 19), (39, 7), (39, 8), (39, 12), (40, 8), (40, 12), (40, 13), (41, 9), (41, 10), (41, 13), (42, 11), (42, 16), (42, 17), (43, 12), (43, 13), (43, 16), (44, 12), (44, 17), (44, 18), (45, 14), (45, 15), (45, 16)] : List (ℕ × ℕ))[i.val]?.getD (0,0)
def vec (Y : Frame) (i : Fin 68) := Y (ends i).1 - Y (ends i).2
def arc (Y : Frame) (i : Fin 12) := Y (20+i.val)
theorem activeR (i : Fin 68) : DiskCover.sq (vec X i) = solution 92 := by
  fin_cases i
  · exact rod0 root
  · exact rod1 root
  · exact rod2 root
  · exact rod3 root
  · exact rod4 root
  · exact rod5 root
  · exact rod6 root
  · exact rod7 root
  · exact rod8 root
  · exact rod9 root
  · exact rod10 root
  · exact rod11 root
  · exact rod12 root
  · exact rod13 root
  · exact rod14 root
  · exact rod15 root
  · exact rod16 root
  · exact rod17 root
  · exact rod18 root
  · exact rod19 root
  · exact rod20 root
  · exact rod21 root
  · exact rod22 root
  · exact rod23 root
  · exact rod24 root
  · exact rod25 root
  · exact rod26 root
  · exact rod27 root
  · exact rod28 root
  · exact rod29 root
  · exact rod30 root
  · exact rod31 root
  · exact rod32 root
  · exact rod33 root
  · exact rod34 root
  · exact rod35 root
  · exact rod36 root
  · exact rod37 root
  · exact rod38 root
  · exact rod39 root
  · exact rod40 root
  · exact rod41 root
  · exact rod42 root
  · exact rod43 root
  · exact rod44 root
  · exact rod45 root
  · exact rod46 root
  · exact rod47 root
  · exact rod48 root
  · exact rod49 root
  · exact rod50 root
  · exact rod51 root
  · exact rod52 root
  · exact rod53 root
  · exact rod54 root
  · exact rod55 root
  · exact rod56 root
  · exact rod57 root
  · exact rod58 root
  · exact rod59 root
  · exact rod60 root
  · exact rod61 root
  · exact rod62 root
  · exact rod63 root
  · exact rod64 root
  · exact rod65 root
  · exact rod66 root
  · exact rod67 root
theorem activeA (i : Fin 12) : DiskCover.sq (arc X i) = 1 := by
  fin_cases i
  · exact sphere1 root
  · exact sphere2 root
  · exact sphere3 root
  · exact sphere4 root
  · exact sphere5 root
  · exact sphere6 root
  · exact sphere7 root
  · exact sphere10 root
  · exact sphere9 root
  · exact sphere11 root
  · exact sphere12 root
  · exact sphere8 root
theorem narrow {i : Fin 173} {a : ℤ} (h : numerator i = a) :
    |solution i - (a:ℝ)/10^88| ≤ 1/10^65 := by
  have u := root.1 i
  rw [mid,h] at u
  exact u

private def S68 : ℤ := 100000000000000000000000000000000000000000000000000000000000000000000
private def S20 : ℤ := 100000000000000000000
private def S40 : ℤ := 10000000000000000000000000000000000000000
private def S60 : ℤ := 1000000000000000000000000000000000000000000000000000000000000

def approx20 (idx : ℕ) : ℤ := (numTree.getD 0 idx) / S68

private theorem approx20_close (i : Fin 173) :
    |solution i - (approx20 i.val : ℝ) / (S20 : ℝ)| ≤ 2 / (S20 : ℝ) := by
  have hi := abs_le.mp (root.1 i)
  unfold mid at hi
  have hnum : numTree.getD 0 i.val = numerator i := numTree_eq i
  have hpos : (0 : ℤ) < S68 := by decide
  have hdiv := Int.mul_ediv_add_emod (numerator i) S68
  have hr0 : (0 : ℝ) ≤ ((numerator i % S68 : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (numerator i) hpos.ne'
  have hr1 : ((numerator i % S68 : ℤ) : ℝ) ≤ (S68 : ℝ) := by
    exact_mod_cast (Int.emod_lt_of_pos (numerator i) hpos).le
  have hcast : (numerator i : ℝ) =
      (S68 : ℝ) * (approx20 i.val : ℝ) + ((numerator i % S68 : ℤ) : ℝ) := by
    unfold approx20
    rw [hnum]
    exact_mod_cast hdiv.symm
  have hgap : (numerator i : ℝ) / 10^88 - (approx20 i.val : ℝ) / (S20 : ℝ) =
      ((numerator i % S68 : ℤ) : ℝ) / 10^88 := by
    rw [hcast]
    norm_num [S68, S20]
    ring
  have hg0 : (0 : ℝ) ≤ ((numerator i % S68 : ℤ) : ℝ) / 10^88 := div_nonneg hr0 (by positivity)
  have hg1 : ((numerator i % S68 : ℤ) : ℝ) / 10^88 ≤ 1 / (S20 : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10^88)]
    refine hr1.trans ?_
    norm_num [S68, S20]
  have hstep : (1 : ℝ) / 10^65 + 1 / (S20 : ℝ) ≤ 2 / (S20 : ℝ) := by norm_num [S20]
  rw [abs_le]
  constructor <;> linarith

def frame20 (u : ℕ) : ℤ × ℤ :=
  if Nat.ble 46 u then (S20, 0)
  else (approx20 (2 * u), approx20 (2 * u + 1))

private theorem frame20_close (u : Fin 47) :
    |(X u.val).1 - ((frame20 u.val).1 : ℝ) / (S20 : ℝ)| ≤ 2 / (S20 : ℝ) ∧
    |(X u.val).2 - ((frame20 u.val).2 : ℝ) / (S20 : ℝ)| ≤ 2 / (S20 : ℝ) := by
  by_cases hlt : u.val < 46
  · have hx : X u.val = (solution ⟨2 * u.val, by omega⟩, solution ⟨2 * u.val + 1, by omega⟩) := by
      fin_cases u <;> first | rfl | (dsimp at hlt; omega)
    have hble : Nat.ble 46 u.val = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact Nat.not_le.mpr hlt (Nat.le_of_ble_eq_true h)
    simp only [frame20, hble, Bool.false_eq_true, ↓reduceIte, hx]
    exact ⟨approx20_close ⟨2 * u.val, by omega⟩, approx20_close ⟨2 * u.val + 1, by omega⟩⟩
  · have hu : u.val = 46 := by omega
    rw [hu]
    norm_num [X, frame20, S20]

def checkMinor20 (k100 m qx qy qt a b c : ℤ) : Bool :=
  Plantri.Grid.intLeBool (qx.natAbs : ℤ) (2 * S20) &&
  Plantri.Grid.intLeBool (qy.natAbs : ℤ) (2 * S20) &&
  Plantri.Grid.intLeBool (qt.natAbs : ℤ) (2 * S20) &&
  Plantri.Grid.intLeBool ((10000000000 * qt * m * qx * qy - b * S60).natAbs : ℤ) S60 &&
  Plantri.Grid.intLeBool ((a + 4) * 100 * S60)
    (10000000000 * qt * (k100 * S40 + 100 * m * (qx * qx))) &&
  Plantri.Grid.intLeBool ((c + 4) * 100 * S60)
    (10000000000 * qt * (k100 * S40 + 100 * m * (qy * qy)))

private theorem minor20_sound {v : P} {w : ℝ} {k100 m qx qy qt a b c : ℤ}
    (hvx : |v.1 - (qx : ℝ) / (S20 : ℝ)| ≤ 4 / (S20 : ℝ))
    (hvy : |v.2 - (qy : ℝ) / (S20 : ℝ)| ≤ 4 / (S20 : ℝ))
    (hw : |w - (qt : ℝ) / (S20 : ℝ)| ≤ 2 / (S20 : ℝ))
    (hk : |(k100 : ℝ) / 100| ≤ 2) (hm : |(m : ℝ)| ≤ 32)
    (ok : checkMinor20 k100 m qx qy qt a b c = true) :
    Minor ((k100 : ℝ) / 100) (m : ℝ) w v (a : ℝ) (b : ℝ) (c : ℝ) := by
  simp only [checkMinor20, Bool.and_eq_true, Plantri.Grid.intLeBool_iff,
    Int.natCast_natAbs] at ok
  rcases ok with ⟨⟨⟨⟨⟨hqx, hqy⟩, hqt⟩, h1⟩, h2⟩, h3⟩
  have hqx_r : |(qx : ℝ)| ≤ 2 * (S20 : ℝ) := by exact_mod_cast hqx
  have hqy_r : |(qy : ℝ)| ≤ 2 * (S20 : ℝ) := by exact_mod_cast hqy
  have hqt_r : |(qt : ℝ)| ≤ 2 * (S20 : ℝ) := by exact_mod_cast hqt
  have h1_r : |10000000000 * (qt : ℝ) * (m : ℝ) * (qx : ℝ) * (qy : ℝ) - (b : ℝ) * (S60 : ℝ)| ≤ (S60 : ℝ) := by
    exact_mod_cast h1
  have h2_r : ((a : ℝ) + 4) * 100 * (S60 : ℝ) ≤
      10000000000 * (qt : ℝ) * ((k100 : ℝ) * (S40 : ℝ) + 100 * (m : ℝ) * ((qx : ℝ) * (qx : ℝ))) := by
    exact_mod_cast h2
  have h3_r : ((c : ℝ) + 4) * 100 * (S60 : ℝ) ≤
      10000000000 * (qt : ℝ) * ((k100 : ℝ) * (S40 : ℝ) + 100 * (m : ℝ) * ((qy : ℝ) * (qy : ℝ))) := by
    exact_mod_cast h3
  have cx : Close v.1 ((qx : ℝ) / (S20 : ℝ)) := by
    refine ⟨hvx.trans (by norm_num [S20]), ?_⟩
    rw [abs_div, abs_of_pos (by norm_num [S20] : (0 : ℝ) < S20)]
    norm_num [S20] at hqx_r ⊢; linarith
  have cy : Close v.2 ((qy : ℝ) / (S20 : ℝ)) := by
    refine ⟨hvy.trans (by norm_num [S20]), ?_⟩
    rw [abs_div, abs_of_pos (by norm_num [S20] : (0 : ℝ) < S20)]
    norm_num [S20] at hqy_r ⊢; linarith
  have cw : Close w ((qt : ℝ) / (S20 : ℝ)) := by
    refine ⟨hw.trans (by norm_num [S20]), ?_⟩
    rw [abs_div, abs_of_pos (by norm_num [S20] : (0 : ℝ) < S20)]
    norm_num [S20] at hqt_r ⊢; linarith
  apply verifyMinor cx cy cw hk hm
  · rw [abs_le] at h1_r ⊢
    norm_num [S20, S60] at h1_r ⊢
    constructor <;> linarith
  · norm_num [S20, S40, S60] at h2_r ⊢
    linarith
  · norm_num [S20, S40, S60] at h3_r ⊢
    linarith

def checkRodMinor (idx : Fin 68) (a b c : ℤ) : Bool :=
  let e := ends idx
  let u := frame20 e.1
  let v := frame20 e.2
  checkMinor20 100 12 (u.1 - v.1) (u.2 - v.2) (approx20 (93 + idx.val)) a b c

private theorem ends_lt (idx : Fin 68) : (ends idx).1 < 47 ∧ (ends idx).2 < 47 := by
  revert idx; decide

theorem rodMinorExplicit (idx : Fin 68) (a b c : ℤ)
    (ok : checkRodMinor idx a b c = true) :
    Minor 1 12 (weight idx) (vec X idx) (a : ℝ) (b : ℝ) (c : ℝ) := by
  have he := ends_lt idx
  have hu := frame20_close ⟨(ends idx).1, he.1⟩
  have hv := frame20_close ⟨(ends idx).2, he.2⟩
  dsimp only at hu hv
  have hw := approx20_close (wi idx)
  have hvx : |(vec X idx).1 - (((frame20 (ends idx).1).1 - (frame20 (ends idx).2).1 : ℤ) : ℝ) / (S20 : ℝ)| ≤ 4 / (S20 : ℝ) := by
    have h24 : (2 : ℝ) / (S20 : ℝ) + 2 / (S20 : ℝ) = 4 / (S20 : ℝ) := by ring
    simp only [vec, Prod.fst_sub, Int.cast_sub, sub_div]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hu.1, abs_le.mp hv.1, h24]
  have hvy : |(vec X idx).2 - (((frame20 (ends idx).1).2 - (frame20 (ends idx).2).2 : ℤ) : ℝ) / (S20 : ℝ)| ≤ 4 / (S20 : ℝ) := by
    have h24 : (2 : ℝ) / (S20 : ℝ) + 2 / (S20 : ℝ) = 4 / (S20 : ℝ) := by ring
    simp only [vec, Prod.snd_sub, Int.cast_sub, sub_div]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hu.2, abs_le.mp hv.2, h24]
  have hm := minor20_sound hvx hvy hw (by norm_num : |((100 : ℤ) : ℝ) / 100| ≤ 2)
    (by norm_num : |((12 : ℤ) : ℝ)| ≤ 32) ok
  unfold weight
  simpa using hm

def checkArcMinor (idx : Fin 12) (a b c : ℤ) : Bool :=
  let u := frame20 (20 + idx.val)
  checkMinor20 (-111) 32 u.1 u.2 (approx20 (161 + idx.val)) a b c

theorem arcMinorExplicit (idx : Fin 12) (a b c : ℤ)
    (ok : checkArcMinor idx a b c = true) :
    Minor (-111/100) 32 (radial idx) (arc X idx) (a : ℝ) (b : ℝ) (c : ℝ) := by
  have hu := frame20_close ⟨20 + idx.val, by omega⟩
  have hw := approx20_close (li idx)
  have hpos : (0 : ℝ) < S20 := by norm_num [S20]
  have hvx : |(arc X idx).1 - ((frame20 (20 + idx.val)).1 : ℝ) / (S20 : ℝ)| ≤ 4 / (S20 : ℝ) :=
    hu.1.trans (by norm_num [S20])
  have hvy : |(arc X idx).2 - ((frame20 (20 + idx.val)).2 : ℝ) / (S20 : ℝ)| ≤ 4 / (S20 : ℝ) :=
    hu.2.trans (by norm_num [S20])
  have hm := minor20_sound hvx hvy hw (by norm_num : |((-111 : ℤ) : ℝ) / 100| ≤ 2)
    (by norm_num : |((32 : ℤ) : ℝ)| ≤ 32) ok
  unfold radial
  simpa [div_eq_mul_inv] using hm

end
end Cover21
