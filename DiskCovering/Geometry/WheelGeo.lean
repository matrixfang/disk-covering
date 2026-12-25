import DiskCovering.Geometry.Extrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Real Set DiskCover
noncomputable section
namespace Disk8.Wheel
abbrev I := Fin 8
abbrev J := Fin 7
def ray (t r : ℝ) : P := (r*cos t,r*sin t)
def rim (t : ℝ) := ray (t*π/700) 1
def trial (i : I) : P := if i = 7 then (0,0) else ray (i.val*(2*π)/7) (4/5)
def Optimal (c : Layout 8) (s : ℝ) := Covers c s ∧ ∀ a t, Covers (n:=8) a t → s ≤ t
theorem energy (t r : ℝ) : DiskCover.sq (ray t r) = r^2 := by
  simp only [ray,DiskCover.sq,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
theorem unit (t : ℝ) : DiskCover.sq (rim t) = 1 := by simp [rim,energy]
theorem cosine (t r u v : ℝ) :
    d (ray t r) (ray u v) = r^2 + v^2 - 2*r*v*cos (t-u) := by
  rw [cos_sub]
  unfold d ray
  dsimp
  linear_combination r^2 * cos_sq_add_sin_sq t + v^2 * cos_sq_add_sin_sq u

theorem sector (t : ℝ) : ∃ i : I, i ≠ 7 ∧ cos (π/7) ≤ cos (t-i.val*(2*π)/7) := by
  let x := t*7/(2*π) + 1/2
  let k := ⌊x⌋
  have h : (k:ℝ) ≤ x := Int.floor_le _
  have j : x < (k:ℝ) + 1 := Int.lt_floor_add_one _
  let i : I := ⟨(k%7).toNat,by omega⟩
  have iv : i.val = (k%7).toNat := rfl
  have eq : (k:ℝ) = i.val + (↑(k/7):ℝ)*7 := by
    exact_mod_cast (show k = (i.val:ℤ) + k/7*7 by omega)
  refine ⟨i,fun e => by rw [e] at iv; norm_num at iv; omega,?_⟩
  rw [show t-i.val*(2*π)/7 = (t-k*(2*π)/7) + (↑(k/7):ℝ)*(2*π) by rw [eq];ring,
      cos_add_int_mul_two_pi]
  have pos := pi_pos
  unfold x at h j
  field_simp at h j
  rw [← cos_abs (t-↑k*(2*π)/7)]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
  rw [abs_le]; constructor <;> linarith

theorem near_angle (t : ℝ) : ∃ i : I, i ≠ 7 ∧ 899/1000 ≤ cos (t-i.val*(2*π)/7) := by
  obtain ⟨i,hi,e⟩ := sector t
  refine ⟨i,hi,le_trans ?_ e⟩
  have b : π/7 ≤ 449/1000 := by linarith [pi_lt_d4]
  nlinarith [one_sub_sq_div_two_le_cos (x:=π/7),pi_pos]

theorem trial_covers : Covers trial (201601/1000000) := by
  rintro ⟨x,y⟩ h
  let z : ℂ := ⟨x,y⟩
  have e : (x,y) = ray z.arg ‖z‖ := by
    rw [ray,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  change DiskCover.sq (x,y) ≤ 1 at h
  rw [e,energy] at h
  rw [e]
  by_cases small : ‖z‖ ≤ 449/1000
  · refine ⟨7,?_⟩
    have t := energy z.arg ‖z‖
    simp only [trial,ite_true,d,sub_zero]
    change DiskCover.sq _ ≤ _
    rw [t]
    nlinarith [norm_nonneg z]
  obtain ⟨i,hi,k⟩ := near_angle z.arg
  refine ⟨i,?_⟩
  rw [trial,ite_eq_right hi,cosine]
  have u : ‖z‖ ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left k (norm_nonneg z),mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ‖z‖-449/1000 by linarith) (show ‖z‖-1 ≤ 0 by linarith)]

theorem period (t : ℝ) : rim (t+1400) = rim t := by
  simp only [rim,ray,show (t+1400)*π/700=t*π/700+2*π by ring,cos_add_two_pi,sin_add_two_pi]

theorem chord {x y k w : ℝ} (hk : 0 < k) (hs : w < k-k^3/6) (hw : 0 < w)
    (lo : k ≤ (y-x)*π/1400) (hi : k ≤ (1400-(y-x))*π/1400) :
    4*w^2 < d (rim x) (rim y) := by
  let t := (y-x)*π/1400
  have s : k ≤ t := lo
  have u : t ≤ π-k := by unfold t; linarith
  have r : w < sin t := by
    have b := hs.trans (sin_gt_sub_cube hk)
    by_cases h : t ≤ π/2
    · exact b.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h s)
    · rw [← sin_pi_sub]
      exact b.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (by linarith) (by linarith))
  rw [rim,rim,cosine,show x*π/700-y*π/700= -(2*t) by unfold t; ring,cos_neg,cos_two_mul']
  nlinarith [cos_sq_add_sin_sq t]

theorem short {x y : ℝ} (lo : 209 ≤ y-x) (hi : y-x ≤ 1191) :
    4*(201601/1000000) < d (rim x) (rim y) := by
  convert chord (x:=x) (y:=y) (k:=468/1000) (w:=449/1000) (by norm_num) (by norm_num)
    (by norm_num) (by nlinarith [pi_gt_d2]) (by nlinarith [pi_gt_d2]) using 1
  norm_num

theorem long {x y : ℝ} (lo : 500 ≤ y-x) (hi : y-x ≤ 900) :
    16*(201601/1000000) < d (rim x) (rim y) := by
  let t := (y-x)*π/1400
  have a : |π/2 - t| ≤ 449/1000 := by
    rw [abs_le]; unfold t; constructor <;> nlinarith [pi_pos,pi_lt_d4]
  have h := sq_le_sq.mpr (a.trans (le_abs_self _))
  have r : 898/1000 < sin t := by
    have p := one_sub_sq_div_two_le_cos (x:=π/2-t)
    rw [cos_pi_div_two_sub] at p
    linarith
  rw [rim,rim,cosine,show x*π/700-y*π/700= -(2*t) by unfold t; ring,cos_neg,cos_two_mul']
  nlinarith [cos_sq_add_sin_sq t]

abbrev B : ℝ := 201601/1000000
theorem two (x y z : P) : d x y ≤ 2*(d x z+d y z) := by
  unfold d; nlinarith [sq_nonneg (x.1+y.1-2*z.1),sq_nonneg (x.2+y.2-2*z.2)]
theorem rev (x y : P) : d x y = d y x := by unfold d; ring
theorem four {x y u v t : P} (a : d x u ≤ B) (b : d y v ≤ B)
    (c : d t u ≤ B) (e : d t v ≤ B) : d x y ≤ 16*B := by
  linarith only [two x y t,two x t u,two y t v,a,b,c,e]

variable {c : Layout 8} {s : ℝ}
def hit (c : Layout 8) (s : ℝ) (i : I) (x : ℝ) := d (rim x) (c i) ≤ s

theorem notBoth (hs : s ≤ B) {i : I} {x y : ℝ}
    (u : hit c s i x) (v : hit c s i y) (l : 209 ≤ y-x) (h : y-x ≤ 1191) : False := by
  unfold hit at *
  unfold B at hs
  linarith only [short l h,two (rim x) (rim y) (c i),u,v,hs]

theorem noOrigin (hs : s ≤ B) {o : I} (ho : d (0,0) (c o) ≤ s)
    (x : ℝ) : ¬hit c s o x := by
  intro h
  have e : d (rim x) (0,0) = 1 := by simpa [d,DiskCover.sq] using unit x
  unfold hit at h
  unfold B at hs
  linarith only [e,ho,h,hs,two (rim x) (0,0) (c o)]

theorem endpoint (cov : Covers c s) (hs : s ≤ B) :
    ∃ e o t, d (0,0) (c o) ≤ s ∧ hit c s e (t+1400) ∧
      ∀ u, 0 < u → u ≤ 1191 → ¬hit c s e (t+u) := by
  obtain ⟨o,ho⟩ := cov (0,0) (by simp [D,DiskCover.sq])
  obtain ⟨e,he⟩ := cov (rim 0) (by simp [D,unit])
  have cl : IsClosed {x | hit c s e x} :=
    isClosed_le (by unfold rim ray d; dsimp; fun_prop) continuous_const
  obtain ⟨t,⟨⟨lo,hi⟩,ht⟩,mx⟩ :=
    (isCompact_Icc (a:=(0:ℝ)) (b:=209) |>.inter_right cl).exists_isMaxOn
      ⟨0,⟨le_rfl,by norm_num⟩,he⟩ continuousOn_id
  change hit c s e t at ht
  refine ⟨e,o,t,ho,by unfold hit; rw [period]; exact ht,?_⟩
  intro u hu ub h
  by_cases w : t+u ≤ 209
  · have k : t+u ≤ t := mx (a:=t+u) ⟨⟨by linarith,w⟩,h⟩
    linarith
  by_cases j : 209 ≤ u
  · exact notBoth hs ht h (by linarith) (by linarith)
  exact notBoth hs (show hit c s e 0 from he) h (by linarith) (by linarith)
end Disk8.Wheel
