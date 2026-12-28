import DiskCovering.N22.Classification.Span22
import Mathlib.Data.Fin.Tuple.Sort

namespace DiskCover.TwentyTwo.Polar
open Real Plantri Finset
noncomputable section
set_option maxHeartbeats 2000000
abbrev U := Grid.unit
theorem up : 0 < U := by unfold U Grid.unit; positivity
theorem cycle : π = 5000000 * U := by unfold U Grid.unit; ring

/-- Strict unit distance at radius t from a center of modulus d. -/
def Hit (t d x : ℝ) := t^2 + d^2 - 2*t*d*cos x < 1

theorem radial {t d x : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (h : Hit t d x) :
    t-1 < d ∧ d-1 < t := by
  unfold Hit at h
  have q := mul_le_mul_of_nonneg_left (cos_le_one x) (show 0 ≤ 2*t*d by positivity)
  constructor <;> nlinarith

theorem widen {t d x y : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (h : Hit t d x) (le : cos x ≤ cos y) : Hit t d y := by
  unfold Hit at *
  linarith only [h,mul_le_mul_of_nonneg_left le (show 0 ≤ 2*t*d by positivity)]

theorem tangent {t d c x : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (h : Hit t d x) (le : cos x ≤ c) : t^2 * (1-c^2) < 1 := by
  unfold Hit at h
  linarith only [h,mul_le_mul_of_nonneg_left le (show 0 ≤ 2*t*d by positivity),
    sq_nonneg (d-t*c)]

theorem cosBound (n c : ℤ) (hc : |n| ≤ 15000000 ∧
    (Grid.C n + Grid.E)*1000000000 ≤ c*Grid.S) :
    cos (n*U) ≤ c/1000000000 := by
  have h := (abs_le.mp (Grid.approx n hc.1)).1
  have e : ((Grid.C n:ℝ)+Grid.E)*1000000000 ≤ c*(Grid.S:ℝ) := by exact_mod_cast hc.2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Grid.S by norm_num [Grid.S])
  unfold U
  linarith

theorem farCos {x a : ℝ} (ha : 0 ≤ a) (l : a ≤ |x|) (r : |x| ≤ 2*π-a) :
    cos x ≤ cos a := by
  rw [← cos_abs]
  rcases le_total |x| π with h|h
  · exact cos_le_cos_of_nonneg_of_le_pi ha h l
  rw [← cos_two_pi_sub |x|]
  exact cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)

theorem halfWidth {t d l r φ : ℝ} (ht : 1 < t) (hd : 0 ≤ d)
    (hl : Hit t d (l-φ)) (hr : Hit t d (r-φ))
    (ord : l ≤ r) (span : r-l ≤ π) : Hit t d ((r-l)/2) := by
  have pos : 0 ≤ cos ((r-l)/2) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos],by linarith⟩
  have q := mul_le_mul_of_nonneg_right (cos_le_one (((r-φ)+(l-φ))/2)) pos
  have e := cos_add_cos (r-φ) (l-φ)
  rw [show (r-φ)-(l-φ)=r-l by ring] at e
  have b : cos (r-φ)+cos (l-φ) ≤ 2*cos ((r-l)/2) := by linarith
  unfold Hit at *
  linarith only [hl,hr,mul_le_mul_of_nonneg_left b (show 0 ≤ 2*t*d by nlinarith)]

/-- Choose polar lifts starting at any prescribed cut. -/
theorem liftPolar (p : P) (R s : ℝ) (hp : 0 < R) :
    ∃ d φ : ℝ, 0 ≤ d ∧ s ≤ φ ∧ φ < s+2*π ∧
    d*cos φ = R*p.1 ∧ d*sin φ = R*p.2 := by
  let z : ℂ := ⟨p.1,p.2⟩
  obtain ⟨k,⟨lo,hi⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) z.arg s
  rw [zsmul_eq_mul] at lo hi
  refine ⟨R*‖z‖,_,by positivity,lo,hi,?_,?_⟩
  · rw [cos_sub_int_mul_two_pi,mul_assoc,Complex.norm_mul_cos_arg]
  · rw [sin_sub_int_mul_two_pi,mul_assoc,Complex.norm_mul_sin_arg]

theorem polarHit {p : P} {R d φ t x : ℝ}
    (a : d*cos φ = R*p.1) (b : d*sin φ = R*p.2)
    (h : (t*cos x-R*p.1)^2+(t*sin x-R*p.2)^2 < 1) : Hit t d (x-φ) := by
  rw [← a,← b] at h
  unfold Hit
  rw [cos_sub]
  linarith only [h,congrArg (t^2 * ·) (cos_sq_add_sin_sq x),
    congrArg (d^2 * ·) (cos_sq_add_sin_sq φ)]

theorem scaled {R s : ℝ} {p c : P} (_pos : 0 < R)
    (small : R^2*s < 1) (h : d p c ≤ s) :
    (R*p.1-R*c.1)^2 + (R*p.2-R*c.2)^2 < 1 := by
  have e := (mul_le_mul_of_nonneg_left h (sq_nonneg R)).trans_lt small
  unfold d at e
  linarith only [e]

theorem polarCover {n : ℕ} {R s : ℝ} {z : Layout n} {r φ : Fin n → ℝ}
    (pos : 0 < R) (small : R^2*s < 1) (cov : Covers z s)
    (a : ∀ i, r i*cos (φ i) = R*(z i).1) (b : ∀ i, r i*sin (φ i) = R*(z i).2)
    (t x : ℝ) (ht : 0 ≤ t) (lt : t ≤ R) : ∃ i, Hit t (r i) (x-φ i) := by
  let p : P := (t*cos x/R,t*sin x/R)
  have mem : p ∈ D := by
    change (t*cos x/R)^2 + (t*sin x/R)^2 ≤ 1
    rw [div_pow,div_pow,← add_div,div_le_iff₀ (by positivity),one_mul,
      mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    exact pow_le_pow_left₀ ht lt 2
  obtain ⟨i,hi⟩ := cov p mem
  have h := scaled pos small hi
  have cancel (a : ℝ) : R * (a/R) = a := by field_simp
  exact ⟨i,polarHit (a i) (b i) (by simpa only [p,cancel] using h)⟩

theorem boundAny {t d x l c a : ℝ} (h : Hit t d x) (hd : 0 ≤ d) (lt : l ≤ t)
    (cap : x ≤ π) (pos : 0 ≤ a) (hc : cos a ≤ c)
    (p : 0 ≤ l ∧ c^2 ≤ 1 ∧ 1 ≤ l^2*(1-c^2)) : x ≤ a := by
  by_contra! no
  have r := tangent (p.1.trans lt) hd h ((cos_le_cos_of_nonneg_of_le_pi pos cap no.le).trans hc)
  exact r.not_ge (p.2.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.1 lt 2)
    (sub_nonneg.mpr p.2.1)))

theorem boundRim {t d x u c a : ℝ} (h : Hit t d x) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (du : d ≤ u) (cap : x ≤ π) (pos : 0 ≤ a) (hc : cos a ≤ c)
    (p : u ≤ t*c ∧ 1 ≤ t^2 + u^2 - 2*t*u*c) : x ≤ a := by
  by_contra! no
  have cs := (cos_le_cos_of_nonneg_of_le_pi pos cap no.le).trans hc
  unfold Hit at h
  linarith only [h,p.2,mul_le_mul_of_nonneg_left cs (show 0 ≤ 2*t*d by positivity),
    mul_nonneg (sub_nonneg.mpr du) (show 0 ≤ 2*t*c-u-d by linarith [p.1])]

theorem boundInner {t d x l c a : ℝ} (h : Hit t d x) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (dl : l ≤ d) (cap : x ≤ π) (pos : 0 ≤ a) (hc : cos a ≤ c)
    (p : t*c ≤ l ∧ 1 ≤ t^2 + l^2 - 2*t*l*c) : x ≤ a := by
  by_contra! no
  have cs := (cos_le_cos_of_nonneg_of_le_pi pos cap no.le).trans hc
  unfold Hit at h
  linarith only [h,p.2,mul_le_mul_of_nonneg_left cs (show 0 ≤ 2*t*d by positivity),
    mul_nonneg (sub_nonneg.mpr dl) (show 0 ≤ d+l-2*t*c by linarith [p.1])]

end
end DiskCover.TwentyTwo.Polar
