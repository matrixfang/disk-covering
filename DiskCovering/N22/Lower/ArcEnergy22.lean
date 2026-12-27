import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real Set
namespace DiskCover.TwentyTwo

private theorem rising {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    {a b : ℝ} (h : a ≤ b) (pos : ∀ x ∈ Icc a b, 0 ≤ g x) : f a ≤ f b := by
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (f:=f) (f':=g) (convex_Icc a b)
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).hasDerivWithinAt) (fun x hx => pos x (interior_subset hx))
  exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

private theorem twice {f g h : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (dd : ∀ x, HasDerivAt g (h x) x) {a b : ℝ} (zero : g a = 0)
    (pos : ∀ x ∈ uIcc a b, 0 ≤ h x) : f a ≤ f b := by
  rcases le_total a b with e|e
  · rw [uIcc_of_le e] at pos
    apply rising d e
    intro x hx
    rw [← zero]
    exact rising dd hx.1 (fun y hy => pos y ⟨hy.1,hy.2.trans hx.2⟩)
  rw [uIcc_of_ge e] at pos
  apply neg_le_neg_iff.mp
  apply rising (fun x => (d x).neg) e
  intro x hx
  apply neg_nonneg.mpr
  rw [← zero]
  exact rising dd hx.2 (fun y hy => pos y ⟨hx.1.trans hy.1,hy.2⟩)

theorem arcMinorant {x y k : ℝ} (bound : ∀ t ∈ uIcc x y, k ≤ cos t) :
    k*(y-x)^2 ≤ 2*(cos x-cos y-sin x*(y-x)) := by
  let f := fun t => -cos t - sin x*(t-x) - k/2*(t-x)^2
  let g := fun t => sin t - sin x - k*(t-x)
  have d (t) : HasDerivAt f (g t) t := by
    unfold f g
    convert ((hasDerivAt_cos t).neg.sub (((hasDerivAt_id' t).sub_const x).const_mul (sin x))).sub
      ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul (k/2)) using 1; ring
  have dd (t) : HasDerivAt g (cos t-k) t := by
    unfold g
    convert ((hasDerivAt_sin t).sub_const (sin x)).sub
      (((hasDerivAt_id' t).sub_const x).const_mul k) using 1; ring
  have w := twice d dd (a:=x) (b:=y) (by simp [g]) (fun t ht => sub_nonneg.mpr (bound t ht))
  unfold f at w
  linarith

theorem arcFourth {x y : ℝ} (lo : 0 ≤ x) (xy : x ≤ y) (hi : y ≤ π) :
    (cos x - sin x*(y-x)/3 - cos x*(y-x)^2/12)*(y-x)^2 ≤
      2*(cos x-cos y-sin x*(y-x)) := by
  let c := cos x
  let s := sin x
  let f := fun t => -cos t - s*(t-x) - c/2*(t-x)^2 + s/6*(t-x)^3 + c/24*(t-x)^4
  let g := fun t => sin t - s - c*(t-x) + s/2*(t-x)^2 + c/6*(t-x)^3
  have d (t) : HasDerivAt f (g t) t := by
    have a := (hasDerivAt_id' t).sub_const x
    unfold f g
    convert ((((hasDerivAt_cos t).neg.sub (a.const_mul s)).sub ((a.pow 2).const_mul (c/2))).add
      ((a.pow 3).const_mul (s/6))).add ((a.pow 4).const_mul (c/24)) using 1; ring
  have dd (t) : HasDerivAt g (cos t-c+s*(t-x)+c/2*(t-x)^2) t := by
    have a := (hasDerivAt_id' t).sub_const x
    unfold g
    convert ((((hasDerivAt_sin t).sub_const s).sub (a.const_mul c)).add
      ((a.pow 2).const_mul (s/2))).add ((a.pow 3).const_mul (c/6)) using 1; ring
  have w : f x ≤ f y := by
    apply twice d dd (by simp [g,s])
    rw [uIcc_of_le xy]
    intro t ht
    have m := arcMinorant (x:=x+π) (y:=t+π) (k:= -cos x) (by
      rw [uIcc_of_le (add_le_add_left ht.1 π)]
      intro v hv
      have r := cos_le_cos_of_nonneg_of_le_pi lo (show v-π ≤ π by linarith [hv.2,ht.2])
        (by linarith [hv.1])
      rw [cos_sub_pi] at r
      linarith)
    rw [cos_add_pi,cos_add_pi,sin_add_pi,add_sub_add_right_eq_sub] at m
    unfold c s
    linarith
  unfold f c s at w
  linarith

end DiskCover.TwentyTwo

namespace DiskCover.TwentyTwo
theorem arcCap {x y k d c s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xhi : x ≤ π) (yhi : y ≤ π) (hd : 0 ≤ d) (cap : y-x ≤ d) (sm : d ≤ 1)
    (hc : c ≤ cos x) (hs : sin x ≤ s)
    (base : k ≤ c) (slope : 0 ≤ 4*s+2*c*d) (sn : 0 ≤ s)
    (test : k ≤ c - s*d/3 - c*d^2/12) :
    k*(y-x)^2 ≤ 2*(cos x-cos y-sin x*(y-x)) := by
  rcases le_total y x with h|h
  · apply arcMinorant
    rw [uIcc_of_ge h]
    intro t ht
    exact base.trans (hc.trans (cos_le_cos_of_nonneg_of_le_pi (hy.trans ht.1) xhi ht.2))
  have l := sub_nonneg.mpr h
  have m : 0 ≤ 4*s+c*(d+(y-x)) := by
    rcases le_total 0 c with p|p
    · linarith only [sn,mul_nonneg p (add_nonneg hd l)]
    · linarith only [slope,mul_nonpos_of_nonpos_of_nonneg p (sub_nonneg.mpr cap)]
  have z : 0 ≤ 12-(y-x)^2 := by nlinarith
  apply le_trans _ (arcFourth hx h yhi)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [test,mul_nonneg m (sub_nonneg.mpr cap),
    mul_nonneg (sub_nonneg.mpr hc) z,mul_nonneg (sub_nonneg.mpr hs) l]

end DiskCover.TwentyTwo
