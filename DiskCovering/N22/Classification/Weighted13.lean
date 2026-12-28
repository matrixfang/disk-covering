import DiskCovering.N22.Classification.Hinge13
import DiskCovering.N22.Classification.Trig13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri
noncomputable section
set_option maxHeartbeats 1800000

theorem extras {u v p : P} (a : d (zoom p) u ≤ 1) (b : d (zoom p) v ≤ 1)
    (c : norm2 p = 1) :
    extra u v p + norm2 (half u v) ≤ 1.675 ∧
    extra u v p + 0.25934*norm2 (half u v) ≤ 1.06068 ∧
    extra u v p + 0.41529*norm2 (half u v) ≤ 1.17985 ∧
    extra u v p + 0.54*norm2 (half u v) ≤ 1.27982 := by
  let e := half u v
  let y := mid u v-zoom p
  have f : extra u v p = cross e y + cross e (-p)/2 := by
    simp only [extra,cross,e,y,half,mid,zoom,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,
      factor,size]
    ring
  have g : norm2 (-p) = 1 := by simpa [norm2] using c
  have z : 0 ≤ norm2 e := by unfold norm2; positivity
  have h : norm2 e + norm2 y ≤ 1 := by
    convert hinge u v (zoom p) a b using 2
    simp only [y,norm2,Prod.fst_sub,Prod.snd_sub]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · have y0 := young e y 1.43855 (by norm_num)
    have y1 := young e (-p) 0.47229 (by norm_num)
    norm_num at y0 y1
    linarith only [f,g,z,h,y0,y1]
  · have y0 := young e y 0.84549 (by norm_num)
    have y1 := young e (-p) 0.43038 (by norm_num)
    norm_num at y0 y1
    linarith only [f,g,z,h,y0,y1]
  · have y0 := young e y 0.95821 (by norm_num)
    have y1 := young e (-p) 0.44328 (by norm_num)
    norm_num at y0 y1
    linarith only [f,g,z,h,y0,y1]
  · have y0 := young e y 1.05393 (by norm_num)
    have y1 := young e (-p) 0.45174 (by norm_num)
    norm_num at y0 y1
    linarith only [f,g,z,h,y0,y1]

theorem obtuse {x a b : ℝ} (lo : π/2 ≤ x) (hi : x < π)
    (h : a*(1-cos x) ≤ b*sin x) (p : 0.7972 < a) (u : b ≤ 1) :
    x ≤ π/2+0.27 ∧ a+0.75*(x-π/2) ≤ b := by
  have z := sin_pos_of_pos_of_lt_pi (pi_div_two_pos.trans_le lo) hi
  have k : a*(1-cos x) ≤ 1 := h.trans ((mul_le_of_le_one_left z.le u).trans (sin_le_one _))
  have c : -cos x = sin (x-π/2) := by rw [sin_sub,sin_pi_div_two,cos_pi_div_two]; ring
  have t : x ≤ π/2+0.27 := by
    by_contra! l
    have r := sin_le_sin_of_le_of_le_pi_div_two (x:=0.27)
      (y:=x-π/2) (by linarith [pi_pos]) (by linarith) (by linarith)
    have s := sin_ge_sub_cube (show (0:ℝ) ≤ 0.27 by norm_num)
    have g : 0.26 ≤ -cos x := by linarith
    linarith only [k,p,mul_le_mul_of_nonneg_left g (show 0 ≤ a by linarith)]
  have y : 0.96*(x-π/2) ≤ -cos x := by
    have d : 0 ≤ x-π/2 := by linarith
    have e : (x-π/2)^2 ≤ 0.08 := by nlinarith
    linarith only [c,mul_le_mul_of_nonneg_right e d,sin_ge_sub_cube d,d]
  have v : 0 ≤ b := by
    by_contra! neg
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg neg.le z.le,
      mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ -cos x by linarith),p]
  refine ⟨t,?_⟩
  linarith only [h,mul_le_mul_of_nonneg_left (sin_le_one x) v,lo,
    mul_le_mul_of_nonneg_left y (show 0 ≤ a by linarith),
    mul_le_mul_of_nonneg_right p.le (show 0 ≤ x-π/2 by linarith)]

theorem sharp {x a b k : ℝ} (l : 0 < x) (r : x ≤ π/2)
    (h : a*(1-cos x) ≤ b*sin x) (p : a ≤ sin x*(1+cos x))
    (kl : 0 ≤ k) (ku : k ≤ 1) :
    a-k*b ≤ sin x*(1+cos x)-k*sin x^2 := by
  have z := sin_pos_of_pos_of_lt_pi l (by linarith [pi_pos])
  have y := cos_nonneg_of_mem_Icc (x:=x) ⟨by linarith [pi_pos],r⟩
  have s : 0 ≤ sin x-k*(1-cos x) := by
    have t : 1 ≤ cos x+sin x := by nlinarith [cos_sq_add_sin_sq x,mul_nonneg z.le y]
    linarith only [t,mul_le_mul_of_nonneg_right ku (sub_nonneg.mpr (cos_le_one x))]
  apply le_of_mul_le_mul_left _ z
  linarith only [mul_le_mul_of_nonneg_left p s,mul_le_mul_of_nonneg_left h kl,
    congrArg (k*sin x * ·) (cos_sq_add_sin_sq x)]

theorem weighted {p q r x : P} {k w m B : ℝ}
    (u : d x p ≤ 1) (v : d x q ≤ 1) (t : d x r ≤ 1) (h : 0.7972 < tri p q r)
    {e : ℝ} (small : e+k*norm2 (half q r) ≤ w) (large : e+norm2 (half q r)+m*π/6 ≤ B)
    (lo : 0 ≤ k) (hi : k ≤ 1) (hm : m ≤ 0.75)
    (trig : ∀ {a : ℝ}, 0 ≤ a → a ≤ π/2 →
      sin a*(1+cos a)-k*sin a^2+w+m*(a-π/3) ≤ B) :
    tri p q r + e + m*(corner p q r-π/3) ≤ B := by
  have n : 0 < tri p q r := by linarith
  obtain ⟨l,b⟩ := posCorner n
  have f := (opposite p q r).resolve_right n.not_ge
  rcases le_total (corner p q r) (π/2) with g|g
  · have j := acuteArea u v t n (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],g⟩)
    linarith only [sharp l g f j lo hi,small,trig l.le g]
  have a : norm2 (half q r) ≤ 1 := by
    have z : 0 ≤ norm2 (x-mid q r) := by unfold norm2; positivity
    linarith only [hinge q r x v t,z]
  linarith only [(obtuse g b f h a).2,large,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr g)]
end
end DiskCover.TwentyTwo.Area13
