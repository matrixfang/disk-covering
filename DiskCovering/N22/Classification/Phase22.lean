import DiskCovering.N22.Lower.Stress22
import DiskCovering.N22.Lower.Pair22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
def X := 3*p-1
def β := arctan (q/X)
def D₀ := X^2+q^2

theorem xrange : 3.87046940557620 ≤ X ∧ X ≤ 3.87046940557621 := by
  unfold X p
  constructor <;> linarith [aRange.1,aRange.2]

theorem polar : cos β = X / √D₀ ∧ sin β = q / √D₀ := by
  have u : 0 < X := by linarith [xrange.1]
  have r : √(1+(q/X)^2) = √D₀/X := by
    rw [show 1+(q/X)^2=D₀/X^2 by unfold D₀; field_simp,Real.sqrt_div (by unfold D₀; positivity),
      Real.sqrt_sq u.le]
  unfold β
  rw [cos_arctan,sin_arctan,r]
  have z : 0 < D₀ := by unfold D₀; positivity
  constructor <;> field_simp

theorem phaseBounds : 0.19931 ≤ β ∧ β ≤ 0.19933 := by
  have r : 0 < X := by linarith [xrange.1]
  have g : 0 < q := by linarith [qRange.1]
  have z : 0 < D₀ := by unfold D₀; positivity
  have d : 3.94863 ≤ √D₀ ∧ √D₀ ≤ 3.94867 := by
    have e := Real.sq_sqrt z.le
    unfold D₀ at *
    constructor <;> nlinarith [xrange.1,xrange.2,qRange.1,qRange.2,Real.sqrt_nonneg (X^2+q^2)]
  have l : 0.197998 ≤ sin β ∧ sin β ≤ 0.198002 := by
    rw [polar.2,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith [d.1,d.2,qRange.1,qRange.2]
  have h : 0 < β := arctan_pos.mpr (div_pos g r)
  have k : β < π/2 := arctan_lt_pi_div_two _
  constructor
  · by_contra! w
    have t := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ β)
      (by linarith [pi_gt_d20] : (0.19931:ℝ) ≤ π/2) w.le
    have m := (abs_le.mp (sin_bound (x:=0.19931) (by norm_num))).2
    norm_num at m t
    linarith [l.1]
  · by_contra! w
    have t := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ (0.19933:ℝ)) k.le w.le
    have m := (abs_le.mp (sin_bound (x:=0.19933) (by norm_num))).1
    norm_num at m t
    linarith [l.2]
def Near (x c s ε : ℝ) := |cos x-c| ≤ ε ∧ |sin x-s| ≤ ε

theorem tauNear : Near tau 0.62348980185873 0.78183148246803 0.00000000000002 := by
  obtain ⟨l,r⟩ := aRange
  obtain ⟨m,n⟩ := qRange
  unfold a at l r
  unfold q at m n
  unfold Near
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem betaNear : Near (2*β) 0.92159202829019 0.38815993274935 0.0000000000001 := by
  have x0 : 0 < X := by linarith [xrange.1]
  have z : 0 < D₀ := by unfold D₀; positivity
  have c : cos (2*β)=(X^2-q^2)/D₀ := by
    rw [cos_two_mul',polar.1,polar.2,div_pow,div_pow,sq_sqrt z.le,sub_div]
  have s : sin (2*β)=2*X*q/D₀ := by
    rw [sin_two_mul,polar.1,polar.2, mul_assoc,div_mul_div_comm,← pow_two,sq_sqrt z.le]
    ring
  obtain ⟨xl,xh⟩ := xrange
  obtain ⟨ql,qh⟩ := qRange
  have k : 0 ≤ q := by linarith
  have vx := pow_le_pow_left₀ (by norm_num) xl 2
  have wx := pow_le_pow_left₀ x0.le xh 2
  have vq := pow_le_pow_left₀ (by norm_num) ql 2
  have wq := pow_le_pow_left₀ k qh 2
  have l := mul_le_mul xl ql (by norm_num) x0.le
  have u := mul_le_mul xh qh k (by norm_num)
  unfold Near
  rw [c,s,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    first | (rw [le_sub_iff_add_le,le_div_iff₀ z]; unfold D₀; linarith)
          | (rw [sub_le_iff_le_add,div_le_iff₀ z]; unfold D₀; linarith)

theorem Near.neg {x c s e : ℝ} (h : Near x c s e) : Near (-x) c (-s) e := by
  unfold Near
  rw [cos_neg,sin_neg,neg_sub_neg,abs_sub_comm s]
  exact h

theorem Near.plus {x y c s d t u v e f g : ℝ} (l : Near x c s e) (r : Near y d t f)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1)
    (a : |c*d-s*t-u|+2*(e+f) ≤ g) (b : |s*d+c*t-v|+2*(e+f) ≤ g) :
    Near (x+y) u v g := by
  have prod {i j k l : ℝ} (p : |i-k| ≤ e) (q : |j-l| ≤ f) (m : |k| ≤ 1) (n : |j| ≤ 1) :
      |i*j-k*l| ≤ e+f := by
    rw [show i*j-k*l=(i-k)*j+k*(j-l) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) n).trans p)
      ((mul_le_of_le_one_left (abs_nonneg _) m).trans q)
  have p := abs_le.mp (prod l.1 r.1 hc (abs_cos_le_one _))
  have q := abs_le.mp (prod l.2 r.2 hs (abs_sin_le_one _))
  have i := abs_le.mp (prod l.2 r.1 hs (abs_cos_le_one _))
  have j := abs_le.mp (prod l.1 r.2 hc (abs_sin_le_one _))
  have ac := abs_le.mp (show |c*d-s*t-u| ≤ g-2*(e+f) by linarith)
  have bc := abs_le.mp (show |s*d+c*t-v| ≤ g-2*(e+f) by linarith)
  unfold Near
  rw [cos_add,sin_add,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

end
end DiskCover.TwentyTwo.Stress
