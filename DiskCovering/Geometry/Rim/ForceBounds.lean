import DiskCovering.Geometry.Rim.TenConstants
namespace DiskCover.Plantri.Force
open Real FixedRim.Ten
noncomputable section
set_option maxHeartbeats 1500000

def turn (a : ℝ) (p : P) : P :=
  (cos a*p.1+sin a*p.2,cos a*p.2-sin a*p.1)

theorem turn_d (a : ℝ) (p q : P) : d (turn a p) (turn a q) = d p q := by
  unfold d turn
  dsimp
  linear_combination ((p.1-q.1)^2+(p.2-q.2)^2)*sin_sq_add_cos_sq a

theorem turn_pt (a b : ℝ) : turn a (pt b) = pt (b-a) := by
  simp [turn,pt,cos_sub,sin_sub,mul_comm]

def α := arccos (8151/11849)
def β := arccos (-6641/26641)
theorem trigA : cos α = 8151/11849 ∧ sin α = 8600/11849 := by
  have c : cos α = 8151/11849 := cos_arccos (by norm_num) (by norm_num)
  have p : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  exact ⟨c,by nlinarith [sin_sq_add_cos_sq α]⟩
theorem trigB : cos β = -6641/26641 ∧ sin β = 25800/26641 := by
  have c : cos β = -6641/26641 := cos_arccos (by norm_num) (by norm_num)
  have p : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  exact ⟨c,by nlinarith [sin_sq_add_cos_sq β]⟩

theorem upperA : 3*α < π := by
  have p := arccos_lt_arccos (neg_one_le_cos (π/3)) (y := 8151/11849)
    (by rw [cos_pi_div_three]; norm_num) (by norm_num)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at p
  unfold α
  linarith

theorem narrow : 6*α+β < 3*π := by
  linarith [upperA, show β ≤ π from arccos_le_pi _]

theorem small {s : ℝ} (lt : s < R^2) : s < (79/200:ℝ)^2 := by
  nlinarith [initial.1,initial.2]

theorem arc {s a b : ℝ} {p : P} (lt : s < R^2) (ord : a ≤ b)
    (hit : ∀ x ∈ Set.Icc a b, d (pt x) p ≤ s) : b-a ≤ α := by
  by_contra! h
  have t := diameter_sq (hit _ ⟨le_rfl,ord⟩)
    (hit (a+α) ⟨by linarith [show 0 ≤ α from arccos_nonneg _],by linarith⟩)
  rw [chord_length] at t
  linarith [trigA.1,small lt]

theorem shortcut {n} {g : Mesh n} {z s i j a b} (w : Witness g z s) (lt : s < R^2)
    (e : edge g i j) (p : d (pt a) (z i) ≤ s) (q : d (pt b) (z j) ≤ s)
    (hi : b-a ≤ 3*α) : b-a ≤ β :=
  anchor_angle w (small lt) e p q (arccos_nonneg _) (by rw [trigB.1]; norm_num)
    (hi.trans upperA.le)

theorem proj {p q : P} {s : ℝ} (a b k : ℝ) (pos : 0 < k)
    (bound : (a^2+b^2)*(79/200)^2 ≤ k^2) (lt : s < R^2) (hit : d p q ≤ s) :
    a*(p.1-q.1)+b*(p.2-q.2) ≤ k := by
  have t := mul_le_mul_of_nonneg_left (hit.trans (small lt).le) (show 0 ≤ a^2+b^2 by positivity)
  unfold d at t
  have sq : (a*(p.1-q.1)+b*(p.2-q.2))^2 ≤ k^2 := by
    linarith only [t,bound,sq_nonneg (b*(p.1-q.1)-a*(p.2-q.2))]
  nlinarith

theorem sector {a x b : ℝ} (u v k : ℝ) (lo : a ≤ x) (hi : x ≤ b) (width : b-a < π)
    (pos : 0 ≤ k) (left : k ≤ u*cos a+v*sin a) (right : k ≤ u*cos b+v*sin b) :
    k ≤ u*(pt x).1 + v*(pt x).2 := by
  rcases lo.eq_or_lt with rfl|l
  · exact left
  have p := sin_pos_of_pos_of_lt_pi (show 0 < b-a by linarith) width
  have t := mul_le_mul_of_nonneg_right left
    (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b-x) (by linarith))
  have r := mul_le_mul_of_nonneg_right right
    (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x-a) (by linarith))
  have h : sin (b-a) ≤ sin (b-x)+sin (x-a) := by
    rw [show b-a=(b-x)+(x-a) by ring,sin_add]
    have y := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b-x) (by linarith)
    have z := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x-a) (by linarith)
    nlinarith [cos_le_one (x-a),cos_le_one (b-x)]
  have u' := mul_le_mul_of_nonneg_left h pos
  apply le_of_mul_le_mul_right _ p
  simp only [sin_sub,pt] at t r u' ⊢
  linarith only [t,r,u']
end
end DiskCover.Plantri.Force
