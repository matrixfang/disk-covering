import DiskCovering.N21.Classification.Layer21
namespace DiskCover.TwentyOne
open Plantri Real
variable {n k l r : ℕ} {g : Mesh n} {z : Layout n} {s t α : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem three_rods {p q x y : P} (a : d p x ≤ s) (b : d q y ≤ s)
    (f : d x y ≤ 16*s) : d p q ≤ 36*s := by
  unfold d at *
  linarith only [a,b,f,sq_nonneg (p.1-x.1+q.1-y.1),sq_nonneg (p.2-x.2+q.2-y.2),
    sq_nonneg (2*(p.1-q.1)-3*(x.1-y.1)),sq_nonneg (2*(p.2-q.2)-3*(x.2-y.2))]

-- Generalizes the one-edge argument of PrunedSpan to a common neighbour.
private theorem cos_bound {x y : ℝ} (cap : y ≤ 2*π) (lo : 2*π-y ≤ x) (hi : x ≤ y) :
    cos x ≤ cos y := by
  have h : 0 ≤ 2*π-y := by linarith
  by_cases p : x ≤ π
  · simpa only [cos_two_pi_sub] using cos_le_cos_of_nonneg_of_le_pi h p lo
  simpa only [cos_two_pi_sub] using cos_le_cos_of_nonneg_of_le_pi h (by linarith : 2*π-x ≤ π) (by linarith)

theorem hop_span (bound : SpanBound t α r) (gap : 36*t ≤ 2-2*cos (k*α)) (total : k*α ≤ 2*π) (lt : s < t) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j a b : ℕ} (e : Walk g 2 (u i) (u j))
    (p : d (Plantri.pt (θ a)) (z (u i)) ≤ s) (q : d (Plantri.pt (θ b)) (z (u j)) ≤ s)
    (ab : a ≤ b) (bl : b ≤ l) : k < b-a ∨ k < l-(b-a) := by
  by_contra! no
  have left : (b:ℝ) ≤ k + (a:ℝ) := by exact_mod_cast (show b ≤ k+a by omega)
  have right : (l:ℝ) + a ≤ (k:ℝ) + b := by exact_mod_cast (show l+a ≤ k+b by omega)
  have hi : θ b - θ a ≤ k*α := by
    linarith [span_sum bound lt arcs ab bl,mul_le_mul_of_nonneg_right left bound.pos.le]
  have lo : 2*π-k*α ≤ θ b - θ a := by
    have x := span_sum bound lt arcs (Nat.zero_le a) (ab.trans bl)
    rw [Nat.cast_zero] at x
    linarith [span_sum bound lt arcs bl le_rfl,mul_le_mul_of_nonneg_right right bound.pos.le]
  have h : d (Plantri.pt (θ a)) (Plantri.pt (θ b)) ≤ 36*s := by
    have f := walk_distance w e
    norm_num at f
    exact three_rods p q f
  have eq := chord_length (θ a) (θ b - θ a)
  rw [add_sub_cancel] at eq
  linarith [cos_bound total lo hi,gap]

-- The shorter cyclic index distance d satisfies d + k + 2 ≤ l.
-- At an even antipodal split, use two initial anchors as well.
theorem hop_diagonal (bound : SpanBound t α r) (gap : 36*t ≤ 2-2*cos (k*α)) (total : k*α ≤ 2*π) (lt : s < t) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j : ℕ} (ij : i < j) (jl : j < l) (e : Walk g 2 (u i) (u j))
    (size : l ≤ 2*k) : min (j-i) (l-(j-i)) + k + 2 ≤ l := by
  obtain ⟨oi,ci⟩ := arcs i (by omega)
  obtain ⟨oj,cj⟩ := arcs j jl
  have f := hop_span bound gap total lt w arcs lap (a := i) (b := j+1) e
    (ci _ ⟨le_rfl,oi⟩) (cj _ ⟨oj,le_rfl⟩) (by omega) jl
  have r := hop_span bound gap total lt w arcs lap (a := i+1) (b := j) e
    (ci _ ⟨oi,le_rfl⟩) (cj _ ⟨le_rfl,oj⟩) ij jl.le
  have m := hop_span bound gap total lt w arcs lap (a := i) (b := j) e
    (ci _ ⟨le_rfl,oi⟩) (cj _ ⟨le_rfl,oj⟩) ij.le jl.le
  omega

theorem shared (lt : s < limit) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j : ℕ} (ij : i < j) (jl : j < l) {v : Fin n}
    (a : edge g (u i) v) (b : edge g v (u j)) (size : l ≤ 15) :
    min (j-i) (l-(j-i)) + 10 ≤ l := by
  apply hop_diagonal (k:=8) span (by norm_num; exact twoGap) _ lt w arcs lap ij jl
    (.cons a (.cons b (.nil _))) (by omega)
  norm_num [cap,Grid.unit]
  linarith [pi_pos]

#print axioms shared
end DiskCover.TwentyOne
