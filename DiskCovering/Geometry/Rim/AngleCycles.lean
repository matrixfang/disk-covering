import DiskCovering.Geometry.Rim.NineTen

namespace DiskCover.Plantri
open Real
-- A difference inequality x[j] - x[i] ≤ b is an arrow i → j of cost b.
inductive BoundPath {I : Type} (E : I → I → ℝ → Prop) : I → I → ℝ → Prop
  | stop (i) : BoundPath E i i 0
  | step {i j k a b} : E i j a → BoundPath E j k b → BoundPath E i k (a+b)

theorem negative_cycle {I : Type} {E : I → I → ℝ → Prop} {i : I} {c : ℝ}
    (path : BoundPath E i i c) (neg : c < 0) :
    ¬ ∃ x : I → ℝ, ∀ a b t, E a b t → x b - x a ≤ t := by
  rintro ⟨x,p⟩
  have sum {a b w} (q : BoundPath E a b w) : x b - x a ≤ w := by
    induction q with
    | stop => simp
    | step h _ ih => linarith [p _ _ _ h]
  linarith [sum path]

theorem anchor_angle {n : ℕ} {g : Mesh n} {z : Layout n} {s t a b β : ℝ}
    {i j : Fin n} (w : Witness g z s) (lt : s < t) (e : edge g i j)
    (p : d (pt a) (z i) ≤ s) (q : d (pt b) (z j) ≤ s)
    (pos : 0 ≤ β) (gap : 16*t ≤ 2-2*cos β) (hi : b-a ≤ π) : b-a ≤ β := by
  by_contra! far
  have h := anchor_distance w e p q
  have eq := chord_length a (b-a)
  rw [add_sub_cancel] at eq
  linarith [cos_le_cos_of_nonneg_of_le_pi pos hi far.le]

namespace FixedRim.Ten
noncomputable section
def cap := arccos (17/25)
def beta := arccos (-7/25)

theorem deficit : 2*beta + 3*cap < 2*π := by
  have a : 0 < cap := arccos_pos.mpr (by norm_num)
  have b : π/2 < beta := by
    by_contra! h
    have := arccos_le_pi_div_two.mp h
    norm_num at this
  have c : 3*cap ≤ π := by
    have h := arccos_lt_arccos (neg_one_le_cos (π/3)) (y := 17/25)
      (by rw [cos_pi_div_three]; norm_num) (by norm_num)
    rw [arccos_cos (by positivity) (by linarith [pi_pos])] at h
    unfold cap
    linarith
  have f : cos (2*π-2*beta) < cos (3*cap) := by
    rw [cos_two_pi_sub,cos_two_mul,cos_three_mul]
    unfold cap beta
    rw [cos_arccos (by norm_num) (by norm_num),cos_arccos (by norm_num) (by norm_num)]
    norm_num
  by_contra! h
  exact f.not_ge (cos_le_cos_of_nonneg_of_le_pi (by unfold beta; linarith [arccos_le_pi (-7/25)])
    c (by linarith))

variable {g : Mesh 10} {z : Layout 10} {s : ℝ} {u : ℕ → Fin 10} {θ : ℕ → ℝ}

theorem no_pair (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 9 u θ) (lap : θ 9 = θ 0 + 2*π)
    {i j : ℕ} (sep : i+3 ≤ j) (back : j ≤ i+6) (last : j < 9)
    (a : edge g (u i) (u (i+2))) (b : edge g (u j) (u ((j+2)%9))) : False := by
  have sum {x y : ℕ} (p : x ≤ y) (q : y ≤ 9) :
      θ y - θ x ≤ (y:ℝ)*cap - x*cap := by
    rw [← sub_mul]
    exact span_sum span lt arcs p q
  have small : 3*cap < π := by
    have h : π/2 < beta := by
      by_contra! no
      have := arccos_le_pi_div_two.mp no
      norm_num at this
    linarith [deficit]
  have shortcut (x : ℕ) (h : x < 9) (e : edge g (u x) (u ((x+2)%9))) :
      (if x+3 ≤ 9 then θ (x+3) else θ (x-6)+2*π) - θ x ≤ beta := by
    have left : d (pt (θ x)) (z (u x)) ≤ s :=
      (arcs x h).2 _ ⟨le_rfl,(arcs x h).1⟩
    have m : (x+2)%9 < 9 := Nat.mod_lt _ (by decide)
    have right : d (pt (θ ((x+2)%9+1))) (z (u ((x+2)%9))) ≤ s :=
      (arcs _ m).2 _ ⟨(arcs _ m).1,le_rfl⟩
    apply anchor_angle w lt e left _ (arccos_nonneg _) (by
      rw [cos_arccos (by norm_num) (by norm_num)]; norm_num [limit])
    · split
      · rename_i q
        have h := sum (by omega : x ≤ x+3) q
        push_cast at h
        linarith
      rename_i q
      have eq : ((x-6 : ℕ):ℝ) = x-6 := by rw [Nat.cast_sub (by omega)]; norm_num
      have f := sum (Nat.zero_le (x-6)) (by omega)
      rw [eq] at f
      norm_num at f
      have v := sum (show x ≤ 9 by omega) le_rfl
      norm_num at v
      linarith
    split
    · rw [show (x+2)%9 = x+2 by omega] at right ⊢
      exact right
    rw [wrap,show x-6 = (x+2)%9+1 by omega]
    exact right
  have f := shortcut i (by omega) (by rwa [Nat.mod_eq_of_lt (by omega)])
  rw [ite_eq_left (by omega)] at f
  have h := shortcut j last b
  have v := sum sep last.le
  push_cast at v
  split at h
  · rename_i m
    have x := sum (Nat.zero_le i) (by omega)
    have y := sum m le_rfl
    norm_num at x y
    linarith [deficit]
  have q := sum (show j-6 ≤ i by omega) (by omega)
  rw [Nat.cast_sub (by omega)] at q
  norm_num at q
  linarith [deficit]

end
end FixedRim.Ten
#print axioms negative_cycle
#print axioms anchor_angle
#print axioms FixedRim.Ten.no_pair
end DiskCover.Plantri
