import DiskCovering.N22.Upper.Wedge22

namespace DiskCover.TwentyTwo
open Real Disk8.Wheel
noncomputable section
def angle22 (i : ℕ) := (i:ℝ)*(2*π)/7
def ring22 (i : Fin 22) : P :=
  if i.val < 7 then ray (angle22 i.val) (candidate*(4*cos h^2))
  else if i.val < 14 then ray (angle22 (i.val-7)+h) (candidate*(2*cos h))
  else if i.val < 21 then ray (angle22 (i.val-14)+h) (candidate*(4*cos h))
  else (0,0)

theorem previous22 (i : ℕ) (hi : i < 7) :
    ∃ j : ℕ, j < 7 ∧ ∀ r, ray (angle22 j+h) r = ray (angle22 i-h) r := by
  by_cases z : i = 0
  · subst i
    refine ⟨6,by decide,?_⟩
    intro r
    rw [show angle22 6+h = angle22 0-h+2*π by norm_num [angle22,h]; ring]
    simp [ray]
  refine ⟨i-1,by omega,?_⟩
  intro r
  rw [show angle22 (i-1)+h = angle22 i-h by
    unfold angle22 h
    rw [Nat.cast_sub (by omega : 1 ≤ i)]
    push_cast
    ring]

theorem endpoints22 (i : ℕ) (hi : i < 7) (t : ℝ) :
    ∃ j : ℕ, j < 7 ∧ cos (t-(angle22 j+h)) =
      cos (t-angle22 i)*cos h + |sin (t-angle22 i)| * sin h := by
  rcases le_total 0 (sin (t-angle22 i)) with a|a
  · refine ⟨i,hi,?_⟩
    rw [abs_of_nonneg a,← sub_sub,cos_sub]
  obtain ⟨j,hj,e⟩ := previous22 i hi
  refine ⟨j,hj,?_⟩
  have b := congrArg (d (ray t 1)) (e 1)
  rw [cosine,cosine,show t-(angle22 i-h) = t-angle22 i+h by ring,cos_add] at b
  rw [abs_of_nonpos a]
  linarith

theorem dist22 (t v r a k b : ℝ) (e : cos (t-v) = k) (z : ℝ)
    (q : k^2+z^2 = 1) :
    d (ray t (r*a)) (ray v (r*b)) =
      r^2*((a*k-b)^2+(a*z)^2) := by
  rw [cosine,e]
  linear_combination -r^2*a^2*q

theorem offset22 (t v r a k z c s b : ℝ) (e : cos (t-v) = k*c+z*s)
    (q : k^2+z^2 = 1) (g : c^2+s^2 = 1) :
    d (ray t (r*a)) (ray v (r*b)) =
      r^2*((a*k-b*c)^2+(a*z-b*s)^2) := by
  rw [cosine,e]
  linear_combination -r^2*a^2*q - r^2*b^2*g

end
end DiskCover.TwentyTwo
