import DiskCovering.N22.Classification.Local13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Winding
noncomputable section
set_option maxHeartbeats 2100000

def arg (p q : P) := Winding.angle (q-p)
def corner (p q r : P) := Winding.turn (arg p r - arg p q)
def len (p : P) := ‖(⟨p.1,p.2⟩ : ℂ)‖
theorem lenSq (p : P) : len p^2 = norm2 p := by
  rw [len,Complex.sq_norm,Complex.normSq_apply,norm2,pow_two,pow_two]

theorem polarXY (p : P) : len p * cos (angle p) = p.1 ∧ len p * sin (angle p) = p.2 :=
  ⟨Complex.norm_mul_cos_arg _,Complex.norm_mul_sin_arg _⟩
theorem coord (p q r : P) :
    len (q-p)*len (r-p)*sin (corner p q r) = 2*tri p q r ∧
    len (q-p)*len (r-p)*cos (corner p q r) = dot (q-p) (r-p) := by
  let b := q-p
  let c := r-p
  have E : 2*tri p q r = cross b c := by
    simp only [tri,cross,b,c,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [E]
  change len b*len c*sin (Winding.turn (angle c-angle b)) = cross b c ∧
    len b*len c*cos (Winding.turn (angle c-angle b)) = dot b c
  obtain ⟨k,e,_⟩ := spec (angle c-angle b)
  rw [e,zsmul_eq_mul,sin_sub_int_mul_two_pi,cos_sub_int_mul_two_pi,sin_sub,cos_sub]
  unfold cross dot
  rw [← (polarXY b).1,← (polarXY b).2,← (polarXY c).1,← (polarXY c).2]
  constructor <;> ring

theorem posCorner {p q r : P} (h : 0 < tri p q r) :
    0 < corner p q r ∧ corner p q r < π := by
  obtain ⟨k,_,a,b⟩ := spec (arg p r-arg p q)
  refine ⟨?_,b⟩
  by_contra! l
  have e := sin_nonpos_of_nonpos_of_neg_pi_le l a
  have m : 0 ≤ len (q-p)*len (r-p) := by unfold len; positivity
  linarith only [mul_nonpos_of_nonneg_of_nonpos m e,(coord p q r).1,h]

theorem triRot (p q r : P) : tri p q r = tri q r p := by unfold tri; ring

theorem sumCorner {p q r : P} (h : 0 < tri p q r) :
    corner p q r + corner q r p + corner r p q = π := by
  have a := posCorner h
  have b := posCorner (show 0 < tri q r p by rwa [← triRot])
  have c := posCorner (show 0 < tri r p q by rw [triRot]; exact h)
  have opp (x y : P) (n : x ≠ y) : ∃ k : ℤ, arg x y - arg y x = π + k*(2*π) := by
    let z : ℂ := ⟨(y-x).1,(y-x).2⟩
    have zz : z ≠ 0 := by
      intro e
      apply n
      have l := congrArg Complex.re e
      have r := congrArg Complex.im e
      simp [z] at l r
      exact Prod.ext (sub_eq_zero.mp l).symm (sub_eq_zero.mp r).symm
    have l : arg y x = (-z).arg := by
      unfold arg angle
      congr 1
      apply Complex.ext <;> simp [z]
    rw [l]
    change ∃ k : ℤ, z.arg - (-z).arg = _
    by_cases u : 0 < z.im ∨ z.im = 0 ∧ z.re < 0
    · rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr u]
      exact ⟨0,by simp⟩
    have v : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re := by
      have n : z.re ≠ 0 ∨ z.im ≠ 0 := by
        by_contra! e
        exact zz (Complex.ext e.1 e.2)
      grind
    rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr v]
    exact ⟨-1,by push_cast; ring⟩
  have d (x y z : P) (t : 0 < tri x y z) : x ≠ y := by
    rintro rfl
    unfold tri cross at t
    linarith
  obtain ⟨i,u⟩ := opp p q (d _ _ _ h)
  obtain ⟨j,v⟩ := opp q r (d _ _ _ (by rwa [← triRot]))
  obtain ⟨k,w⟩ := opp r p (d _ _ _ (by rw [triRot]; exact h))
  obtain ⟨l,x,_⟩ := spec (arg p r-arg p q)
  obtain ⟨m,y,_⟩ := spec (arg q p-arg q r)
  obtain ⟨n,z,_⟩ := spec (arg r q-arg r p)
  rw [zsmul_eq_mul] at x y z
  let t := -(i+j+k+l+m+n)-2
  have e : corner p q r + corner q r p + corner r p q = π + (t:ℝ)*(2*π) := by
    unfold corner t
    push_cast
    linarith only [u,v,w,x,y,z]
  rcases lt_trichotomy t 0 with g|g|g
  · have r' : (t:ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right r' pi_pos.le,pi_pos]
  · simp [g] at e; exact e
  have r' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  linarith [mul_le_mul_of_nonneg_right r' pi_pos.le]
end

end DiskCover.TwentyTwo.Area13
