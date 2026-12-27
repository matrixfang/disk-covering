import DiskCovering.N22.Upper.Rings22

namespace DiskCover.TwentyTwo
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 2000000

def scale22 := √((6*cos h^2-1)^2+(2*cos h*sin h)^2)
theorem inv22 : 0 < scale22 ∧ candidate*scale22 = 1 := by
  have l : 0 < 6*cos h^2-1 := by linarith [hcos,abounds.1]
  have p : 0 < scale22 := by unfold scale22; positivity
  have e : candidate = 1/scale22 := by
    unfold candidate scale22
    change 1/√(4*cos h^2*(1-cos h^2)+(6*cos h^2-1)^2) = _
    rw [show 1-cos h^2 = sin h^2 by linarith [cos_sq_add_sin_sq h]]
    congr 2
    ring
  exact ⟨p,by rw [e,div_mul_cancel₀ _ p.ne']⟩

theorem sector22 (t r : ℝ) (hr : 0 ≤ r) (le : r ≤ scale22) :
    ∃ i, d (ray t (candidate*r)) (ring22 i) ≤ candidate^2 := by
  obtain ⟨i,ne,hi⟩ := sector t
  have ii : i.val < 7 := by
    have u : i.val < 8 := i.isLt
    by_contra! v
    apply ne
    apply Fin.ext
    change i.val = 7
    omega
  let k := cos (t-angle22 i.val)
  let z := |sin (t-angle22 i.val)|
  have hk : cos h ≤ k := hi
  have hz : 0 ≤ z := abs_nonneg _
  have ek : k^2+z^2 = 1 := by unfold k z; rw [sq_abs,cos_sq_add_sin_sq]
  have eg := cos_sq_add_sin_sq h
  have hc := cos_pos_of_mem_Ioo (show h ∈ Set.Ioo (-(π/2)) (π/2) by
    constructor <;> unfold h <;> linarith [pi_pos])
  have hs := sin_pos_of_pos_of_lt_pi hpos (by unfold h; linarith [pi_pos])
  have kp := hc.le.trans hk
  have zs : z ≤ sin h := by nlinarith
  have bound : r^2 ≤ (6*cos h^2-1)^2+(2*cos h*sin h)^2 := by
    have m := pow_le_pow_left₀ hr le 2
    unfold scale22 at m
    rwa [sq_sqrt (by positivity)] at m
  have slope : 2*cos h^2*(r*z) ≤ 2*cos h*sin h*(r*k) := by
    have m := mul_le_mul hk zs hz kp
    linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ 2*r*cos h by positivity)]
  have e : (r*k)^2+(r*z)^2 = r^2 := by linear_combination r^2*ek
  have cases22 := wedge (p:=2*cos h^2) (q:=2*cos h*sin h)
    (by linarith [hcos,abounds.1]) (by nlinarith) (by positivity)
    (by linear_combination 4*cos h^2*eg) (by positivity) (by positivity) slope
    (by linarith only [bound,e])
  obtain ⟨j,hj,ej⟩ := endpoints22 i.val ii t
  have shift := offset22 t (angle22 j+h) candidate r k z (cos h) (sin h)
  have useBound {u : ℝ} (v : u ≤ 1) : candidate^2*u ≤ candidate^2 :=
    mul_le_of_le_one_right (sq_nonneg _) v
  rcases cases22 with o|u|b|a
  · refine ⟨21,?_⟩
    norm_num [ring22,d,ray]
    nlinarith only [useBound (show r^2 ≤ 1 by linarith only [e,o]),
      congrArg (fun w : ℝ => (candidate*r)^2*w) (cos_sq_add_sin_sq t)]
  · refine ⟨⟨j+7,by omega⟩,?_⟩
    simp only [ring22,ite_eq_right (by omega : ¬ j+7 < 7),ite_eq_left (by omega : j+7 < 14),Nat.add_sub_cancel]
    rw [shift (2*cos h) ej ek eg]
    apply useBound
    linarith only [u]
  · refine ⟨⟨i.val,by omega⟩,?_⟩
    simp only [ring22,ite_eq_left ii]
    rw [dist22 t (angle22 i.val) candidate r k (4*cos h^2) rfl z ek]
    apply useBound
    linarith only [b]
  · refine ⟨⟨j+14,by omega⟩,?_⟩
    simp only [ring22,ite_eq_right (by omega : ¬ j+14 < 7),ite_eq_right (by omega : ¬ j+14 < 14),
      ite_eq_left (by omega : j+14 < 21),Nat.add_sub_cancel]
    rw [shift (4*cos h) ej ek eg]
    apply useBound
    linarith only [a]

theorem exactUpper : Covers ring22 (candidate^2) := by
  rintro ⟨x,y⟩ hx
  let z : ℂ := ⟨x,y⟩
  have e : (x,y) = ray z.arg ‖z‖ := by
    rw [ray,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  change DiskCover.sq (x,y) ≤ 1 at hx
  rw [e,energy] at hx
  rw [e]
  have p := inv22.1
  have u := sector22 z.arg (scale22*‖z‖) (by positivity)
    (mul_le_of_le_one_right p.le (by nlinarith))
  rwa [← mul_assoc,inv22.2,one_mul] at u

theorem exactMem : candidate ∈ radii := by
  refine ⟨?_,_,exactUpper⟩
  unfold candidate
  positivity

end
end DiskCover.TwentyTwo

namespace DiskCover.TwentyTwo
theorem upperSharp : R ≤ candidate := attained.2 exactMem

theorem byExclusion
    (a : ¬ retained 13 (candidate^2)) (b : ¬ retained 14 (candidate^2))
    (c : ¬ retained 15 (candidate^2)) : IsLeast radii candidate :=
  finish exactMem candidateCut a b c
end DiskCover.TwentyTwo
