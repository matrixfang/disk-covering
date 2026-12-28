import DiskCovering.N22.Classification.RimData22

namespace DiskCover.TwentyTwo
open Real Plantri Finset
noncomputable section
set_option maxHeartbeats 1800000

namespace Polar

-- Cut at zero. An arc straddling the cut contributes two pieces of the
-- same total length, including when its midpoint lies exactly at zero.
theorem clip {p r : ℝ} (a : 0 ≤ p) (b : p ≤ 2*π) (c : 0 ≤ r) (_d : r ≤ π) :
    ∃ f h : Bool → ℝ, (∀ k, 0 ≤ h k) ∧ h true+h false=r ∧
      ∀ x, 0 < x → x < 2*π → cos r < cos (x-p) → ∃ k, |x-f k| ≤ h k := by
  have lim (x) (m : cos r < cos (x-p)) : |x-p| ≤ r ∨ 2*π-r < |x-p| := by
    by_cases l : |x-p| ≤ r
    · exact .inl l
    exact .inr (lt_of_not_ge (fun u => m.not_ge (farCos c (le_of_not_ge l) u)))
  by_cases l : p < r
  · refine ⟨fun k => if k then (p+r)/2 else 2*π-(r-p)/2,
      fun k => if k then (p+r)/2 else (r-p)/2,?_,by simp;ring,?_⟩
    · intro k;dsimp only;split <;> linarith
    intro x u v w
    by_cases t : x ≤ p+r
    · exact ⟨true,abs_le.mpr (by simp;constructor <;> linarith)⟩
    have h := (lim x w).resolve_left (by intro e;linarith [abs_le.mp e])
    rw [abs_of_pos (by linarith : 0 < x-p)] at h
    exact ⟨false,abs_le.mpr (by simp;constructor <;> linarith)⟩
  by_cases j : 2*π < p+r
  · refine ⟨fun k => if k then (p-r+2*π)/2 else (p+r-2*π)/2,
      fun k => if k then (2*π-p+r)/2 else (p+r-2*π)/2,?_,by simp;ring,?_⟩
    · intro k;dsimp only;split <;> linarith
    intro x u v w
    by_cases t : p-r ≤ x
    · exact ⟨true,abs_le.mpr (by simp;constructor <;> linarith)⟩
    have h := (lim x w).resolve_left (by intro e;linarith [abs_le.mp e])
    rw [abs_of_neg (by linarith : x-p < 0)] at h
    exact ⟨false,abs_le.mpr (by simp;constructor <;> linarith)⟩
  refine ⟨fun _ => p,fun k => if k then r else 0,by intro k;dsimp only;split <;> linarith,by simp,?_⟩
  intro x u v w
  exact ⟨true,(lim x w).resolve_right (not_lt.mpr (abs_le.mpr (by constructor <;> linarith)))⟩

theorem sevenInner (D : Data 3.94863) : 7 ≤ D.Bᶜ.card := by
  obtain ⟨i,t⟩ := D.cover 0 0 le_rfl (by norm_num)
  have l : D.r i ≤ 1 := by linarith [(radial le_rfl (D.pos i) t).2]
  have outer (j) (m : j ∈ D.B) : 2.94863 ≤ D.r j := by
    linarith [(radial (by norm_num) (D.pos j) (D.rim j m)).1]
  have m : i ∈ D.Bᶜ := mem_compl.mpr (fun k => by linarith [outer i k])
  let r (j : Label) := if j=i then π/8 else 860000*U
  have pos (j) : 0 ≤ r j := by unfold r;split <;> linarith [cycle,up]
  have cap (j) : r j ≤ π := by unfold r;split <;> linarith [cycle,up]
  choose f h hp he cover using fun j => clip (D.lift j).1 (D.lift j).2.le (pos j) (cap j)
  have e := intervals (D.Bᶜ ×ˢ (univ : Finset Bool)) (fun p => f p.1 p.2) (fun p => h p.1 p.2)
    (fun _ _ => hp _ _) 0 (2*π) (by
      intro x u v
      obtain ⟨j,a⟩ := D.cover 1.94863 x (by norm_num) (by norm_num)
      have n : j ∉ D.B := fun k => by linarith [outer j k,(radial (by norm_num) (D.pos j) a).2]
      have z : cos (r j) < cos (x-D.φ j) := by
        unfold r
        split
        · rename_i eq
          subst j
          exact centerClose (by norm_num) (D.pos _) l a
        by_contra! w
        have q := cosBound 860000 857600000 (by decide +kernel)
        norm_num only [Int.cast_ofNat] at q
        have y := tangent (by norm_num) (D.pos j) a (w.trans q)
        norm_num at y
      obtain ⟨k,t⟩ := cover j x u v z
      exact ⟨(j,k),mem_product.mpr ⟨mem_compl.mpr n,mem_univ _⟩,t⟩)
  rw [sum_product] at e
  simp only [Fintype.sum_bool,he] at e
  rw [← sum_erase_add _ _ m] at e
  have w : ∑ j ∈ D.Bᶜ.erase i, r j = (D.Bᶜ.erase i).card * (860000*U) := by
    rw [sum_congr rfl (g:=fun _ => 860000*U) (fun j k => ite_eq_right (mem_erase.mp k).1),sum_const,nsmul_eq_mul]
  rw [w,show r i = π/8 by simp [r]] at e
  by_contra! bad
  have y : ((D.Bᶜ.erase i).card:ℝ) ≤ 5 := by
    exact_mod_cast (show (D.Bᶜ.erase i).card ≤ 5 by rw [card_erase_of_mem m];omega)
  linarith only [e,mul_le_mul_of_nonneg_right y up.le,cycle,up]
end Polar
end
end DiskCover.TwentyTwo
