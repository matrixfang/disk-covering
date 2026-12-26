import DiskCovering.N21.Classification.Rim21
namespace DiskCover.TwentyOne
open Finset Plantri Real
variable {n : ℕ} {g : Mesh n} {c : Layout n} {s t : ℝ}

theorem rimOwners (w : Witness g c s) :
    Outer c s (g.b.image Prod.fst) ∧ (g.b.image Prod.fst).card = g.b.card := by
  obtain ⟨l,hl,u,θ,_,wrap,inj,edges,arcs⟩ := w.1
  refine ⟨⟨?_,?_⟩,card_image_of_injOn ?_⟩
  · intro p hp
    let z : ℂ := ⟨p.1,p.2⟩
    have norm : ‖z‖ = 1 := by
      rw [Complex.norm_def]
      have h : Complex.normSq z = 1 := by
        rw [Complex.normSq_apply]
        simpa [z,sq,pow_two] using hp
      rw [h,sqrt_one]
    obtain ⟨k,⟨lo,hi⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) z.arg (θ 0)
    let a := z.arg - k • (2*π)
    have eq : Plantri.pt a = p := by
      have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [norm]; norm_num)
      simp [Plantri.pt,a,zsmul_eq_mul,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi,
        Complex.cos_arg nz,Complex.sin_arg,norm]; rfl
    have find (j : ℕ) (hj : j ≤ l) (up : a < θ j) :
        ∃ i < l, a ∈ Set.Icc (θ i) (θ (i+1)) := by
      induction j with
      | zero => exact False.elim (up.not_ge lo)
      | succ j ih =>
        rcases lt_or_ge a (θ j) with h|h
        · exact ih (by omega) h
        exact ⟨j,hj,h,up.le⟩
    obtain ⟨i,h,m⟩ := find l le_rfl (by rw [wrap]; exact hi)
    refine ⟨u i,mem_image.mpr ⟨_,(edges _).mpr ⟨i,h,rfl⟩,rfl⟩,?_⟩
    rw [← eq]
    exact (arcs i h).2 a m
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,rfl⟩ := (edges _).mp hx
    exact ⟨_,onCircle (θ j),(arcs j hj).2 _ ⟨le_rfl,(arcs j hj).1⟩⟩
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := (edges _).mp hx
    obtain ⟨j,hj,rfl⟩ := (edges _).mp hy
    rw [inj i hi j hj e]

theorem restrict {cat : Finset (Mesh n)} (safe : ImprovementPreserved cat t)
    (ok : ∀ h ∈ cat, Disk h) (le : t ≤ (131423/500000:ℝ)^2) :
    ImprovementPreserved (cat.filter fun h => 12 ≤ h.b.card ∧ h.b.card+6 ≤ n) t := by
  intro better
  obtain ⟨h,m,z,r,lt,w⟩ := safe better
  obtain ⟨hb,eq⟩ := rimOwners w
  have b := bounds (witness_covers (ok h m) w) hb (lt.trans_le le)
  rw [eq] at b
  exact ⟨h,mem_filter.mpr ⟨m,b⟩,z,r,lt,w⟩

#print axioms restrict
end DiskCover.TwentyOne
