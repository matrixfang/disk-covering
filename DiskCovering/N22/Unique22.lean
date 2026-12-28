import DiskCovering.N22.Classification.Fourteen22
import DiskCovering.N22.Classification.Thirteen22
import DiskCovering.N22.Classification.Fifteen22

namespace DiskCover.TwentyTwo.Direct
open Plantri Plantri.FixedRim
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem exclude13 : Exclude 13 := geometric13

theorem exclude15 : Exclude 15 := geometric15

theorem recognize : Recognize14 := geometric14

/-- The candidate is attained. Every cover at or below its squared radius
has that radius and is a rotation and relabeling of the same layout. -/
theorem unique22 :
    Covers ring22 (candidate^2) ∧
    ∀ (c : Layout 22) (s : ℝ), Covers c s → s ≤ candidate^2 →
      s = candidate^2 ∧ ∃ (σ : Equiv.Perm (Fin 22)) (t : ℝ),
        ∀ i, c (σ i) = Stress.frame t (28+i.val) :=
  ⟨exactUpper,fun _ _ cov le => fromTopology exclude13 recognize exclude15 cov le⟩

open Real Stress in
private theorem rotateFrame (a b : ℝ) (i : Fin 22) :
    let z := frame a (28+i.val)
    frame b (28+i.val) =
      (z.1*cos (b-a) - z.2*sin (b-a), z.1*sin (b-a) + z.2*cos (b-a)) := by
  have rot (j : ℕ) (x y : ℝ) :
      V (base b j) x y =
        ((V (base a j) x y).1*cos (b-a) - (V (base a j) x y).2*sin (b-a),
         (V (base a j) x y).1*sin (b-a) + (V (base a j) x y).2*cos (b-a)) := by
    rw [show base b j = base a j + (b-a) by unfold base; ring]
    simp only [V,cos_add,sin_add,Prod.mk.injEq]
    constructor <;> ring
  fin_cases i <;> exact rot _ _ _

open Real in
theorem congruent22 {c z : Layout 22}
    (hc : Covers c (candidate^2)) (hz : Covers z (candidate^2)) :
    ∃ (σ : Equiv.Perm (Fin 22)) (t : ℝ), ∀ i,
      z (σ i) = ((c i).1*cos t - (c i).2*sin t, (c i).1*sin t + (c i).2*cos t) := by
  obtain ⟨_,p,a,f⟩ := unique22.2 c _ hc le_rfl
  obtain ⟨_,q,b,g⟩ := unique22.2 z _ hz le_rfl
  refine ⟨p.symm.trans q,b-a,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := p.surjective i
  rw [Equiv.trans_apply, Equiv.symm_apply_apply,g,f]
  exact rotateFrame a b j

theorem squareLower22 {c : Layout 22} {s : ℝ} (cov : Covers c s) : candidate^2 ≤ s := by
  rcases le_total (candidate^2) s with h|h
  · exact h
  exact (unique22.2 c s cov h).1.ge

theorem optimal22 : IsLeast radii candidate := by
  refine ⟨exactMem,?_⟩
  rintro r ⟨p,z,cov⟩
  nlinarith only [squareLower22 cov,p,exactMem.1]

open Real in
theorem explicit22 :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ z : Fin 22 → ℝ × ℝ,
      ∀ x y : ℝ, x^2+y^2 ≤ 1 → ∃ i : Fin 22,
        (x-(z i).1)^2+(y-(z i).2)^2 ≤ r^2}
      (1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1)) := by
  rw [show 1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1) = candidate by unfold candidate;ring_nf]
  refine ⟨⟨exactMem.1,ring22,fun x y h => exactUpper (x,y) h⟩,?_⟩
  rintro r ⟨p,z,h⟩
  exact optimal22.2 ⟨p,z,fun x hx => h x.1 x.2 hx⟩

end DiskCover.TwentyTwo.Direct
