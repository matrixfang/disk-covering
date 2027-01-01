import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Numeric
namespace DiskCover.Gap24
open Real
noncomputable section
def rot (a : ℝ) (p : P) : P :=
  (cos a*p.1+sin a*p.2,cos a*p.2-sin a*p.1)
theorem rotD (a : ℝ) (p q : P) : d (rot a p) (rot a q) = d p q := by
  unfold d rot
  dsimp
  linear_combination ((p.1-q.1)^2+(p.2-q.2)^2)*sin_sq_add_cos_sq a
theorem rotSq (a : ℝ) (p : P) : sq (rot a p) = sq p := by
  simpa [rot,d,sq] using rotD a p (0,0)
theorem invRot (a : ℝ) (p : P) : rot a (rot (-a) p) = p := by
  apply Prod.ext <;> simp [rot] 
  · linear_combination p.1*sin_sq_add_cos_sq a
  · linear_combination p.2*sin_sq_add_cos_sq a

theorem reindex (z : Layout 24) (s a : ℝ) (σ : Equiv.Perm I) :
    Covers z s ↔ Covers (fun i => rot a (z (σ i))) s := by
  constructor
  · intro h p hp
    obtain ⟨i,t⟩ := h (rot (-a) p) (by change sq _ ≤ 1; rw [rotSq]; exact hp)
    refine ⟨σ.symm i,?_⟩
    simp only [σ.apply_symm_apply]
    rwa [← rotD a, invRot] at t
  intro h p hp
  obtain ⟨i,t⟩ := h (rot a p) (by change sq _ ≤ 1; rw [rotSq]; exact hp)
  exact ⟨σ i,by rwa [rotD] at t⟩

theorem completePerm {c z : Layout 24} (b : Box24 c) (a : ℝ) (f : I → I)
    (e : ∀ i, i ≠ 19 → rot a (z (f i)) = c i) :
    ∃ (σ : Equiv.Perm I) (w : P), (fun i => rot a (z (σ i))) = replace c w := by
  let S := (Finset.univ : Finset I).erase 19
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S.image f := by
    by_contra! h
    have q : S.image f = Finset.univ := Finset.eq_univ_of_forall h
    have v := Finset.card_image_le (s := S) (f := f)
    rw [q] at v
    simp [S] at v
  let g : I → I := fun i => if i = 19 then j else f i
  have miss (i : I) (hi : i ≠ 19) : f i ≠ j := by
    intro he
    exact hj (Finset.mem_image.mpr ⟨i,by simp [S,hi],he⟩)
  have inj : Function.Injective g := by
    intro i l he
    by_cases hi : i = 19
    · by_cases hl : l = 19
      · exact hi.trans hl.symm
      exact (miss l hl (by simpa [g,hi,hl] using he.symm)).elim
    by_cases hl : l = 19
    · exact (miss i hi (by simpa [g,hi,hl] using he)).elim
    have t : f i = f l := by simpa [g,hi,hl] using he
    apply distinct b
    rw [← e i hi,← e l hl,t]
  let σ := Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨σ,rot a (z j),?_⟩
  funext i
  change rot a (z (g i)) = _
  by_cases hi : i = 19
  · simp [g,replace,hi]
  simpa [g,replace,hi] using e i hi

def Normal (c z : Layout 24) (s : ℝ) := ∃ (a : ℝ) (σ : Equiv.Perm I) (w : P),
  (fun i => rot a (z (σ i))) = replace c w ∧ ∀ k, d (points c s k) w ≤ s

theorem classify {c z : Layout 24} {s : ℝ} (b : Box24 c)
    (hs : 60172/1000000 ≤ s ∧ s ≤ 60173/1000000) (cov : Covers c s)
    (rigid : Covers z s → ∃ (a : ℝ) (f : I → I), ∀ i, i ≠ 19 → rot a (z (f i)) = c i) :
    Covers z s ↔ Normal c z s := by
  constructor
  · intro h
    obtain ⟨a,f,e⟩ := rigid h
    obtain ⟨σ,w,t⟩ := completePerm b a f e
    have q := (reindex z s a σ).mp h
    rw [t] at q
    exact ⟨a,σ,w,t,(fiveBoxes b hs cov w).mp q⟩
  rintro ⟨a,σ,w,t,h⟩
  apply (reindex z s a σ).mpr
  rw [t]
  exact (fiveBoxes b hs cov w).mpr h

#print axioms classify
end
end DiskCover.Gap24

