import DiskCovering.Reduction.Improvement

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {g h : Mesh n}

-- The boundary is transported bijectively. Interior labels may copy
-- coordinates, even when the resulting layouts have distinct graph types.
def Copies (g h : Mesh n) (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) : Prop :=
  h.b = g.b.image (fun e => (σ e.1,σ e.2)) ∧
  (∀ e ∈ g.b, f (σ e.1) = e.1) ∧
  ∀ x ∈ h.f, ∃ y ∈ g.f, ∀ i ∈ [x.1,x.2.1,x.2.2], f i ∈ [y.1,y.2.1,y.2.2]

instance (g h : Mesh n) (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) :
    Decidable (Copies g h σ f) := by unfold Copies; infer_instance

theorem Copies.dominates {σ f} (e : Copies g h σ f) : Dominates h g := by
  rintro z s ⟨⟨l,m,u,θ,cl,lap,inj,b,arcs⟩,w⟩
  refine ⟨z ∘ f,s,le_rfl,⟨l,m,σ ∘ u,θ,congrArg σ cl,lap,
    fun i hi j hj q => inj i hi j hj (σ.injective q),?_,?_⟩,?_⟩
  · intro x
    rw [e.1,mem_image]
    constructor
    · rintro ⟨y,v,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (b _).mp v
      exact ⟨i,hi,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨_,(b _).mpr ⟨i,hi,rfl⟩,rfl⟩
  · intro i hi
    have eq : f (σ (u i)) = u i := e.2.1 _ ((b _).mpr ⟨i,hi,rfl⟩)
    simpa only [Function.comp_apply,eq] using arcs i hi
  intro x hx
  obtain ⟨y,m,p⟩ := e.2.2 _ hx
  obtain ⟨q,hq,a,b,c⟩ := w y m
  have hit (i) (hi : i ∈ [x.1,x.2.1,x.2.2]) : d q ((z ∘ f) i) ≤ s := by
    have k := p i hi
    simp at k
    simp only [Function.comp_apply]
    rcases k with r|r|r
    · rwa [r]
    · rwa [r]
    rwa [r]
  exact ⟨q,hq,hit _ (by simp),hit _ (by simp),hit _ (by simp)⟩

#print axioms Copies.dominates
end DiskCover.Plantri
