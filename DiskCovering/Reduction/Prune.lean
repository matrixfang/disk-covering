import DiskCovering.Combinatorics.Enumerate

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {g h k : Mesh n} {σ τ : Equiv.Perm (Fin n)}

theorem Relabel.refl (g : Mesh n) : Relabel g g (Equiv.refl _) :=
  ⟨fun _ _ => Iff.rfl,fun x m => ⟨x,m,.inl rfl⟩,fun x m => ⟨x,m,.inl rfl⟩⟩

theorem MapsFace.trans {x y z : Face n} (a : MapsFace σ x y) (b : MapsFace τ y z) :
    MapsFace (σ.trans τ) x z := by
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem Relabel.trans (a : Relabel g h σ) (b : Relabel h k τ) :
    Relabel g k (σ.trans τ) := by
  refine ⟨fun i j => (b.1 _ _).trans (a.1 i j),?_,?_⟩
  · intro z m
    obtain ⟨y,p,q⟩ := b.2.1 z m
    obtain ⟨x,r,s⟩ := a.2.1 y p
    exact ⟨x,r,s.trans q⟩
  · intro x m
    obtain ⟨y,p,q⟩ := a.2.2 x m
    obtain ⟨z,r,s⟩ := b.2.2 y p
    exact ⟨z,r,q.trans s⟩

@[simp] theorem twice (g : Mesh n) : mirror (mirror g) = g := by
  simp [mirror,image_image,Function.comp_def]

theorem Relabel.flip (a : Relabel g h σ) : Relabel (mirror g) (mirror h) σ := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    simp [mirror,a.1]
  · intro z m
    obtain ⟨y,p,rfl⟩ := mem_image.mp m
    obtain ⟨x,r,s⟩ := a.2.1 y p
    refine ⟨_,mem_image_of_mem _ r,?_⟩
    rcases s with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  · intro z m
    obtain ⟨y,p,rfl⟩ := mem_image.mp m
    obtain ⟨x,r,s⟩ := a.2.2 y p
    refine ⟨_,mem_image_of_mem _ r,?_⟩
    rcases s with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)

def Same (g h : Mesh n) := ∃ σ, Relabel g h σ ∨ Relabel g (mirror h) σ
instance (g h : Mesh n) : Decidable (Same g h) := by unfold Same; infer_instance

theorem Same.trans (a : Same g h) (b : Same h k) : Same g k := by
  obtain ⟨s,u|u⟩ := a <;> obtain ⟨t,v|v⟩ := b
  · exact ⟨_,.inl (u.trans v)⟩
  · exact ⟨_,.inr (u.trans v)⟩
  · exact ⟨_,.inr (u.trans v.flip)⟩
  · exact ⟨_,.inl (u.trans (by simpa using v.flip : Relabel (mirror h) k t))⟩

def prune : List (Mesh n) → List (Mesh n)
  | [] => []
  | g :: gs =>
    let tail := prune gs
    if ∃ h ∈ tail, Same g h then tail else g :: tail

theorem prune_spec (gs : List (Mesh n)) :
    (prune gs).Sublist gs ∧ (prune gs).Pairwise (fun g h => ¬ Same g h) ∧
    ∀ g ∈ gs, ∃ h ∈ prune gs, Same g h := by
  induction gs with
  | nil => simp [prune]
  | cons g gs ih =>
    obtain ⟨sub,pair,all⟩ := ih
    rw [prune]
    split
    · rename_i found
      exact ⟨sub.cons _,pair,fun x m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ found) (all x)⟩
    · rename_i no
      refine ⟨sub.cons_cons _,List.pairwise_cons.mpr ⟨fun h m e => no ⟨h,m,e⟩,pair⟩,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self,_,.inl (.refl _)⟩
      obtain ⟨h,m,e⟩ := all x m
      exact ⟨h,List.mem_cons_of_mem _ m,e⟩

theorem prune_iff (gs : List (Mesh n)) :
    CompleteUpToMirror (prune gs).toFinset ↔ CompleteUpToMirror gs.toFinset := by
  obtain ⟨sub,_,all⟩ := prune_spec gs
  constructor
  · intro ok g disk full
    obtain ⟨h,m,e⟩ := ok g disk full
    exact ⟨h,List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp m)),e⟩
  · intro ok g disk full
    obtain ⟨h,m,e⟩ := ok g disk full
    obtain ⟨k,p,q⟩ := all h (List.mem_toFinset.mp m)
    exact ⟨k,List.mem_toFinset.mpr p,Same.trans e q⟩

#print axioms prune_spec
#print axioms prune_iff
end DiskCover.Plantri
