import DiskCovering.N11.Classification.Grid
import DiskCovering.Reduction.Collapse
namespace DiskCover.Plantri.FixedRim
open Finset
variable {n : ℕ} {g h : Mesh n}

def UniqueSides (T : Pack n) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ e, sideOf e x → sideOf e y → x=y

theorem unique_add {T : Pack n} {x : Face n} (u : UniqueSides T)
    (a : ∀ e, sideOf e x → ∀ y ∈ T, ¬ sideOf e y) :
    UniqueSides (insert x T) := by
  unfold UniqueSides at *
  simp only [mem_insert]
  grind

set_option maxHeartbeats 4000000
theorem unique_sides (d : Disk g) : UniqueSides g.f := by
  induction d with
  | tri => simp [UniqueSides]
  | @ear g i j a d e new ih =>
    apply unique_add ih
    intro r hr y hy q
    have z : has g r.1 r.2 := ⟨y,hy,q⟩
    have := ends d z
    have := ((good d).2 _ _ e).2
    rcases hr with rfl|rfl|rfl <;> simp at * <;> grind
  | @join g i j k d e f ne fresh ih =>
    apply unique_add ih
    intro r hr y hy q
    have z : has g r.1 r.2 := ⟨y,hy,q⟩
    have a := ((good d).2 _ _ e).2
    have b := ((good d).2 _ _ f).2
    have c := (linked z).1
    rcases hr with rfl|rfl|rfl <;> simp at * <;> grind
  | @refineFace g i j k a d f new ih =>
    have no (y) (m : y ∈ g.f.erase (i,j,k)) (r) (q : sideOf r y) :
        r.1 ≠ a ∧ r.2 ≠ a ∧ ¬sideOf r (i,j,k) := by
      obtain ⟨v,p⟩ := mem_erase.mp m
      have w := ends d (i:=r.1) (j:=r.2) ⟨y,p,q⟩
      exact ⟨fun e => new (e ▸ w.1),fun e => new (e ▸ w.2),fun h => v (ih y p _ f r q h)⟩
    have ij := (good d).1 i
    have jk := (good d).1 j
    have ki := (good d).1 k
    have ab : i ≠ j := by rintro rfl; exact ij ⟨_,f,.inl rfl⟩
    have bc : j ≠ k := by rintro rfl; exact jk ⟨_,f,.inr (.inl rfl)⟩
    have ca : k ≠ i := by rintro rfl; exact ki ⟨_,f,.inr (.inr rfl)⟩
    obtain ⟨mi,mj,mk0⟩ := (incidence d).2.1 _ f
    have prev : UniqueSides (g.f.erase (i,j,k)) :=
      fun x hx y hy => ih x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

    unfold split
    apply unique_add
    · apply unique_add
      · apply unique_add prev
        intro r h y m q
        have := no y m r q
        simp only [sideOf] at this h
        grind
      intro r h y m q
      rcases mem_insert.mp m with rfl|m
      · simp only [sideOf] at q h; grind
      have := no y m r q
      simp only [sideOf] at this h
      grind
    intro r h y m q
    simp only [mem_insert] at m
    rcases m with rfl|rfl|m
    · simp only [sideOf] at q h; grind
    · simp only [sideOf] at q h; grind
    have := no y m r q
    simp only [sideOf] at this h
    grind

theorem unique_map {σ} (e : Relabel g h σ) (d : Disk g) {allow}
    (sub : h.f ⊆ pool allow) : UniqueSides h.f := by
  intro x mx y my r a b
  obtain ⟨⟨i,j,k⟩,m,p⟩ := e.2.1 x mx
  obtain ⟨⟨l,u,v⟩,w,q⟩ := e.2.1 y my
  obtain ⟨s,hs⟩ := σ.surjective r.1
  obtain ⟨t,ht⟩ := σ.surjective r.2
  have z : r = (σ s,σ t) := by rw [hs,ht]
  have back {x y} (p : MapsFace σ x y) (a : sideOf r y) : sideOf (s,t) x := by
    rw [z] at a
    obtain ⟨i,j,k⟩ := x
    rcases p with rfl|rfl|rfl <;> simp [sideOf] at a ⊢ <;> tauto
  have eq := unique_sides d _ m _ w _ (back p a) (back q b)
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl⟩
  have u := sub mx
  have v := sub my
  simp only [pool,mem_filter,MapsFace] at p q u v
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;> simp at * <;> grind

#print axioms unique_map
end DiskCover.Plantri.FixedRim
