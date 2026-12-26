import DiskCovering.N21.Classification.FrontierGeometry
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n : ℕ} {g : Mesh n} {A : Pack n} {R : List (Pair n)}
variable {σ : Equiv.Perm (Fin n)}

def relSide (σ : Equiv.Perm (Fin n)) (e : Pair n) := (σ e.1,σ e.2)

theorem sides_bound (ok : ∀ f ∈ A, seen g σ f) :
    (A.biUnion sides).image (relSide σ) ⊆ g.f.biUnion sides := by
  intro e h
  obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp h
  obtain ⟨x,m,t⟩ := mem_biUnion.mp he
  obtain ⟨y,k,q⟩ := ok _ m
  refine mem_biUnion.mpr ⟨y,k,?_⟩
  rw [q]
  exact (side_relabel σ _ _).mpr t

theorem outstanding (surf : Surface g) (boundary : g.b=R.toFinset)
    (h : embeds g R A) :
    (A.biUnion sides).card + (pending (occupied R A)).card ≤ 3*g.f.card := by
  obtain ⟨σ,rim,ok⟩ := h
  have inc : (A.biUnion sides ∪ pending (occupied R A)).image (relSide σ) ⊆
      g.f.biUnion sides := by
    rw [image_union]
    apply union_subset (sides_bound ok)
    intro e he
    obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp he
    obtain ⟨k,_,_,_,x,l,r⟩ := extend surf boundary p rim ok
    refine mem_biUnion.mpr ⟨x,l,?_⟩
    rw [r]
    exact mem_insert_self _ _
  have inj : Function.Injective (relSide σ) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [relSide] using h
  have dis : Disjoint (A.biUnion sides) (pending (occupied R A)) :=
    disjoint_left.mpr fun e a b => (mem_sdiff.mp b).2 (mem_union_left _ a)
  have k := card_le_card inc
  rw [card_image_of_injective _ inj,card_union_of_disjoint dis] at k
  apply k.trans
  rw [mul_comm]
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=g.f) (fun x _ => show (sides x).card ≤ 3 from by
    unfold sides
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (by simp))))

theorem over (surf : Surface g) (boundary : g.b=R.toFinset) (fuel : g.f.card ≤ 26)
    (full : 78 ≤ (A.biUnion sides).card) {e : Pair n} (job : e ∈ pending (occupied R A)) :
    ¬ embeds g R A := by
  intro h
  have k := outstanding surf boundary h
  have p := card_pos.mpr (show (pending (occupied R A)).Nonempty from ⟨_,job⟩)
  omega

#print axioms outstanding
#print axioms over
end DiskCover.Frontier
