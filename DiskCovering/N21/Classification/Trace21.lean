import DiskCovering.N21.Classification.Debt21
namespace DiskCover.TwentyOne
open Finset Plantri.FixedRim
variable {n : ℕ}
-- Once the rim is filled, record directed sides already occupied,
-- including the forbidden reversed rim. An open side is a missing reverse.
def pending (P : Finset (Pair n)) := P.image Prod.swap \ P
def vertices (P : Finset (Pair n)) := P.image Prod.fst ∪ P.image Prod.snd

inductive Closing (target : ℕ) : Finset (Pair n) → ℕ → Prop
  | done {P m} (closed : pending P = ∅) (size : target ≤ (vertices P).card) : Closing target P m
  | step {P m i j k} (job : (i,j) ∈ pending P)
      (a : i ≠ j) (b : j ≠ k) (c : k ≠ i)
      (rest : Closing target (P ∪ sides (i,j,k)) m) : Closing target P (m+1)

theorem early {P : Finset (Pair n)} {m target : ℕ} (t : Closing target P m) :
    (pending P).card + 4*(target-(vertices P).card) ≤ 3*m := by
  induction t with
  | done closed size =>
    rw [closed,card_empty,Nat.sub_eq_zero_of_le size]
    omega
  | @step P m i j k job a b c rest ih =>
    let S := sides (i,j,k)
    let Q := P ∪ S
    change (pending Q).card + 4*(target-(vertices Q).card) ≤ 3*m at ih
    have old : (j,i) ∈ P := by
      obtain ⟨e,h,r⟩ := mem_image.mp (mem_sdiff.mp job).1
      simpa using (show (i,j).swap ∈ P by rw [← r,Prod.swap_swap]; exact h)
    have u : i ∈ vertices P := mem_union_right _ (mem_image.mpr ⟨_,old,rfl⟩)
    have v : j ∈ vertices P := mem_union_left _ (mem_image.mpr ⟨_,old,rfl⟩)
    have sub : vertices Q ⊆ insert k (vertices P) := by
      intro x hx
      unfold Q vertices S sides at hx
      simp only [image_union,image_insert,image_singleton,mem_union,mem_insert,mem_singleton] at hx
      unfold vertices at *
      simp only [mem_union,mem_insert] at *
      grind only
    have keep (e : Pair n) (p : e ∈ pending P) (miss : e ∉ S) : e ∈ pending Q := by
      obtain ⟨x,y⟩ := mem_sdiff.mp p
      exact mem_sdiff.mpr ⟨image_mono Prod.swap (subset_union_left (s₂:=S)) x,
        fun h => (mem_union.mp h).elim y miss⟩
    by_cases h : k ∈ vertices P
    · rw [insert_eq_of_mem h] at sub
      have bound : pending P ⊆ pending Q ∪ S := by
        intro e he
        by_cases r : e ∈ S
        · exact mem_union_right _ r
        exact mem_union_left _ (keep e he r)
      have sc : S.card ≤ 3 := by
        unfold S sides
        exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      have step := (card_le_card bound).trans (card_union_le _ _)
      have := card_le_card sub
      omega
    have fresh (x y : Fin n) (e : (x,y) ∈ P) : x ≠ k ∧ y ≠ k := by
      constructor
      · rintro rfl; exact h (mem_union_left _ (mem_image.mpr ⟨_,e,rfl⟩))
      rintro rfl; exact h (mem_union_right _ (mem_image.mpr ⟨_,e,rfl⟩))
    have rev (x y : Fin n) (e : (x,y) ∈ pending P) : (y,x) ∈ P := by
      obtain ⟨f,p,r⟩ := mem_image.mp (mem_sdiff.mp e).1
      rw [show (y,x) = f by simpa using (congrArg Prod.swap r).symm]
      exact p
    let T := (pending P).erase (i,j)
    have subT : T ⊆ pending Q := by
      rintro ⟨x,y⟩ w
      obtain ⟨ne,p⟩ := mem_erase.mp w
      obtain ⟨ny,nx⟩ := fresh _ _ (rev x y p)
      apply keep _ p
      simp [S,sides,ne,nx,ny]
    have q : (k,j) ∈ pending Q := by
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(j,k),by simp [Q,S,sides],rfl⟩,?_⟩
      have np : (k,j) ∉ P := fun p => (fresh _ _ p).1 rfl
      simp [Q,S,sides,np,c,b.symm,a.symm]
    have r : (i,k) ∈ pending Q := by
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(k,i),by simp [Q,S,sides],rfl⟩,?_⟩
      have np : (i,k) ∉ P := fun p => (fresh _ _ p).2 rfl
      simp [Q,S,sides,np,c.symm,b.symm,a]
    have nk : (k,j) ∉ T := fun p => (fresh _ _ (rev _ _ (mem_of_mem_erase p))).2 rfl
    have ni : (i,k) ∉ T := fun p => (fresh _ _ (rev _ _ (mem_of_mem_erase p))).1 rfl
    have size := card_le_card (insert_subset q (insert_subset r subT))
    rw [card_insert_of_notMem (by simp [nk,c]),card_insert_of_notMem ni] at size
    have e : T.card+1 = (pending P).card := card_erase_add_one job
    have w := (card_le_card sub).trans (card_insert_le _ _)
    omega

#print axioms early
end DiskCover.TwentyOne
