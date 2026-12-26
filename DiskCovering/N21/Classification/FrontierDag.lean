import DiskCovering.N21.Classification.FaceBudget
import DiskCovering.N21.Classification.ProofDag

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne ProofDag
variable {n : ℕ} {g : Mesh n} {R : List (Pair n)} {A : Pack n}

def rename (σ : Equiv.Perm (Fin n)) (x : Face n) : Face n :=
  (σ x.1,σ x.2.1,σ x.2.2)

def seen (g : Mesh n) (σ : Equiv.Perm (Fin n)) (x : Face n) :=
  ∃ y ∈ g.f, sides y = sides (rename σ x)

def embeds (g : Mesh n) (R : List (Pair n)) (A : Pack n) :=
  ∃ σ : Equiv.Perm (Fin n), (∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) ∧ ∀ x ∈ A, seen g σ x

def used (R : List (Pair n)) (A : Pack n) := vertices (occupied R A)

variable {σ : Equiv.Perm (Fin n)} {i j : Fin n}
theorem fixed {x y : Fin n} (hx : x ∉ used R A) (hy : y ∉ used R A)
    {a b} (e : (a,b) ∈ occupied R A) :
    Equiv.swap x y a = a ∧ Equiv.swap x y b = b := by
  have ha : a ∈ used R A := mem_union_left _ (mem_image.mpr ⟨_,e,rfl⟩)
  have hb : b ∈ used R A := mem_union_right _ (mem_image.mpr ⟨_,e,rfl⟩)
  exact ⟨Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction),
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)⟩

theorem fresh {x y : Fin n} (hx : x ∉ used R A) (hy : y ∉ used R A)
    (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) (ok : ∀ f ∈ A, seen g σ f)
    (p : (j,i) ∈ occupied R A) (t : seen g σ (i,j,x)) :
    embeds g R (insert (i,j,y) A) := by
  refine ⟨(Equiv.swap x y).trans σ,?_,?_⟩
  · rintro ⟨a,b⟩ m
    have q := fixed hx hy (a:=b) (b:=a)
      (mem_union_right _ (mem_image.mpr ⟨(a,b),List.mem_toFinset.mpr m,rfl⟩))
    simpa only [Equiv.trans_apply,q.1,q.2] using
      (show σ a=a ∧ σ b=b from rim _ m)
  intro f m
  rcases mem_insert.mp m with rfl|m
  · have q := fixed hx hy p
    simpa only [seen,rename,Equiv.trans_apply,q.1,q.2,Equiv.swap_apply_right] using t
  obtain ⟨a,b,c⟩ := f
  have side {e} (k : e ∈ sides (a,b,c)) : e ∈ occupied R A :=
    mem_union_left _ (mem_biUnion.mpr ⟨_,m,k⟩)
  have q := fixed hx hy (a:=a) (b:=b) (side (by simp [sides]))
  have r := fixed hx hy (a:=b) (b:=c) (side (by simp [sides]))
  simpa only [seen,rename,Equiv.trans_apply,q.1,q.2,r.2] using ok _ m

theorem extend (surf : Surface g) (boundary : g.b=R.toFinset)
    (job : (i,j) ∈ pending (occupied R A))
    (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) (ok : ∀ f ∈ A, seen g σ f) :
    ∃ k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ seen g σ (i,j,k) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp job
  have p : (j,i) ∈ occupied R A := by
    obtain ⟨⟨v,w⟩,h,e⟩ := mem_image.mp a
    simp at e
    exact e.1 ▸ e.2 ▸ h
  have target : (σ i,σ j) ∈ g.f.biUnion sides := by
    rcases mem_union.mp p with h|h
    · obtain ⟨f,m,k⟩ := mem_biUnion.mp h
      obtain ⟨y,t,l⟩ := ok _ m
      have back : (σ j,σ i) ∈ g.f.biUnion sides := by
        refine mem_biUnion.mpr ⟨y,t,?_⟩
        rw [l,sides_mem]
        rw [sides_mem] at k
        obtain ⟨d1,d2,d3⟩ := f
        simpa [sideOf,rename] using k
      apply (surf.2.2.1 _ back).mpr
      intro bad
      rw [boundary] at bad
      obtain ⟨x,y⟩ := rim _ (List.mem_toFinset.mp bad)
      have ej : σ j=j := σ.injective x
      have ei : σ i=i := σ.injective y
      rw [ej,ei] at bad
      exact b (mem_union_right _ (mem_image.mpr ⟨(j,i),bad,rfl⟩))
    obtain ⟨⟨v,w⟩,m,e⟩ := mem_image.mp h
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨x,y⟩ := rim _ (List.mem_toFinset.mp m)
    simp only at x y
    rw [x,y]
    exact surf.2.1 (boundary.symm ▸ m)
  obtain ⟨x,m,h⟩ := mem_biUnion.mp target
  obtain ⟨k,ij,jk,ki,q⟩ := rotate_set (sides_mem.mp h) (surf.2.2.2 _ m)
  obtain ⟨v,rfl⟩ := σ.surjective k
  exact ⟨v,fun e => ij (congrArg σ e),fun e => jk (congrArg σ e),
    fun e => ki (congrArg σ e),x,m,q⟩

-- A selected job can depend on the state. Only one previously unseen
-- label must be tried, regardless of how many slots are still available.
def choices (R : List (Pair n)) (A : Pack n) (i j : Fin n) (fresh : Option (Fin n))
    (keep : Pack n → Bool) (ys : List (Pack n)) :=
  decide ((i,j) ∈ pending (occupied R A) ∧
    (∀ k : Fin n, k ∉ used R A → ∃ v, fresh = some v ∧ v ∉ used R A) ∧
    ∀ k : Fin n, (k ∈ used R A ∨ fresh = some k) → j ≠ k → k ≠ i →
      keep (insert (i,j,k) A) = true → insert (i,j,k) A ∈ ys)

def rules (surf : Surface g) (boundary : g.b=R.toFinset)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true) :
    Rule (Pack n) (Pair n × Option (Fin n)) (embeds g R) where
  check := fun A c ys => choices R A c.1.1 c.1.2 c.2 keep ys
  sound := by
    rintro A ⟨⟨i,j⟩,opt⟩ ys ok ⟨σ,rim,h⟩
    change choices R A i j opt keep ys = true at ok
    rw [choices,decide_eq_true_eq] at ok
    obtain ⟨p,t,b⟩ := ok
    obtain ⟨k,_,jk,ki,x⟩ := extend surf boundary p rim h
    have e : (j,i) ∈ occupied R A := by
      obtain ⟨⟨a,c⟩,m,r⟩ := mem_image.mp (mem_sdiff.mp p).1
      simp at r
      exact r.1 ▸ r.2 ▸ m
    by_cases q : k ∈ used R A
    · have a : embeds g R (insert (i,j,k) A) := by
        refine ⟨σ,rim,?_⟩
        intro f m
        rcases mem_insert.mp m with rfl|m
        · exact x
        exact h _ m
      exact ⟨_,b k (.inl q) jk ki (valid _ a),a⟩
    obtain ⟨v,l,w⟩ := t _ q
    have a := fresh q w rim h e x
    have jv : j ≠ v := by
      rintro rfl
      exact w (mem_union_left _ (mem_image.mpr ⟨_,e,rfl⟩))
    have vi : v ≠ i := by
      rintro rfl
      exact w (mem_union_right _ (mem_image.mpr ⟨_,e,rfl⟩))
    exact ⟨_,b v (.inr l) jv vi (valid _ a),a⟩

theorem eliminate (surf : Surface g) (boundary : g.b=R.toFinset)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true)
    {ns : List (Node (Pack n) (Pair n × Option (Fin n)))} {xs}
    (h : run (rules surf boundary keep valid) [] ns = some (∅::xs)) : False := by
  apply root _ h
  exact ⟨Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

#print axioms fresh
#print axioms extend
#print axioms eliminate
end DiskCover.Frontier
