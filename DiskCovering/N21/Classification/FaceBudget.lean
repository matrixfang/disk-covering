import DiskCovering.N21.Classification.Trace21
import DiskCovering.N21.Classification.Closed21
namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Finset
variable {n : ℕ} {R : List (Pair n)} {T A U : Pack n} {m : ℕ}

def occupied (R : List (Pair n)) (A : Pack n) :=
  A.biUnion sides ∪ R.toFinset.image Prod.swap

theorem liftSurface {g h : Mesh n} {σ} {allow}
    (d : Disk g) (iso : Relabel g h σ) (gen : h ∈ generate R allow) :
    Surface h := by
  obtain ⟨T,p,rfl⟩ := mem_image.mp gen
  have f := (fill_fits (empty_subset _) p).2
  refine ⟨unique_map iso d f.1,?_,?_,?_⟩
  · intro e he
    obtain ⟨x,a,b⟩ := f.2 e (List.mem_toFinset.mp he)
    exact mem_biUnion.mpr ⟨x,a,sides_mem.mpr b⟩
  · rintro ⟨i,j⟩ m
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨b,rfl⟩ := σ.surjective j
    obtain ⟨x,u,v⟩ := mem_biUnion.mp m
    have t := (has_map iso a b).mp ⟨x,u,sides_mem.mp v⟩
    constructor
    · intro q r
      obtain ⟨y,s,h⟩ := mem_biUnion.mp q
      exact ((good d).2 _ _ ((iso.1 _ _).mp r)).2 ((has_map iso b a).mp ⟨y,s,sides_mem.mp h⟩)
    intro q
    rcases paired d _ _ t with r|r
    · exact (q ((iso.1 _ _).mpr r)).elim
    obtain ⟨y,s,h⟩ := (has_map iso b a).mpr r
    exact mem_biUnion.mpr ⟨y,s,sides_mem.mpr h⟩
  rintro ⟨i,j,k⟩ h
  obtain ⟨_,a,b,c,_⟩ := mem_filter.mp (f.1 h)
  exact ⟨ne_of_lt a,c,(ne_of_lt b).symm⟩

theorem available (surf : Surface (mesh R T)) (sub : A ⊆ T)
    {e} (he : e ∈ pending (occupied R A)) :
    ∃ x ∈ T \ A, sideOf e x := by
  obtain ⟨s,t⟩ := mem_sdiff.mp he
  obtain ⟨p,h,rfl⟩ := mem_image.mp s
  have found : p.swap ∈ T.biUnion sides := by
    rcases mem_union.mp h with a|a
    · have b : p ∈ T.biUnion sides := biUnion_subset_biUnion_of_subset_left sides sub a
      exact (surf.2.2.1 p b).mpr fun m => t (mem_union_right _ (mem_image_of_mem _ m))
    obtain ⟨q,b,rfl⟩ := mem_image.mp a
    rw [Prod.swap_swap]
    exact surf.2.1 b
  obtain ⟨x,m,p⟩ := mem_biUnion.mp found
  exact ⟨x,mem_sdiff.mpr ⟨m,fun h => t (mem_union_left _ (mem_biUnion.mpr ⟨_,h,p⟩))⟩,
    sides_mem.mp p⟩

theorem terminal (surf : Surface (mesh R T)) (sub : A ⊆ T)
    (rim : R.toFinset ⊆ A.biUnion sides)
    (closed : pending (occupied R A) = ∅) : Surface (mesh R A) := by
  refine ⟨fun x a y b => surf.1 x (sub a) y (sub b),rim,?_,fun x h => surf.2.2.2 x (sub h)⟩
  intro e p
  have lift : A.biUnion sides ⊆ T.biUnion sides := biUnion_subset_biUnion_of_subset_left sides sub
  refine ⟨fun q => (surf.2.2.1 e (lift p)).mp (lift q),?_⟩
  intro h
  by_contra bad
  have k : e.swap ∈ pending (occupied R A) := by
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_union_left _ p),?_⟩
    intro m
    rcases mem_union.mp m with a|a
    · exact bad a
    obtain ⟨v,u,w⟩ := mem_image.mp a
    have eq : v = e := by simpa using congrArg Prod.swap w
    exact h (eq ▸ u)
  rw [closed] at k
  contradiction

theorem rotate_set {x : Face n} {i j : Fin n} (h : sideOf (i,j) x)
    (ne : x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1) :
    ∃ k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ sides x = sides (i,j,k) := by
  obtain ⟨a,b,c⟩ := x
  simp only [sideOf,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,ne.1,ne.2.1,ne.2.2,rfl⟩
  · refine ⟨_,ne.2.1,ne.2.2,ne.1,?_⟩
    ext e; simp only [sides,mem_insert,mem_singleton]; tauto
  refine ⟨_,ne.2.2,ne.1,ne.2.1,?_⟩
  ext e; simp only [sides,mem_insert,mem_singleton]; tauto

theorem toClosing {m : ℕ} {A : Pack n} (surf : Surface (mesh R T))
    (valid : ∀ B ⊆ T, enough R B = true) (sub : A ⊆ T)
    (rim : R.toFinset ⊆ A.biUnion sides) (fuel : T.card ≤ A.card+m) :
    Closing (R.toFinset.card+7) (occupied R A) m := by
  by_cases e : pending (occupied R A) = ∅
  · apply Closing.done e
    have h := valid A sub
    rw [enough,decide_eq_true_eq] at h
    apply (h (terminal surf sub rim e)).trans
    exact card_le_card ((image_mono Prod.fst (subset_union_left (s₂:=R.toFinset.image Prod.swap))).trans
      subset_union_left)
  obtain ⟨⟨i,j⟩,b⟩ := nonempty_iff_ne_empty.mpr e
  obtain ⟨x,u,p⟩ := available surf sub b
  obtain ⟨a,c⟩ := mem_sdiff.mp u
  obtain ⟨k,l,r,h,eq⟩ := rotate_set p (surf.2.2.2 x a)
  have fit := insert_subset a sub
  have sz := card_le_card fit
  rw [card_insert_of_notMem c] at sz
  cases m with
  | zero => omega
  | succ m =>
    apply Closing.step b l r h
    rw [show occupied R A ∪ sides (i,j,k) = occupied R (insert x A) by
      unfold occupied; rw [biUnion_insert,eq]; ac_rfl]
    exact toClosing surf valid fit (rim.trans (biUnion_subset_biUnion_of_subset_left sides (subset_insert _ _)))
      (by rw [card_insert_of_notMem c]; omega)
termination_by m

#print axioms liftSurface
#print axioms toClosing
end DiskCover.TwentyOne

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Finset
variable {n : ℕ} {R : List (Pair n)} {T A U : Pack n} {fuel : ℕ}

-- Integer dual weights may be scaled to represent rational prices.
theorem dual_jobs (surf : Surface (mesh R T)) (sub : A ⊆ T)
    (w : Pair n → ℕ) (c : ℕ)
    (cap : ∀ x ∈ T \ A, ∑ e ∈ sides x, w e ≤ c) :
    ∑ e ∈ pending (occupied R A), w e ≤ (T.card-A.card)*c := by
  have inc : pending (occupied R A) ⊆ (T \ A).biUnion sides := by
    intro e m
    obtain ⟨x,u,p⟩ := available surf sub m
    exact mem_biUnion.mpr ⟨x,u,sides_mem.mpr p⟩
  have dis : (↑(T \ A) : Set (Face n)).PairwiseDisjoint sides := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun e a b => ne (surf.1 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
      e (sides_mem.mp a) (sides_mem.mp b))
  apply (sum_le_sum_of_subset inc).trans
  rw [sum_biUnion dis]
  simpa [card_sdiff_of_subset sub] using sum_le_sum cap

def look (R : List (Pair n)) (U : Pack n) (keep : Pack n → Bool) (fuel : ℕ) (A : Pack n) :=
  let P := occupied R A
  decide ((R.toFinset ⊆ A.biUnion sides →
    (pending P).card + 4*(R.toFinset.card+7-(vertices P).card) ≤ 3*(fuel-A.card)) ∧
    ∀ e ∈ pending P, ∃ x ∈ U, sideOf e x ∧ keep (insert x A) = true)

theorem look_ok (surf : Surface (mesh R T)) (pool : T ⊆ U) (size : T.card ≤ fuel)
    (valid : ∀ B ⊆ T, enough R B = true) {keep : Pack n → Bool}
    (test : ∀ B ⊆ T, keep B = true) (sub : A ⊆ T) : look R U keep fuel A = true := by
  simp only [look,decide_eq_true_eq]
  constructor
  · intro rim
    exact early (toClosing surf valid sub rim (m:=fuel-A.card) (by omega))
  intro e m
  obtain ⟨x,u,p⟩ := available surf sub m
  have h := (mem_sdiff.mp u).1
  exact ⟨x,pool h,p,test _ (insert_subset h sub)⟩

#print axioms dual_jobs
#print axioms look_ok
end DiskCover.TwentyOne
