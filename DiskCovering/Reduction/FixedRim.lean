import DiskCovering.Reduction.PrunedOrigin

namespace DiskCover.Plantri.FixedRim
open Finset
variable {n : ℕ} {g : Mesh n}
abbrev Pair (n : ℕ) := Fin n × Fin n
def sideOf (e : Pair n) (x : Face n) : Prop :=
  e = (x.1,x.2.1) ∨ e = (x.2.1,x.2.2) ∨ e = (x.2.2,x.1)
instance (e : Pair n) (x : Face n) : Decidable (sideOf e x) := by unfold sideOf; infer_instance
def has (g : Mesh n) (i j : Fin n) := ∃ x ∈ g.f, sideOf (i,j) x

theorem ends {i j : Fin n} (d : Disk g) (p : has g i j) : i ∈ g.v ∧ j ∈ g.v := by
  obtain ⟨x,m,h⟩ := p
  have := (incidence d).2.1 _ m
  simp only [sideOf,Prod.mk.injEq] at h
  grind

theorem linked {i j : Fin n} (p : has g i j) : edge g i j ∧ edge g j i := by
  obtain ⟨x,m,h⟩ := p
  simp only [sideOf,Prod.mk.injEq] at h
  constructor <;> exact ⟨x,m,by simp; grind,by simp; grind⟩

def Good (g : Mesh n) := (∀ i, ¬ has g i i) ∧
  ∀ i j, (i,j) ∈ g.b → has g i j ∧ ¬ has g j i

theorem add {v : Finset (Fin n)} {b : Finset (Pair n)} {x : Face n}
    {i j : Fin n} : has ⟨v,b,insert x g.f⟩ i j ↔ sideOf (i,j) x ∨ has g i j := by
  simp [has]

theorem subdiv {i j k a u v : Fin n} (f : (i,j,k) ∈ g.f) :
    has (split g i j k a) u v ↔ has g u v ∨
      ((u = a ∧ (v = i ∨ v = j ∨ v = k)) ∨ (v = a ∧ (u = i ∨ u = j ∨ u = k))) := by
  simp only [has,split,exists_mem_insert,mem_erase]
  unfold sideOf
  simp only [Prod.mk.injEq]
  grind

theorem good (d : Disk g) : Good g := by
  induction d with
  | tri i j k ij jk ki =>
    simp only [Good,has,mem_insert,mem_singleton,Prod.mk.injEq,sideOf]
    grind
  | @ear g i j a d e new ih =>
    obtain ⟨mi,mj⟩ := (incidence d).2.2 _ e
    obtain ⟨diag,b⟩ := ih
    have ij : i ≠ j := by rintro rfl; exact diag i (b i i e).1
    have na (x) : ¬has g a x := fun p => new (ends d p).1
    have an (x) : ¬has g x a := fun p => new (ends d p).2
    unfold Good
    simp only [add,sideOf,Prod.mk.injEq,mem_insert,mem_erase]
    grind
  | @join g i j k d e f ne fresh ih =>
    obtain ⟨diag,b⟩ := ih
    have ij : i ≠ j := by rintro rfl; exact diag i (b i i e).1
    have jk : j ≠ k := by rintro rfl; exact diag j (b j j f).1
    have ik : ¬has g i k := fun p => fresh (linked p).1
    have ki : ¬has g k i := fun p => fresh (linked p).2
    unfold Good
    simp only [add,sideOf,Prod.mk.injEq,mem_insert,mem_erase]
    grind
  | @refineFace g i j k a d f new ih =>
    obtain ⟨mi,mj,mk⟩ := (incidence d).2.1 _ f
    obtain ⟨diag,b⟩ := ih
    have old := (incidence d).2.2
    unfold Good
    simp only [subdiv f]
    change _ ∧ ∀ x y, (x,y) ∈ g.b → _
    constructor
    · grind
    intro x y e
    have := old _ e
    grind

-- Each boundary obligation branches only over triangles still allowed on that
-- directed edge. A previously selected triangle may satisfy several obligations.
def fill (pool : Finset (Face n)) : List (Pair n) → Finset (Face n) → Finset (Finset (Face n))
  | [], picked => (pool \ picked).powerset.image (picked ∪ ·)
  | e :: es, picked =>
    if ∃ x ∈ picked, sideOf e x then fill pool es picked
    else (pool.filter (sideOf e)).biUnion fun x => fill pool es (insert x picked)

theorem fill_complete {pool target picked : Finset (Face n)} (es : List (Pair n))
    (sub : target ⊆ pool) (done : picked ⊆ target)
    (required : ∀ e ∈ es, ∃ x ∈ target, sideOf e x) : target ∈ fill pool es picked := by
  induction es generalizing picked with
  | nil =>
    exact mem_image.mpr ⟨target \ picked,mem_powerset.mpr (sdiff_subset_sdiff sub (Subset.refl _)),
      union_sdiff_of_subset done⟩
  | cons e es ih =>
    have tail := fun p : Finset (Face n) => fun u : p ⊆ target =>
      ih u (fun a m => required a (List.mem_cons_of_mem _ m))
    rw [fill]
    split
    · exact tail _ done
    obtain ⟨x,m,h⟩ := required e (by simp)
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨sub m,h⟩,tail _ (insert_subset m done)⟩

def pool (allow : Fin n → Fin n → Bool) : Finset (Face n) :=
  univ.filter fun (i,j,k) => i < j ∧ i < k ∧ j ≠ k ∧
    allow i j = true ∧ allow j k = true ∧ allow k i = true

def generate (rim : List (Pair n)) (allow : Fin n → Fin n → Bool) : Finset (Mesh n) :=
  (fill (pool allow) rim ∅).image fun f => ⟨univ,rim.toFinset,f⟩

def rotate (σ : Equiv.Perm (Fin n)) (x : Face n) : Face n :=
  let i := σ x.1
  let j := σ x.2.1
  let k := σ x.2.2
  if i < j ∧ i < k then (i,j,k) else if j < k then (j,k,i) else (k,i,j)

theorem rotates (σ : Equiv.Perm (Fin n)) (x : Face n) : MapsFace σ x (rotate σ x) := by
  simp only [rotate,MapsFace]
  split_ifs <;> simp

theorem generated {rim : List (Pair n)} {allow : Fin n → Fin n → Bool}
    (d : Disk g) (σ : Equiv.Perm (Fin n))
    (b : ∀ i j, (σ i,σ j) ∈ rim ↔ (i,j) ∈ g.b)
    (ok : ∀ i j, has g i j → allow (σ i) (σ j) = true) :
    ∃ h ∈ generate rim allow, Relabel g h σ := by
  let T := g.f.image (rotate σ)
  have sub : T ⊆ pool allow := by
    intro x m
    obtain ⟨⟨i,j,k⟩,p,rfl⟩ := mem_image.mp m
    have a : has g i j := ⟨_,p,.inl rfl⟩
    have c : has g j k := ⟨_,p,.inr (.inl rfl)⟩
    have e : has g k i := ⟨_,p,.inr (.inr rfl)⟩
    have ne (u v) (h : has g u v) : σ u ≠ σ v :=
      σ.injective.ne (by rintro rfl; exact (good d).1 _ h)
    have u := ne _ _ a
    have v := ne _ _ c
    have w := ne _ _ e
    have h := ok _ _ a
    have l := ok _ _ c
    have r := ok _ _ e
    simp only [pool,mem_filter,mem_univ,true_and,rotate]
    split_ifs <;> grind
  have req : ∀ e ∈ rim, ∃ x ∈ T, sideOf e x := by
    rintro ⟨i,j⟩ m
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨c,rfl⟩ := σ.surjective j
    obtain ⟨x,p,h⟩ := ((good d).2 _ _ ((b a c).mp m)).1
    refine ⟨_,mem_image_of_mem _ p,?_⟩
    have q := rotates σ x
    simp only [sideOf,MapsFace,Prod.mk.injEq] at *
    grind
  refine ⟨_,mem_image_of_mem _ (fill_complete rim sub (empty_subset _) req),?_,?_,?_⟩
  · simpa using b
  · intro x m
    obtain ⟨y,p,rfl⟩ := mem_image.mp m
    exact ⟨y,p,rotates _ _⟩
  exact fun x m => ⟨_,mem_image_of_mem _ m,rotates _ _⟩

-- Extend an ordered prefix of distinct labels to a permutation.
theorem number (u : ℕ → Fin n) (l : ℕ) (size : l ≤ n)
    (inj : ∀ i < l, ∀ j < l, u i = u j → i = j) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, i < l → (σ (u i)).val = i := by
  induction l with
  | zero => exact ⟨Equiv.refl _,by omega⟩
  | succ l ih =>
    obtain ⟨σ,h⟩ := ih (by omega) (fun i a j b => inj i (by omega) j (by omega))
    let k : Fin n := ⟨l,size⟩
    refine ⟨σ.trans (Equiv.swap (σ (u l)) k),?_⟩
    intro i hi
    change (Equiv.swap (σ (u l)) k (σ (u i))).val = i
    by_cases e : i = l
    · subst i; rw [Equiv.swap_apply_left]
    have p := h i (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne (fun q => e (inj i hi l (by omega) q)))
      (fun q => e (p.symm.trans (congrArg Fin.val q)))]
    exact p


-- Standard cyclic boundary on the first l labels. The last edge closes to 0.
def cycle (n l : ℕ) : List (Pair n) :=
  (List.range l).filterMap fun i =>
    if h : i < n then some (⟨i,h⟩, if k : i+1 < l ∧ i+1 < n then ⟨i+1,k.2⟩ else ⟨0,by omega⟩)
    else none

theorem normalize {u : ℕ → Fin n} {l : ℕ} (size : l ≤ n) (close : u l = u 0)
    (inj : ∀ i < l, ∀ j < l, u i = u j → i = j)
    (edges : ∀ x, x ∈ g.b ↔ ∃ i < l, x = (u i,u (i+1))) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, i < l → (σ (u i)).val = i) ∧
      ∀ i j, (σ i,σ j) ∈ cycle n l ↔ (i,j) ∈ g.b := by
  obtain ⟨σ,seq⟩ := number u l size inj
  refine ⟨σ,seq,?_⟩
  have next (k : ℕ) (hk : k < l) :
      (σ (u (k+1))).val = if k+1 < l then k+1 else 0 := by
    split
    · exact seq _ (by omega)
    rw [show k+1 = l by omega,close,seq 0 (by omega)]
  intro i j
  rw [cycle,List.mem_filterMap,edges]
  constructor
  · rintro ⟨k,m,e⟩
    have h := List.mem_range.mp m
    have kn : k < n := by omega
    rw [dite_eq_left kn,Option.some.injEq,Prod.mk.injEq] at e
    refine ⟨k,h,Prod.ext (σ.injective (Fin.ext ?_)) (σ.injective (Fin.ext ?_))⟩
    · rw [← e.1,seq _ h]
    rw [← e.2,next k h]
    split_ifs <;> first | rfl | omega
  · rintro ⟨k,h,e⟩
    cases e
    refine ⟨k,List.mem_range.mpr h,?_⟩
    rw [dite_eq_left (show k < n by omega),Option.some.injEq,Prod.mk.injEq]
    refine ⟨Fin.ext (seq k h).symm,Fin.ext ?_⟩
    rw [next k h]
    split_ifs <;> first | rfl | omega

-- Completeness for a fixed boundary length, independently of input labels.
theorem fixed_complete {u : ℕ → Fin n} {l : ℕ} {allow : Fin n → Fin n → Bool}
    (d : Disk g) (size : l ≤ n) (close : u l = u 0)
    (inj : ∀ i < l, ∀ j < l, u i = u j → i = j)
    (edges : ∀ x, x ∈ g.b ↔ ∃ i < l, x = (u i,u (i+1)))
    (safe : ∀ σ : Equiv.Perm (Fin n), (∀ i, i < l → (σ (u i)).val = i) →
      ∀ i j, has g i j → allow (σ i) (σ j) = true) :
    ∃ h ∈ generate (cycle n l) allow, Same g h := by
  obtain ⟨σ,seq,b⟩ := normalize size close inj edges
  obtain ⟨h,m,e⟩ := generated d σ b (safe σ seq)
  exact ⟨h,m,σ,.inl e⟩

#print axioms generated
#print axioms fixed_complete
end DiskCover.Plantri.FixedRim
