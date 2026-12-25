import DiskCovering.Reduction.PrunedGenerate

namespace DiskCover.Plantri.FixedRim
open Finset
variable {n : ℕ} {g h : Mesh n}

theorem paired (d : Disk g) :
    ∀ i j, has g i j → (i,j) ∈ g.b ∨ has g j i := by
  induction d with
  | tri i j k _ _ _ =>
    simp only [has,mem_singleton,mem_insert,sideOf,Prod.mk.injEq]
    grind
  | @ear g i j a d e _ ih =>
    have old := ((good d).2 _ _ e).1
    simp only [add,sideOf,mem_insert,mem_erase,Prod.mk.injEq]
    grind
  | @join g i j k d e f _ _ ih =>
    have u := ((good d).2 _ _ e).1
    have v := ((good d).2 _ _ f).1
    simp only [add,sideOf,mem_insert,mem_erase,Prod.mk.injEq]
    grind
  | @refineFace g i j k a d f new ih =>
    simp only [subdiv f]
    change ∀ x y, _ → (x,y) ∈ g.b ∨ _
    grind

theorem face_budget (d : Disk g) : g.f.card + g.b.card + 2 ≤ 2*g.v.card := by
  induction d with
  | tri i j k ij jk ki =>
    simp [ij,jk,ki,Ne.symm ij,Ne.symm ki]
  | @ear g i j a _ e new ih =>
    have := card_insert_le (j,i,a) g.f
    have := card_insert_le (i,a) (insert (a,j) (g.b.erase (i,j)))
    have := card_insert_le (a,j) (g.b.erase (i,j))
    have := card_erase_add_one e
    simp only [card_insert_of_notMem new]
    omega
  | @join g i j k _ e f ne _ ih =>
    have diff : (j,k) ≠ (i,j) := fun eq =>
      ne ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq).symm)
    have := card_erase_add_one e
    have := card_erase_add_one (mem_erase.mpr ⟨diff,f⟩ : (j,k) ∈ g.b.erase (i,j))
    have := card_insert_le (i,k) ((g.b.erase (i,j)).erase (j,k))
    have := card_insert_le (k,j,i) g.f
    dsimp
    omega
  | @refineFace g i j k a _ f new ih =>
    have := card_erase_add_one f
    have := card_insert_le (k,i,a) (g.f.erase (i,j,k))
    have := card_insert_le (j,k,a) (insert (k,i,a) (g.f.erase (i,j,k)))
    have := card_insert_le (i,j,a) (insert (j,k,a) (insert (k,i,a) (g.f.erase (i,j,k))))
    simp only [split,card_insert_of_notMem new]
    omega

theorem has_map {σ} (e : Relabel g h σ) (i j) : has h (σ i) (σ j) ↔ has g i j := by
  constructor
  · rintro ⟨x,m,p⟩
    obtain ⟨y,u,q⟩ := e.2.1 x m
    refine ⟨y,u,?_⟩
    rcases y with ⟨a,b,c⟩
    rcases q with rfl|rfl|rfl <;> simp [sideOf] at p ⊢ <;> tauto
  rintro ⟨x,m,p⟩
  obtain ⟨y,u,q⟩ := e.2.2 x m
  refine ⟨y,u,?_⟩
  rcases x with ⟨a,b,c⟩
  rcases q with rfl|rfl|rfl <;> simp [sideOf] at p ⊢ <;> tauto

theorem face_le {σ} (e : Relabel g h σ) {allow} (sub : h.f ⊆ pool allow) :
    h.f.card ≤ g.f.card := by
  apply le_trans _ (card_image_le (s := g.f) (f := rotate σ))
  apply card_le_card
  intro x m
  obtain ⟨⟨i,j,k⟩,p,q⟩ := e.2.1 _ m
  refine mem_image.mpr ⟨_,p,?_⟩
  have a := sub m
  rcases q with rfl|rfl|rfl <;> simp only [pool,mem_filter,rotate] at a ⊢ <;> split_ifs <;> grind

def reverseJobs (R : List (Pair n)) (x : Face n) : List (Pair n) :=
  ([(x.1,x.2.1),(x.2.1,x.2.2),(x.2.2,x.1)].filter fun e => e ∉ R).map Prod.swap

def jobs (R : List (Pair n)) (xs : List (Face n)) :=
  R ++ xs.flatMap (reverseJobs R)

def missing (R : List (Pair n)) (xs : List (Face n)) :=
  (jobs R xs).find? fun e => decide (¬ ∃ x ∈ xs, sideOf e x)

def grow (R : List (Pair n)) (U : Pack n) (keep : Pack n → Bool) :
    ℕ → List (Face n) → Finset (Pack n)
  | fuel, xs =>
    if keep xs.toFinset then
      match missing R xs with
      | none => {xs.toFinset}
      | some e => match fuel with
        | 0 => ∅
        | m+1 => (U.filter (sideOf e)).biUnion fun x => grow R U keep m (x::xs)
    else ∅
termination_by fuel _ => fuel

theorem grow_hit {R : List (Pair n)} {U T : Pack n} {keep : Pack n → Bool}
    (f : Fits R U T) (back : ∀ x ∈ T, ∀ e ∈ reverseJobs R x, ∃ y ∈ T, sideOf e y)
    (test : ∀ A ⊆ T, keep A = true) {fuel : ℕ} {xs : List (Face n)}
    (sub : xs.toFinset ⊆ T) (budget : T.card ≤ xs.toFinset.card + fuel) :
    ∃ A ∈ grow R U keep fuel xs, A ⊆ T := by
  have step {e} (p : missing R xs = some e) : ∃ x ∈ T, sideOf e x ∧ x ∉ xs.toFinset := by
    have need : e ∈ jobs R xs := List.mem_of_find?_eq_some p
    have chk := List.find?_some (show (jobs R xs).find? (fun u => decide (¬ ∃ x ∈ xs, sideOf u x)) = some e from p)
    have no : ¬ ∃ x ∈ xs, sideOf e x := of_decide_eq_true chk
    obtain ⟨x,m,q⟩ : ∃ x ∈ T, sideOf e x := by
      rcases List.mem_append.mp need with v|v
      · exact f.2 e v
      obtain ⟨x,m,q⟩ := List.mem_flatMap.mp v
      exact back _ (sub (List.mem_toFinset.mpr m)) _ q
    exact ⟨x,m,q,fun h => no ⟨x,List.mem_toFinset.mp h,q⟩⟩
  rw [grow,ite_eq_left (test _ sub)]
  cases p : missing R xs with
  | none => exact ⟨_,mem_singleton_self _,sub⟩
  | some e =>
    obtain ⟨x,m,q,h⟩ := step p
    have a := insert_subset m sub
    have b := card_le_card a
    rw [card_insert_of_notMem h] at b
    cases fuel with
    | zero => omega
    | succ l =>
      obtain ⟨A,r,v⟩ := grow_hit f back test (fuel := l) (xs := x::xs)
        (by rw [List.toFinset_cons]; exact a)
        (by rw [List.toFinset_cons,card_insert_of_notMem h]; omega)
      exact ⟨A,mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨f.1 m,q⟩,r⟩,v⟩
termination_by fuel

def compact (R : List (Pair n)) (allow : Fin n → Fin n → Bool)
    (keep : Pack n → Bool) (fuel : ℕ) :=
  (grow R (pool allow) keep fuel []).image (mesh R)

theorem compact_hit {R : List (Pair n)} {allow : Fin n → Fin n → Bool}
    {keep : Pack n → Bool} {fuel : ℕ} {σ} (d : Disk g) (e : Relabel g h σ)
    (m : h ∈ generate R allow) (b : 2*n ≤ fuel + g.b.card + 2)
    (test : ∀ A ⊆ h.f, keep A = true) :
    ∃ y ∈ compact R allow keep fuel, Dominates y g := by
  obtain ⟨T,p,rfl⟩ := mem_image.mp m
  have f := (fill_fits (empty_subset _) p).2
  have back : ∀ x ∈ T, ∀ r ∈ reverseJobs R x, ∃ y ∈ T, sideOf r y := by
    intro x hx r hr
    obtain ⟨⟨i,j⟩,m,rfl⟩ := List.mem_map.mp hr
    obtain ⟨m,v⟩ := List.mem_filter.mp m
    have side : sideOf (i,j) x := by simpa [sideOf] using m
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨c,rfl⟩ := σ.surjective j
    have q := (has_map e a c).mp ⟨x,hx,side⟩
    rcases paired d _ _ q with z|z
    · have no : (σ a,σ c) ∉ R := of_decide_eq_true v
      exact (no (List.mem_toFinset.mp ((e.1 _ _).mpr z))).elim
    exact (has_map e c a).mpr z
  have le : T.card ≤ g.f.card := face_le e f.1
  obtain ⟨A,u,v⟩ := grow_hit f back test (fuel := fuel) (xs := []) (by simp)
    (by simp; have := face_budget d; have := card_le_univ g.v; rw [Fintype.card_fin] at this; omega)
  refine ⟨_,mem_image_of_mem _ u,?_⟩
  exact (Dominates.of_subset (h := mesh R A) (g := mesh R T) rfl v).trans (Same.dominates ⟨σ,.inl e⟩)

#print axioms paired
#print axioms face_budget
#print axioms grow_hit
#print axioms compact_hit
end DiskCover.Plantri.FixedRim
