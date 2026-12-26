import DiskCovering.N11.Classification.Unique
namespace DiskCover.Plantri.FixedRim
open Finset
variable {n : ℕ} {g : Mesh n} {W : Fin n → Fin n → ℝ}

def ExactOn (W : Fin n → Fin n → ℝ) (F : Fin n → ℝ) (g : Mesh n) :=
  ∀ i j, has g i j → W i j = F j - F i

-- Strengthen Winding.potential to all sides, including interior paths.
theorem integrate (d : Disk g) (rev : ∀ i j, W i j = -W j i)
    (tri : ∀ x ∈ g.f, W x.1 x.2.1 + W x.2.1 x.2.2 = W x.1 x.2.2) :
    ∃ F, ExactOn W F g := by
  induction d with
  | tri i j k _ _ _ =>
    have q : W i j + W j k = W i k := tri (i,j,k) (by simp)
    refine ⟨W i,?_⟩
    intro x y m
    simp only [has,mem_singleton,exists_eq_left,sideOf,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith [rev x x,rev y y,rev x y,rev y x]
  | @ear g i j a d e new ih =>
    obtain ⟨F,p⟩ := ih fun x m => tri x (mem_insert_of_mem m)
    have q : W j i + W i a = W j a := tri (j,i,a) (mem_insert_self ..)
    have ne (b) (m : b ∈ g.v) : b ≠ a := by rintro rfl; exact new m
    obtain ⟨u,v⟩ := (incidence d).2.2 _ e
    have b := p i j ((good d).2 _ _ e).1
    refine ⟨fun x => if x = a then F i + W i a else F x,?_⟩
    intro x y m
    dsimp only
    rcases add.mp m with h|h
    · have ia := ne i u
      have ja := ne j v
      have ri := rev i j
      have rj := rev j a
      rcases h with h|h|h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl,rfl⟩ := h <;> split_ifs <;> first | contradiction | linarith
    obtain ⟨hx,hy⟩ := ends d h
    rw [ite_eq_right (ne x hx),ite_eq_right (ne y hy)]
    exact p _ _ h
  | @join g i j k d e f _ _ ih =>
    obtain ⟨F,p⟩ := ih fun x m => tri x (mem_insert_of_mem m)
    have q : W k j + W j i = W k i := tri (k,j,i) (mem_insert_self ..)
    have b := p i j ((good d).2 _ _ e).1
    have c := p j k ((good d).2 _ _ f).1
    refine ⟨F,?_⟩
    intro x y m
    rcases add.mp m with h|h
    · have r := rev k j
      have t := rev j i
      have u := rev k i
      simp only [sideOf,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
    exact p _ _ h
  | @refineFace g i j k a d f new ih =>
    have p : W i j + W j a = W i a := tri (i,j,a) (by simp [split])
    have q : W j k + W k a = W j a := tri (j,k,a) (by simp [split])
    have r : W k i + W i a = W k a := tri (k,i,a) (by simp [split])
    obtain ⟨F,t⟩ := ih (by
      intro x m
      by_cases e : x = (i,j,k)
      · subst x
        change W i j + W j k = W i k
        linarith [rev i k]
      exact tri x (by simp [split,e,m]))
    have ne (b) (m : b ∈ g.v) : b ≠ a := by rintro rfl; exact new m
    obtain ⟨u,v,w⟩ := (incidence d).2.1 _ f
    have h := t i j ⟨_,f,.inl rfl⟩
    have b := t j k ⟨_,f,.inr (.inl rfl)⟩
    refine ⟨fun x => if x = a then F i + W i a else F x,?_⟩
    intro x y m
    dsimp only
    rcases (subdiv f).mp m with l|l
    · obtain ⟨hx,hy⟩ := ends d l
      rw [ite_eq_right (ne x hx),ite_eq_right (ne y hy)]
      exact t _ _ l
    have ia := ne i u
    have ja := ne j v
    have ka := ne k w
    have ri := rev i a
    have rj := rev j a
    have rk := rev k a
    rcases l with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;> split_ifs <;> first | contradiction | linarith

#print axioms integrate
end DiskCover.Plantri.FixedRim

namespace DiskCover.Plantri.FixedRim
variable {n : ℕ} {g : Mesh n} {red : Fin n → Prop} {root : Pair n}

def Outward (red : Fin n → Prop) (p : Pair n) := red p.1 ∧ ¬red p.2

-- Follow mixed faces from a directed red-to-blue boundary edge.
-- Different boundary sources cannot merge, since each target has
-- at most one predecessor.
inductive Follow (g : Mesh n) (red : Fin n → Prop) (root : Pair n) : Pair n → Prop
  | start : Follow g red root root
  | step {p q : Pair n} {x : Face n} (prev : Follow g red root p)
      (m : x ∈ g.f) (u : Outward red p) (v : Outward red q)
      (a : sideOf p x) (b : sideOf q.swap x) : Follow g red root q

private theorem single {p q : Pair n} {x : Face n}
    (a : sideOf p x) (b : sideOf q x) (u : Outward red p) (v : Outward red q) : p = q := by
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    simp only [Outward] at u v <;> first | rfl | tauto

theorem flow_iff (d : Disk g) (source : root ∈ g.b)
    {p q : Pair n} {x : Face n} (m : x ∈ g.f)
    (u : Outward red p) (v : Outward red q)
    (a : sideOf p x) (b : sideOf q.swap x) :
    Follow g red root p ↔ Follow g red root q := by
  refine ⟨fun e => .step e m u v a b,?_⟩
  intro f
  cases f with
  | start => exact (((good d).2 _ _ source).2 ⟨x,m,b⟩).elim
  | @step r _ y e t l _ c h =>
    have eq := unique_sides d x m _ t _ b h
    rw [← eq] at c
    rw [single a c u l]
    exact e

noncomputable def current (g : Mesh n) (red : Fin n → Prop) (root : Pair n) (i j : Fin n) : ℝ := by
  classical
  exact if red i then (if red j then 0 else if Follow g red root (i,j) then 1 else 0)
    else if red j then (if Follow g red root (j,i) then -1 else 0) else 0

theorem current_exact (d : Disk g) (source : root ∈ g.b) (red : Fin n → Prop) :
    ∃ F, ExactOn (current g red root) F g := by
  classical
  apply integrate d
  · intro i j
    unfold current
    split_ifs <;> norm_num
  rintro ⟨i,j,k⟩ m
  have a : sideOf (i,j) (i,j,k) := .inl rfl
  have b : sideOf (j,k) (i,j,k) := .inr (.inl rfl)
  have c : sideOf (k,i) (i,j,k) := .inr (.inr rfl)
  by_cases x : red i <;> by_cases y : red j <;> by_cases z : red k
  · simp [current,x,y,z]
  · have e := flow_iff d source (p:=(j,k)) (q:=(i,k)) (red:=red)
      m ⟨y,z⟩ ⟨x,z⟩ b c
    simp [current,x,y,z,e]
  · have e := flow_iff d source (p:=(i,j)) (q:=(k,j)) (red:=red)
      m ⟨x,y⟩ ⟨z,y⟩ a b
    simp [current,x,y,z,e]
    split_ifs <;> norm_num
  · have e := flow_iff d source (p:=(i,j)) (q:=(i,k)) (red:=red)
      m ⟨x,y⟩ ⟨x,z⟩ a c
    simp [current,x,y,z,e]
  · have e := flow_iff d source (p:=(k,i)) (q:=(j,i)) (red:=red)
      m ⟨z,x⟩ ⟨y,x⟩ c a
    simp [current,x,y,z,e]
  · have e := flow_iff d source (p:=(j,k)) (q:=(j,i)) (red:=red)
      m ⟨y,z⟩ ⟨y,x⟩ b a
    simp [current,x,y,z,e]
    split_ifs <;> norm_num
  · have e := flow_iff d source (p:=(k,i)) (q:=(k,j)) (red:=red)
      m ⟨z,x⟩ ⟨z,y⟩ c b
    simp [current,x,y,z,e]
  · simp [current,x,y,z]
#print axioms current_exact
end DiskCover.Plantri.FixedRim

namespace DiskCover.Plantri.FixedRim
variable {n : ℕ} {g h : Mesh n} {σ : Equiv.Perm (Fin n)}

-- A path of either colour lies in a single potential level. No assumption
-- on how many times the path turns or how many vertices it visits.
theorem separate (d : Disk g) (iso : Relabel g h σ) (red : Fin n → Prop)
    {i j k l : Fin n} (src : (i,j) ∈ h.b) (dst : (k,l) ∈ h.b)
    (ne : i ≠ k) (a : red i) (b : ¬red j) (c : red k) (u : ¬red l) :
    ∃ F : Fin n → ℝ, F j - F i = 1 ∧ F l = F k ∧
      ∀ x y, has h x y → (red x ↔ red y) → F x = F y := by
  classical
  let S := (σ.symm i,σ.symm j)
  let C := fun x => red (σ x)
  have back (x y) (m : (x,y) ∈ h.b) : (σ.symm x,σ.symm y) ∈ g.b :=
    (iso.1 _ _).mp (by simpa using m)
  have start : S ∈ g.b := back _ _ src
  have stop := back _ _ dst
  obtain ⟨f,eq⟩ := current_exact d start C
  have no : ¬Follow g C S (σ.symm k,σ.symm l) := by
    intro t
    have aux {p : Pair n} (m : Follow g C S p) (r : p ∈ g.b) : p = S := by
      cases m with
      | start => rfl
      | step _ t _ _ _ v => exact False.elim (((good d).2 _ _ r).2 ⟨_,t,v⟩)
    exact ne (σ.symm.injective (congrArg Prod.fst (aux t stop).symm))
  refine ⟨fun x => f (σ.symm x),?_,?_,?_⟩
  · rw [← eq _ _ ((good d).2 _ _ start).1]
    have hit : Follow g C S S := .start
    simp only [current,show C (σ.symm i) by simpa [C],show ¬C (σ.symm j) by simpa [C],hit,S,
      ite_true,ite_false]
  · apply sub_eq_zero.mp
    rw [← eq _ _ ((good d).2 _ _ stop).1]
    simp [current,no,show C (σ.symm k) by simpa [C],show ¬C (σ.symm l) by simpa [C]]
  intro x y m same
  have e := eq _ _ ((has_map iso (σ.symm x) (σ.symm y)).mp (by simpa using m))
  have r : C (σ.symm x) ↔ C (σ.symm y) := by simpa [C] using same
  have zero : current g C S (σ.symm x) (σ.symm y) = 0 := by
    unfold current
    split_ifs <;> tauto
  exact (sub_eq_zero.mp (e.symm.trans zero)).symm

#print axioms separate
end DiskCover.Plantri.FixedRim

namespace DiskCover.Plantri.FixedRim
variable {n B : ℕ} {g h : Mesh n} {σ : Equiv.Perm (Fin n)}
def linkedSide (A : Pack n) (i j : Fin n) :=
  ∃ x ∈ A, sideOf (i,j) x ∨ sideOf (j,i) x
instance (A : Pack n) (i j : Fin n) : Decidable (linkedSide A i j) := by
  unfold linkedSide; infer_instance

def path2 (B : ℕ) (A : Pack n) (i x k : Fin n) :=
  (x=i ∧ linkedSide A i k) ∨ (B ≤ x.val ∧ linkedSide A i x ∧ linkedSide A x k)
instance (B : ℕ) (A : Pack n) (i x k : Fin n) : Decidable (path2 B A i x k) := by
  unfold path2; infer_instance

def planar (B : ℕ) (A : Pack n) := decide (∀ i j k l : Fin n,
  i.val < j.val → j.val < k.val → k.val < l.val → l.val < B →
  ∀ x y, path2 B A i x k → path2 B A j y l → x=y)

theorem planar_ok (d : Disk g) (iso : Relabel g h σ)
    (rim : h.b = (cycle n B).toFinset) (A : Pack n) (sub : A ⊆ h.f) :
    planar B A = true := by
  rw [planar,decide_eq_true_eq]
  intro i j k l ij jk kl size x y p q
  by_contra ne
  have xy : x=i ∨ B ≤ x.val := p.imp And.left And.left
  have yy : y=j ∨ B ≤ y.val := q.imp And.left And.left
  let red := fun v : Fin n => v=i ∨ v=k ∨ v=x
  have edge (a b : Fin n) (e : b.val=a.val+1) (m : b.val<B) : (a,b) ∈ h.b := by
    rw [rim]
    apply List.mem_toFinset.mpr
    apply List.mem_filterMap.mpr
    exact ⟨a.val,List.mem_range.mpr (by omega),by
      simp [a.isLt,m,← e]⟩
  let u : Fin n := ⟨i.val+1,by omega⟩
  let v : Fin n := ⟨k.val+1,by omega⟩
  have blue (a : Fin n) (m : a.val<B) (r : a ≠ i) (t : a ≠ k) : ¬red a := by
    unfold red; omega
  have iu : u.val = i.val+1 := rfl
  have kv : v.val = k.val+1 := rfl
  obtain ⟨F,one,zero,eq⟩ := separate d iso red (edge i u iu (by omega)) (edge k v kv (by omega))
    (by omega) (.inl rfl) (blue _ (by omega) (by omega) (by omega)) (.inr (.inl rfl))
    (blue _ (by omega) (by omega) (by omega))
  have side {a b} (e : linkedSide A a b) (m : red a ↔ red b) : F a=F b := by
    obtain ⟨f,h,t|t⟩ := e
    · exact eq _ _ ⟨f,sub h,t⟩ m
    exact (eq _ _ ⟨f,sub h,t⟩ m.symm).symm
  have r : F i = F k := by
    rcases p with ⟨_,a⟩|⟨_,a,b⟩
    · exact side a (by simp [red])
    exact (side a (by simp [red])).trans (side b (by simp [red]))
  have bj := blue j (by omega) (by omega) (by omega)
  have bl := blue l size (by omega) (by omega)
  have byy : ¬red y := by unfold red; omega
  have t : F j = F l := by
    rcases q with ⟨_,a⟩|⟨_,a,b⟩
    · exact side a (by tauto)
    exact (side a (by tauto)).trans (side b (by tauto))
  have boundary (a b : Fin n) (m : (a,b) ∈ h.b) : has h a b := by
    obtain ⟨a,rfl⟩ := σ.surjective a
    obtain ⟨b,rfl⟩ := σ.surjective b
    exact (has_map iso a b).mpr ((good d).2 _ _ ((iso.1 _ _).mp m)).1
  have run (a b : Fin n) (h : a.val ≤ b.val) (endb : b.val<B)
      (mono : ∀ w : Fin n, a.val ≤ w.val → w.val ≤ b.val → ¬red w) : F a = F b := by
    have recu (m : ℕ) (ma : a.val ≤ m) (mb : m ≤ b.val) : F a = F ⟨m,by omega⟩ := by
      induction m,ma using Nat.le_induction with
      | base => rfl
      | succ m h ih =>
        refine (ih (by omega)).trans (eq _ _ (boundary _ _ (edge _ _ rfl (by simp; omega))) ?_)
        exact iff_of_false (mono _ h (Nat.le_of_succ_le mb)) (mono _ (Nat.le_succ_of_le h) mb)
    exact recu _ h le_rfl
  have e := run u j (by omega) (by omega) (fun _ _ _ => blue _ (by omega) (by omega) (by omega))
  have f := run v l (by omega) size (fun _ _ _ => blue _ (by omega) (by omega) (by omega))
  linarith

#print axioms planar_ok
end DiskCover.Plantri.FixedRim
