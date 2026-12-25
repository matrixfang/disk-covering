import DiskCovering.Reduction.Prune

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {g h k : Mesh n} {σ τ : Equiv.Perm (Fin n)}
  {i j l a : Fin n}

def turnF (x : Face n) : Face n := (x.2.1,x.2.2,x.1)
def Clean (g : Mesh n) := ∀ x ∈ g.f, turnF x ∉ g.f
instance (g : Mesh n) : Decidable (Clean g) := by unfold Clean; infer_instance

theorem clean (d : Disk g) : Clean g := by
  induction d with
  | tri i j k ij jk ki => simp [Clean,turnF,ij.symm]
  | @ear g i j a d e new ih =>
    obtain ⟨mi,mj⟩ := (incidence d).2.2 _ e
    intro x m q
    rcases mem_insert.mp m with rfl|m <;> rcases mem_insert.mp q with eq|q
    · exact new ((show j = a from congrArg (fun p => p.2.2) eq) ▸ mj)
    · exact new ((incidence d).2.1 _ q).2.1
    · exact new ((show x.1 = a from congrArg (fun p => p.2.2) eq) ▸ ((incidence d).2.1 _ m).1)
    · exact ih x m q
  | @join g i j k d e f ne fresh ih =>
    intro x m q
    rcases mem_insert.mp m with rfl|mm <;> rcases mem_insert.mp q with eq|q
    · exact ne (congrArg (fun p => p.2.2) eq.symm)
    · exact fresh ⟨_,q,by simp [turnF],by simp [turnF]⟩
    · rcases x with ⟨u,v,w⟩
      change (v,w,u) = (k,j,i) at eq
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      exact fresh ⟨(u,v,w),mm,by simp,by simp⟩
    · exact ih x mm q
  | @refineFace g i j k a d f new ih =>
    obtain ⟨mi,mj,mk⟩ := (incidence d).2.1 _ f
    have ai : a ≠ i := fun h => new (h.symm ▸ mi)
    have aj : a ≠ j := fun h => new (h.symm ▸ mj)
    have ak : a ≠ k := fun h => new (h.symm ▸ mk)
    rintro ⟨u,v,w⟩ m q
    simp only [split,turnF,mem_insert,mem_erase,Prod.mk.injEq] at m q
    rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨_,m⟩ <;>
      rcases q with ⟨_,e,e'⟩|⟨_,e,e'⟩|⟨_,e,e'⟩|⟨_,q⟩
    all_goals first
      | contradiction
      | exact new ((incidence d).2.1 _ q).2.1
      | exact new (e' ▸ ((incidence d).2.1 _ m).1)
      | exact ih _ m q

def Shift (g h : Mesh n) (σ : Equiv.Perm (Fin n)) :=
  (∀ x, σ x ∈ h.v ↔ x ∈ g.v) ∧ Relabel g h σ
instance (g h : Mesh n) (σ : Equiv.Perm (Fin n)) : Decidable (Shift g h σ) := by
  unfold Shift
  infer_instance

theorem Shift.trans (x : Shift g h σ) (y : Shift h k τ) : Shift g k (σ.trans τ) :=
  ⟨fun i => (y.1 _).trans (x.1 i), x.2.trans y.2⟩

theorem Shift.nonedge (s : Shift g h σ) (no : ¬ edge g i l) : ¬ edge h (σ i) (σ l) := by
  rintro ⟨x,m,p,q⟩
  obtain ⟨y,r,e⟩ := s.2.2.1 _ m
  apply no
  refine ⟨y,r,?_⟩
  rcases e with rfl|rfl|rfl <;> simp at p q ⊢ <;> grind

def addEar (g : Mesh n) (i j a : Fin n) : Mesh n :=
  ⟨insert a g.v,insert (i,a) (insert (a,j) (g.b.erase (i,j))),insert (j,i,a) g.f⟩

def addJoin (g : Mesh n) (i j l : Fin n) : Mesh n :=
  ⟨g.v,insert (i,l) ((g.b.erase (i,j)).erase (j,l)),insert (l,j,i) g.f⟩

theorem Shift.ear (s : Shift g h σ) :
    Shift (addEar g i j a) (addEar h (σ i) (σ j) (σ a)) σ := by
  refine ⟨by simp [addEar,s.1],by simp [addEar,s.2.1],?_,?_⟩
  · intro x m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨(j,i,a),mem_insert_self ..,.inl rfl⟩
    obtain ⟨y,r,e⟩ := s.2.2.1 _ m
    exact ⟨y,mem_insert_of_mem r,e⟩
  · intro x m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨_,mem_insert_self ..,.inl rfl⟩
    obtain ⟨y,r,e⟩ := s.2.2.2 _ m
    exact ⟨y,mem_insert_of_mem r,e⟩

theorem Shift.join (s : Shift g h σ) :
    Shift (addJoin g i j l) (addJoin h (σ i) (σ j) (σ l)) σ := by
  refine ⟨s.1,by simp [addJoin,s.2.1],?_,?_⟩
  · intro x m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨(l,j,i),mem_insert_self ..,.inl rfl⟩
    obtain ⟨y,r,e⟩ := s.2.2.1 _ m
    exact ⟨y,mem_insert_of_mem r,e⟩
  · intro x m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨_,mem_insert_self ..,.inl rfl⟩
    obtain ⟨y,r,e⟩ := s.2.2.2 _ m
    exact ⟨y,mem_insert_of_mem r,e⟩

theorem Clean.unique {x y z : Face n} (c : Clean h) (p : y ∈ h.f) (q : z ∈ h.f)
    (u : MapsFace σ x y) (v : MapsFace σ x z) : y = z := by
  rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;>
    first | rfl | exact False.elim (c _ p q) | exact False.elim (c _ q p)

theorem MapsFace.back {x y : Face n} (e : MapsFace σ x y) : MapsFace σ.symm y x := by
  rcases e with rfl|rfl|rfl <;> simp [MapsFace]

def dropF (g : Mesh n) (x : Face n) : Mesh n := {g with f := g.f.erase x}

theorem Shift.drop {x y : Face n} (s : Shift g h σ) (cg : Clean g) (ch : Clean h)
    (p : x ∈ g.f) (q : y ∈ h.f) (e : MapsFace σ x y) :
    Shift (dropF g x) (dropF h y) σ := by
  refine ⟨s.1,s.2.1,?_,?_⟩
  · intro t m
    obtain ⟨ne,r⟩ := mem_erase.mp m
    obtain ⟨z,u,v⟩ := s.2.2.1 _ r
    exact ⟨z,mem_erase.mpr ⟨fun eq => ne (ch.unique r q v (eq.symm ▸ e)),u⟩,v⟩
  · intro t m
    obtain ⟨ne,r⟩ := mem_erase.mp m
    obtain ⟨z,u,v⟩ := s.2.2.2 _ r
    exact ⟨z,mem_erase.mpr ⟨fun eq => ne (cg.unique r p v.back (eq.symm ▸ e.back)),u⟩,v⟩

def cone (g : Mesh n) (i j l a : Fin n) : Mesh n :=
  ⟨insert a g.v,g.b,insert (i,j,a) (insert (j,l,a) (insert (l,i,a) g.f))⟩

theorem cone_turn (g : Mesh n) (i j l a : Fin n) :
    cone g j l i a = cone g i j l a := by
  unfold cone
  congr 1
  exact (insert_comm _ _ _).trans (by rw [insert_comm (i,j,a) (j,l,a),insert_comm (i,j,a) (l,i,a),insert_comm (l,i,a) (j,l,a)])

theorem Shift.cone_map (s : Shift g h σ) :
    Shift (cone g i j l a) (cone h (σ i) (σ j) (σ l) (σ a)) σ := by
  refine ⟨by simp [cone,s.1],s.2.1,?_,?_⟩
  · intro x m
    simp only [cone,mem_insert] at m ⊢
    rcases m with rfl|rfl|rfl|m
    · exact ⟨_,.inl rfl,.inl rfl⟩
    · exact ⟨_,.inr (.inl rfl),.inl rfl⟩
    · exact ⟨_,.inr (.inr (.inl rfl)),.inl rfl⟩
    obtain ⟨y,r,e⟩ := s.2.2.1 _ m
    exact ⟨y,.inr (.inr (.inr r)),e⟩
  · intro x m
    simp only [cone,mem_insert] at m ⊢
    rcases m with rfl|rfl|rfl|m
    · exact ⟨_,.inl rfl,.inl rfl⟩
    · exact ⟨_,.inr (.inl rfl),.inl rfl⟩
    · exact ⟨_,.inr (.inr (.inl rfl)),.inl rfl⟩
    obtain ⟨y,r,e⟩ := s.2.2.2 _ m
    exact ⟨y,.inr (.inr (.inr r)),e⟩

theorem Shift.refine {y : Face n} (s : Shift g h σ) (cg : Clean g) (ch : Clean h)
    (p : (i,j,l) ∈ g.f) (q : y ∈ h.f) (e : MapsFace σ (i,j,l) y) :
    Shift (split g i j l a) (split h y.1 y.2.1 y.2.2 (σ a)) σ := by
  have r := s.drop cg ch p q e
  change Shift (cone (dropF g (i,j,l)) i j l a) (cone (dropF h y) y.1 y.2.1 y.2.2 (σ a)) σ
  rcases e with rfl|rfl|rfl
  · exact r.cone_map
  · rw [cone_turn _ (σ i) (σ j) (σ l)]
    exact r.cone_map
  · rw [cone_turn _ (σ j) (σ l) (σ i),cone_turn _ (σ i) (σ j) (σ l)]
    exact r.cone_map

end DiskCover.Plantri
