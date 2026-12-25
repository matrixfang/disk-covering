import DiskCovering.Certificates.CertificateIff

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {cat : Finset (Mesh n)} {g h k : Mesh n} {t s : ℝ}
    {σ : Equiv.Perm (Fin n)} {a b c : Fin n}

-- Use exactly the child relation of the existing closure checker.
inductive Continues : Mesh n → Mesh n → Prop
  | stop (g : Mesh n) : Continues g g
  | step {r : Row n} {x y : Mesh n} (child : x ∈ r.children)
      (tail : Continues x y) : Continues r.mesh y

theorem Continues.legal (path : Continues g h) (d : Disk g) : Disk h := by
  induction path with
  | stop => exact d
  | step m _ ih => exact ih (child_progress d m).1

def FeasibleBelow (t : ℝ) (g : Mesh n) :=
  ∃ (z : Layout n) (s : ℝ), s < t ∧ Witness g z s

def Live (t : ℝ) (g : Mesh n) :=
  ∃ h, Continues g h ∧ h.v = univ ∧ FeasibleBelow t h

-- Rejection applies to every actual partial graph represented here. A stored
-- representative need not itself have the literal face order produced by Disk.
def Dead (t : ℝ) (h : Mesh n) :=
  ∀ (g : Mesh n) (σ : Equiv.Perm (Fin n)), Disk g → Shift g h σ → ¬ Live t g

def CompleteBelow (cat : Finset (Mesh n)) (t : ℝ) :=
  ∀ g : Mesh n, Disk g → g.v = univ → FeasibleBelow t g → ∃ h ∈ cat, Same g h

-- A full graph may still have join children. Its own acceptance or exclusion
-- and the coverage of its children are separate obligations.
inductive PrunedSafe (cat : Finset (Mesh n)) (t : ℝ) : Mesh n → Prop
  | reject {g : Mesh n} (dead : Dead t g) : PrunedSafe cat t g
  | expand (r : Row n) (uniq : Clean r.mesh)
      (done : r.mesh.v = univ → FeasibleBelow t r.mesh → ∃ k ∈ cat, Same r.mesh k)
      (pool : List (Mesh n)) (cover : ∀ x ∈ r.children, ∃ y ∈ pool, ∃ σ, Shift x y σ)
      (kids : ∀ y ∈ pool, PrunedSafe cat t y) : PrunedSafe cat t r.mesh

-- A local test can discard children before the representative lookup.
theorem PrunedSafe.filter (r : Row n) (uniq : Clean r.mesh)
    (done : r.mesh.v = univ → FeasibleBelow t r.mesh → ∃ k ∈ cat, Same r.mesh k)
    (cut : Mesh n → Bool) (sound : ∀ x ∈ r.children, cut x = true → Dead t x)
    (pool : List (Mesh n))
    (cover : ∀ x ∈ r.children, cut x = true ∨ ∃ y ∈ pool, ∃ σ, Shift x y σ)
    (kids : ∀ y ∈ pool, PrunedSafe cat t y) : PrunedSafe cat t r.mesh := by
  apply PrunedSafe.expand r uniq done (pool ++ r.children.filter cut)
  · intro x m
    rcases cover x m with p|⟨y,q,e⟩
    · exact ⟨x,List.mem_append_right _ (List.mem_filter.mpr ⟨m,p⟩),
        Equiv.refl _,fun _ => Iff.rfl,.refl _⟩
    exact ⟨y,List.mem_append_left _ q,e⟩
  · intro y m
    rcases List.mem_append.mp m with p|q
    · exact kids _ p
    obtain ⟨u,v⟩ := List.mem_filter.mp q
    exact .reject (sound y u v)

theorem PrunedSafe.accept (r : Row n) (uniq : Clean r.mesh)
    (done : r.mesh.v = univ → ∃ k ∈ cat, Same r.mesh k)
    (leaf : r.children = []) : PrunedSafe cat t r.mesh :=
  .expand r uniq (fun e _ => done e) [] (by simp [leaf]) (by simp)

theorem Safe.pruned (ok : Safe cat g) (t : ℝ) : PrunedSafe cat t g := by
  induction ok with
  | node r clean done pool cover _ ih =>
    exact .expand r clean (fun e _ => done e) pool cover ih

theorem FeasibleBelow.map (w : FeasibleBelow t g) (e : Relabel g h σ) :
    FeasibleBelow t h := by
  obtain ⟨z,u,lt,m⟩ := w
  exact ⟨_,u,lt,transfer e m⟩

private theorem as_row (g : Mesh n) : ∃ r : Row n, r.mesh = g :=
  ⟨⟨g.v,g.b.toList,g.f.toList⟩,by simp [Row.mesh]⟩

private theorem pull_live (step : ∀ r : Row n, r.mesh = g → h ∈ r.children)
    (live : Live t h) : Live t g := by
  obtain ⟨r,rfl⟩ := as_row g
  obtain ⟨k,path,full,w⟩ := live
  exact ⟨k,.step (step r rfl) path,full,w⟩

-- The induction invariant keeps the original graph and its permutation.
private def Tracked (cat : Finset (Mesh n)) (t : ℝ) (g : Mesh n) :=
  ∃ y, PrunedSafe cat t y ∧ ∃ σ, Shift g y σ

private theorem track_children (ok : Tracked cat t g) (d : Disk g) (live : Live t g)
    (next : ∀ (r : Row n) (σ), Shift g r.mesh σ → Clean r.mesh →
      ∃ x ∈ r.children, Shift h x σ) : Tracked cat t h := by
  obtain ⟨y,proof,σ,e⟩ := ok
  cases proof with
  | reject dead => exact (dead g σ d e live).elim
  | expand r uniq _ pool cover kids =>
    obtain ⟨x,m,p⟩ := next r σ e uniq
    obtain ⟨z,hz,τ,q⟩ := cover x m
    exact ⟨z,kids z hz,_,p.trans q⟩

private theorem track_live (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (root : PrunedSafe cat t (seedTri a b c)) (d : Disk g) (live : Live t g) :
    Tracked cat t g := by
  induction d with
  | tri i j k ij jk ki => exact ⟨_,root,seed_shift ab bc ca ij jk ki⟩
  | @ear g i j u d e new ih =>
    have p : Live t g := pull_live (by
      rintro r rfl
      exact Row.mem_ear e new) live
    apply track_children (ih p) d p
    intro r σ v _
    exact ⟨_,Row.mem_ear ((v.2.1 _ _).mpr e) (mt (v.1 _).mp new),v.ear⟩
  | @join g i j k d e f ne fresh ih =>
    have p : Live t g := pull_live (by
      rintro r rfl
      exact Row.mem_join e f ne fresh) live
    apply track_children (ih p) d p
    intro r σ v _
    exact ⟨_,Row.mem_join ((v.2.1 _ _).mpr e) ((v.2.1 _ _).mpr f)
      (σ.injective.ne ne) (v.nonedge fresh),v.join⟩
  | @refineFace g i j k u d face new ih =>
    have p : Live t g := pull_live (by
      rintro r rfl
      exact Row.mem_split face new) live
    apply track_children (ih p) d p
    intro r σ v uniq
    obtain ⟨x,m,w⟩ := v.2.2.2 _ face
    exact ⟨_,Row.mem_split m (mt (v.1 _).mp new),v.refine (clean d) uniq face m w⟩

theorem pruned_complete (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (root : PrunedSafe cat t (seedTri a b c)) : CompleteBelow cat t := by
  intro g d full feasible
  have live : Live t g := ⟨g,.stop _,full,feasible⟩
  obtain ⟨h,proof,σ,e⟩ := track_live ab bc ca root d live
  cases proof with
  | reject dead => exact (dead g σ d e live).elim
  | expand r _ done _ _ _ =>
    have all : r.mesh.v = univ := by
      ext x
      obtain ⟨i,rfl⟩ := σ.surjective x
      simp [e.1,full]
    obtain ⟨k,m,q⟩ := done all (feasible.map e.2)
    exact ⟨k,m,Same.trans ⟨σ,.inl e.2⟩ q⟩

theorem pruned_of_complete {g : Mesh n} (all : CompleteBelow cat t) (d : Disk g) :
    PrunedSafe cat t g := by
  let r : Row n := ⟨g.v,g.b.toList,g.f.toList⟩
  have e : r.mesh = g := by simp [r,Row.mesh]
  have dr : Disk r.mesh := e.symm ▸ d
  rw [← e]
  apply PrunedSafe.expand r (clean dr) (all _ dr) r.children
  · exact fun x m => ⟨x,m,Equiv.refl _,fun _ => Iff.rfl,.refl _⟩
  · intro x m
    obtain ⟨dx,lt⟩ := child_progress dr m
    exact pruned_of_complete all dx
termination_by budget g
decreasing_by rwa [← e]

theorem pruned_iff (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    PrunedSafe cat t (seedTri a b c) ↔ CompleteBelow cat t :=
  ⟨pruned_complete ab bc ca,fun all => pruned_of_complete all (.tri a b c ab bc ca)⟩

-- Keep the exact assignment up to a permutation and a possible reflection.
theorem pruned_witness (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (root : PrunedSafe cat t (seedTri a b c)) (d : Disk g) (full : g.v = univ)
    {z : Layout n} (lt : s < t) (w : Witness g z s) :
    ∃ h ∈ cat, ∃ σ : Equiv.Perm (Fin n),
      (Relabel g h σ ∧ Witness h (z ∘ σ.symm) s) ∨
      (Relabel g (mirror h) σ ∧ Witness h (reflY ∘ (z ∘ σ.symm)) s) := by
  obtain ⟨h,m,σ,e|e⟩ := pruned_complete ab bc ca root g d full ⟨z,s,lt,w⟩
  · exact ⟨h,m,σ,.inl ⟨e,transfer e w⟩⟩
  · exact ⟨h,m,σ,.inr ⟨e,reflect_witness (transfer e w)⟩⟩

theorem pruned_same_radius (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (root : PrunedSafe cat t (seedTri a b c)) (le : t ≤ 1)
    {z : Layout n} (lt : s < t) (cov : Covers z s) :
    ∃ h ∈ cat, ∃ y : Layout n, Witness h y s := by
  obtain ⟨g,_,d,full,w⟩ := same_radius cov (lt.trans_le le)
  obtain ⟨h,m,σ,⟨_,q⟩|⟨_,q⟩⟩ := pruned_witness ab bc ca root d full lt w
  · exact ⟨h,m,_,q⟩
  · exact ⟨h,m,_,q⟩

theorem pruned_target (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (root : PrunedSafe cat t (seedTri a b c)) (le : t ≤ 1) (better : Improvement n t) :
    ∃ h ∈ cat, FeasibleBelow t h := by
  obtain ⟨z,u,lt,cov⟩ := better
  obtain ⟨h,m,y,w⟩ := pruned_same_radius ab bc ca root le lt cov
  exact ⟨h,m,y,u,lt,w⟩

theorem pruned_exclude (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (root : PrunedSafe cat t (seedTri a b c)) (le : t ≤ 1)
    (out : ∀ h ∈ cat, ¬ FeasibleBelow t h) : ¬ Improvement n t := by
  intro better
  obtain ⟨h,m,w⟩ := pruned_target ab bc ca root le better
  exact out h m w

-- Local proof rule: a fact true of all preimages of the representative
-- and inherited by every child only needs to exclude feasible full graphs.
theorem dead_of_invariant (P : Mesh n → Prop)
    (init : ∀ g σ, Disk g → Shift g h σ → P g)
    (step : ∀ (r : Row n), Disk r.mesh → P r.mesh → ∀ x ∈ r.children, P x)
    (exclude : ∀ g, Disk g → P g → g.v = univ → ¬ FeasibleBelow t g) :
    Dead t h := by
  rintro g σ d e ⟨y,path,full,w⟩
  have p := init g σ d e
  clear e
  induction path with
  | stop => exact exclude _ d p full w
  | step m _ ih => exact ih (child_progress d m).1 full w (step _ d p _ m)

#print axioms PrunedSafe.filter
#print axioms pruned_iff
#print axioms pruned_witness
#print axioms pruned_same_radius
#print axioms pruned_target
#print axioms pruned_exclude
#print axioms dead_of_invariant
end DiskCover.Plantri
