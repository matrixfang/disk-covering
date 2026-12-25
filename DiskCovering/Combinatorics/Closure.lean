import DiskCovering.Combinatorics.Shift

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {g h : Mesh n} {σ : Equiv.Perm (Fin n)} {cat : Finset (Mesh n)}

structure Row (n : ℕ) where
  v : Finset (Fin n)
  b : List (Fin n × Fin n)
  f : List (Face n)

def Row.mesh (r : Row n) : Mesh n := ⟨r.v,r.b.toFinset,r.f.toFinset⟩

def Row.rev (r : Row n) : Row n :=
  ⟨r.v,r.b.map Prod.swap,r.f.map fun (i,j,k) => (i,k,j)⟩

theorem Row.rev_eq (r : Row n) : r.rev.mesh = mirror r.mesh := by
  simp [rev,mesh,mirror]
  constructor <;> ext x <;> simp

def Row.children (r : Row n) : List (Mesh n) :=
  let g := r.mesh
  let free := (List.finRange n).filter fun i => i ∉ r.v
  (r.b.flatMap fun (i,j) => free.map (addEar g i j)) ++
  (r.b.flatMap fun (i,j) => r.b.filterMap fun (u,k) =>
    if j = u ∧ i ≠ k ∧ ¬ edge g i k then some (addJoin g i j k) else none) ++
  (r.f.flatMap fun (i,j,k) => free.map (split g i j k))

theorem Row.mem_ear {r : Row n} {i j a} (e : (i,j) ∈ r.mesh.b) (p : a ∉ r.mesh.v) :
    addEar r.mesh i j a ∈ r.children :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨(i,j),List.mem_toFinset.mp e,List.mem_map.mpr ⟨a,by simp [show a ∉ r.v from p],rfl⟩⟩))

theorem Row.mem_join {r : Row n} {i j k} (e : (i,j) ∈ r.mesh.b) (f : (j,k) ∈ r.mesh.b)
    (ne : i ≠ k) (fresh : ¬ edge r.mesh i k) :
    addJoin r.mesh i j k ∈ r.children :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(i,j),List.mem_toFinset.mp e,List.mem_filterMap.mpr
      ⟨(j,k),List.mem_toFinset.mp f,by simp [ne,fresh]⟩⟩))

theorem Row.mem_split {r : Row n} {x a} (e : x ∈ r.mesh.f) (p : a ∉ r.mesh.v) :
    split r.mesh x.1 x.2.1 x.2.2 a ∈ r.children :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨x,List.mem_toFinset.mp e,List.mem_map.mpr ⟨a,by simp [show a ∉ r.v from p],rfl⟩⟩)

-- The proof tree is shared by all parents that point to the same representative.
inductive Safe (cat : Finset (Mesh n)) : Mesh n → Prop
  | node (r : Row n) (uniq : Clean r.mesh)
      (done : r.mesh.v = univ → ∃ k ∈ cat, Same r.mesh k)
      (pool : List (Mesh n)) (cover : ∀ x ∈ r.children, ∃ y ∈ pool, ∃ σ, Shift x y σ)
      (kids : ∀ y ∈ pool, Safe cat y) : Safe cat r.mesh

def Seen (cat : Finset (Mesh n)) (g : Mesh n) := ∃ h, Safe cat h ∧ ∃ σ, Shift g h σ

theorem covered {pool : List (Mesh n)} {r : Row n}
    (cover : ∀ x ∈ r.children, ∃ y ∈ pool, ∃ σ, Shift x y σ)
    (kids : ∀ y ∈ pool, Safe cat y) (x) (m : x ∈ r.children) : Seen cat x := by
  obtain ⟨y,p,e⟩ := cover _ m
  exact ⟨y,kids _ p,e⟩

theorem Seen.move (e : Shift g h σ) (ok : Seen cat h) : Seen cat g := by
  obtain ⟨k,p,τ,q⟩ := ok
  exact ⟨k,p,_,e.trans q⟩

def seedTri (i j k : Fin n) : Mesh n :=
  ⟨{i,j,k},{(i,j),(j,k),(k,i)},{(i,j,k)}⟩

theorem from_seeds
    (start : ∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i → Seen cat (seedTri i j k))
    (d : Disk g) : Seen cat g := by
  induction d with
  | tri i j k a b c => exact start i j k a b c
  | @ear g i j a _ e new ih =>
    obtain ⟨h,m,σ,s⟩ := ih
    cases m with
    | node r _ _ _ cover kids =>
      exact Seen.move s.ear (covered cover kids _ (Row.mem_ear ((s.2.1 _ _).mpr e) (mt (s.1 _).mp new)))
  | @join g i j k _ e f ne fresh ih =>
    obtain ⟨h,m,σ,s⟩ := ih
    cases m with
    | node r _ _ _ cover kids =>
      exact Seen.move s.join (covered cover kids _ (Row.mem_join ((s.2.1 _ _).mpr e)
        ((s.2.1 _ _).mpr f) (σ.injective.ne ne) (s.nonedge fresh)))
  | @refineFace g i j k a d face new ih =>
    obtain ⟨h,m,σ,s⟩ := ih
    cases m with
    | node r uniq _ _ cover kids =>
      obtain ⟨y,p,q⟩ := s.2.2.2 _ face
      exact Seen.move (s.refine (clean d) uniq face p q)
        (covered cover kids _ (Row.mem_split p (mt (s.1 _).mp new)))

theorem seed_shift {a b c i j k : Fin n} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ σ, Shift (seedTri i j k) (seedTri a b c) σ := by
  let p := Equiv.swap i a
  let q := p.trans (Equiv.swap (p j) b)
  let s := q.trans (Equiv.swap (q k) c)
  have pi : p i = a := Equiv.swap_apply_left ..
  have qi : q i = a := by
    change Equiv.swap (p j) b (p i) = a
    rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne ij) (by rw [pi]; exact ab),pi]
  have qj : q j = b := Equiv.swap_apply_left ..
  have si : s i = a := by
    change Equiv.swap (q k) c (q i) = a
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne ki.symm) (by rw [qi]; exact ca.symm),qi]
  have sj : s j = b := by
    change Equiv.swap (q k) c (q j) = b
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne jk) (by rw [qj]; exact bc),qj]
  have sk : s k = c := Equiv.swap_apply_left ..
  refine ⟨s,?_⟩
  rw [← si,← sj,← sk]
  simp [Shift,Relabel,seedTri,MapsFace]

theorem closure_complete {a b c : Fin n} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (root : Safe cat (seedTri a b c)) : CompleteUpToMirror cat := by
  have start (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
      Seen cat (seedTri i j k) := by
    exact ⟨_,root,seed_shift ab bc ca ij jk ki⟩
  intro g d full
  obtain ⟨h,m,σ,s⟩ := from_seeds start d
  cases m with
  | node r _ done _ _ _ =>
    have e : r.mesh.v = univ := by
      ext x
      obtain ⟨j,rfl⟩ := σ.surjective x
      simp [s.1,full]
    obtain ⟨k,p,q⟩ := done e
    exact ⟨k,p,Same.trans ⟨σ,.inl s.2⟩ q⟩

#print axioms closure_complete
end DiskCover.Plantri
