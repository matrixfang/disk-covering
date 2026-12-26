import DiskCovering.Combinatorics.FaceClosure
namespace DiskCover.TwentyOne
open Finset Plantri Plantri.FixedRim
variable {n : ℕ} {R : List (Pair n)} {A T : Pack n}

def sides (x : Face n) : Finset (Pair n) :=
  {(x.1,x.2.1),(x.2.1,x.2.2),(x.2.2,x.1)}

def owed (R : List (Pair n)) (A : Pack n) :=
  (A.biUnion (fun x => (reverseJobs R x).toFinset)) \ A.biUnion sides

theorem sides_mem {x : Face n} {e : Pair n} : e ∈ sides x ↔ sideOf e x := by
  simp [sides,sideOf]

-- Every distinct reverse side still owed uses one of at most three
-- slots in a face of the unseen part of any completion.
theorem side_budget (sub : A ⊆ T)
    (back : ∀ x ∈ T, ∀ r ∈ reverseJobs R x, ∃ y ∈ T, sideOf r y) :
    (owed R A).card + 3*A.card ≤ 3*T.card := by
  have le : owed R A ⊆ (T \ A).biUnion sides := by
    intro e he
    obtain ⟨p,miss⟩ := mem_sdiff.mp he
    obtain ⟨x,m,q⟩ := mem_biUnion.mp p
    obtain ⟨y,h,r⟩ := back x (sub m) e (List.mem_toFinset.mp q)
    have s := sides_mem.mpr r
    exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨h,fun a => miss (mem_biUnion.mpr ⟨y,a,s⟩)⟩,s⟩
  have c : (owed R A).card ≤ (T \ A).card*3 := by
    apply (card_le_card le).trans
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=T \ A) (fun x _ => show (sides x).card ≤ 3 from by
      unfold sides
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (by simp))))
  rw [card_sdiff_of_subset sub] at c
  have := card_le_card sub
  omega

theorem debt_ok {g h : Mesh n} {σ : Equiv.Perm (Fin n)} {allow}
    (d : Disk g) (e : Relabel g h σ) (m : h ∈ generate R allow) (sub : A ⊆ h.f) :
    (owed R A).card + 3*A.card ≤ 3*(2*n-g.b.card-2) := by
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
  have b := face_budget d
  have u := card_le_univ g.v
  rw [Fintype.card_fin] at u
  change A ⊆ T at sub
  exact (side_budget sub back).trans (by omega)

#print axioms side_budget
#print axioms debt_ok
end DiskCover.TwentyOne
