import DiskCovering.N21.Classification.FastDag
namespace DiskCover.ProofDag
variable {S C : Type} {Bad : S → Prop}

theorem subtree (r : Rule S C Bad) {db : List S} {ns : List (Node S C)}
    (good : ∀ x ∈ db, ¬ Bad x)
    (h : (run r db ns).isSome = true) (t : Node S C) (mt : t ∈ ns) :
    ¬ Bad t.state := by
  induction ns generalizing db with
  | nil => simp at mt
  | cons n ns ih =>
    rw [run,execute] at h
    cases e : fetch db n.refs with
    | none => simp [e] at h
    | some xs =>
      by_cases k : r.check n.state n.cert xs = true
      · simp [e,k] at h
        have z : ¬ Bad n.state := by
          intro b
          obtain ⟨y,m,v⟩ := r.sound _ _ _ k b
          exact fetch_ok good e _ m v
        rcases List.mem_cons.mp mt with rfl|m
        · exact z
        exact ih (List.forall_mem_cons.mpr ⟨z,good⟩) h m
      · simp [e,k] at h

#print axioms subtree
end DiskCover.ProofDag
