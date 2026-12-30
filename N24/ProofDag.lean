import Mathlib.Data.Finset.Basic

namespace DiskCover.ProofDag

-- Bad may itself be an existential strict improvement. A local rule only
-- needs to produce one surviving child. Empty child lists certify rejection.
structure Rule (S C : Type) (Bad : S → Prop) where
  check : S → C → List S → Bool
  sound : ∀ x c ys, check x c ys = true → Bad x → ∃ y ∈ ys, Bad y

structure Node (S C : Type) where
  state : S
  cert : C
  refs : List ℕ

variable {S C : Type} {Bad : S → Prop}

-- Index 0 is the most recently checked node. Out-of-range references fail.
def fetch (db : List S) : List ℕ → Option (List S)
  | [] => some []
  | i::is => do
    let x ← db[i]?
    let xs ← fetch db is
    return x::xs

theorem fetch_ok {db : List S} (good : ∀ x ∈ db, ¬ Bad x)
    {ids : List ℕ} {xs : List S} (h : fetch db ids = some xs) : ∀ x ∈ xs, ¬ Bad x := by
  induction ids generalizing xs with
  | nil => simp [fetch] at h; subst xs; simp
  | cons i is ih =>
    rw [fetch] at h
    cases e : db[i]? with
    | none => simp [e] at h
    | some v =>
      cases f : fetch db is with
      | none => simp [e,f] at h
      | some vs =>
        simp [e,f] at h
        subst xs
        exact List.forall_mem_cons.mpr ⟨good _ (List.mem_of_getElem? e),ih f⟩

def execute (check : S → C → List S → Bool) : List S → List (Node S C) → Option (List S)
  | db, [] => some db
  | db, n::ns => do
    let xs ← fetch db n.refs
    if check n.state n.cert xs then execute check (n.state::db) ns else none

abbrev run (r : Rule S C Bad) := execute r.check

theorem run_ok (r : Rule S C Bad) {db out : List S} (good : ∀ x ∈ db, ¬ Bad x)
    {ns : List (Node S C)} (h : run r db ns = some out) : ∀ x ∈ out, ¬ Bad x := by
  induction ns generalizing db with
  | nil => simp [run,execute] at h; rwa [← h]
  | cons n ns ih =>
    rw [run,execute] at h
    cases e : fetch db n.refs with
    | none => simp [e] at h
    | some xs =>
      by_cases k : r.check n.state n.cert xs = true
      · simp [e,k] at h
        apply ih _ h
        refine List.forall_mem_cons.mpr ⟨fun b => ?_,good⟩
        obtain ⟨y,m,v⟩ := r.sound _ _ _ k b
        exact fetch_ok good e _ m v
      · simp [e,k] at h

theorem root (r : Rule S C Bad) {ns : List (Node S C)} {x : S} {xs : List S}
    (ok : run r [] ns = some (x::xs)) : ¬ Bad x :=
  run_ok r (by simp) ok x (by simp)

-- A cached contradiction survives stronger constraints, a lower threshold
-- and renaming. The map between witness spaces need not be injective.
theorem reuse {A B I J T : Type} [Preorder T]
    {F : A → I → Prop} {G : B → J → Prop} {p : A → T} {q : B → T}
    {s t : T} {U : Finset I} {V : Finset J} (map : A → B)
    (price : ∀ a, q (map a) ≤ p a) (le : s ≤ t) (idx : J → I)
    (sub : ∀ j ∈ V, idx j ∈ U) (lift : ∀ a j, F a (idx j) → G (map a) j)
    (old : ¬ ∃ b, q b < t ∧ ∀ j ∈ V, G b j) :
    ¬ ∃ a, p a < s ∧ ∀ i ∈ U, F a i := by
  rintro ⟨a,h,m⟩
  exact old ⟨map a,lt_of_le_of_lt (price a) (lt_of_lt_of_le h le),
    fun j k => lift _ _ (m _ (sub j k))⟩

#print axioms root
#print axioms reuse
end DiskCover.ProofDag
