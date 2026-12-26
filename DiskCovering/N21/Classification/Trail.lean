import DiskCovering.N21.Classification.AngleProjection

namespace DiskCover.AngleDag
open ProofDag LocalProjection Plantri.Grid

structure Program where
  input : List Bound
  code : List (Node Bound ℕ)
  anchor : ℕ

structure Trail extends Program where
  valid : (execute (verify input) [] code).isSome

def certify (p : Program) (h : (execute (verify p.input) [] p.code).isSome) : Trail := ⟨p,h⟩

-- The input assumptions remain obligations in every use, even across split trees.
theorem suffix {S C : Type} {test : S → C → List S → Bool} {ns : List (Node S C)}
    {db out : List S} (h : execute test db ns = some out) :
    out = (ns.map Node.state).reverse ++ db := by
  induction ns generalizing db with
  | nil => simpa [execute] using h.symm
  | cons x xs ih =>
    rw [execute] at h
    cases e : fetch db x.refs with
    | none => simp [e] at h
    | some ys =>
      by_cases p : test x.state x.cert ys = true
      · simp [e,p] at h
        simpa using ih h
      simp [e,p] at h

def needs (t : Trail) (rs : List Row) :=
  (rs.flatMap (asks t.anchor)).all fun e => decide (e ∈ t.code.map Node.state)

theorem reject_trail {t : Trail} {rs : List Row} {a b : ℕ}
    {θ : ℕ → ℝ} {s : ℝ} {p : ℕ → P}
    (ck : check a b rs) (use : needs t rs)
    (valid : ∀ e ∈ t.input, Holds θ e) (small : s ≤ ((a:ℝ)/b)^2)
    (hit : ∀ r ∈ rs, incidence p θ t.anchor s r) : False := by
  apply reject_paths (steps:=t.code) ck _ valid small hit
  obtain ⟨db,h⟩ := Option.isSome_iff_exists.mp t.valid
  rw [pathCheck,h]
  simp [suffix h]
  simpa [needs] using use
#print axioms reject_trail
end DiskCover.AngleDag
