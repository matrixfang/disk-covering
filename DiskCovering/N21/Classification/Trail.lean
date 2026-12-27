import DiskCovering.N21.Classification.AngleProjection
import Lean

namespace DiskCover.AngleDag
open ProofDag LocalProjection Plantri.Grid

structure Program where
  input : List Bound
  code : List (Node Bound ℕ)
  anchor : ℕ

structure Trail extends Program where
  valid : (execute (verify input) [] code).isSome

def certify (p : Program) (h : (execute (verify p.input) [] p.code).isSome) : Trail := ⟨p,h⟩

open Lean in
elab "certify_kernel%" "(" pStx:term ")" : term => do
  let pE ← Elab.Term.elabTerm pStx (some (mkConst ``Program))
  let hProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp2 (mkConst ``certify) pE hProof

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

def needs (t : Trail) (rs : List Row) : Bool :=
  let states := t.code.map Node.state
  (rs.flatMap (asks t.anchor)).all fun e => memBounds e states

theorem reject_trail {t : Trail} {rs : List Row} {a b : ℕ}
    {θ : ℕ → ℝ} {s : ℝ} {p : ℕ → P}
    (ck : check a b rs) (use : needs t rs)
    (valid : ∀ e ∈ t.input, Holds θ e) (small : s ≤ ((a:ℝ)/b)^2)
    (hit : ∀ r ∈ rs, incidence p θ t.anchor s r) : False := by
  apply reject_paths (steps:=t.code) ck _ valid small hit
  obtain ⟨db,h⟩ := Option.isSome_iff_exists.mp t.valid
  rw [pathCheck,h]
  simp only [suffix h, List.append_nil, List.all_eq_true, decide_eq_true_eq, List.mem_reverse]
  simpa only [needs, List.all_eq_true, memBounds_iff] using use

theorem reject_trail_uninflated {t : Trail} {rs : List Row} {a b : ℕ}
    {θ : ℕ → ℝ} {s : ℝ} {p : ℕ → P}
    (ck : checkUninflated a b rs) (use : needs t rs)
    (valid : ∀ e ∈ t.input, Holds θ e) (small : s ≤ ((a:ℝ)/b)^2)
    (hit : ∀ r ∈ rs, incidence p θ t.anchor s r) : False := by
  apply reject_paths_uninflated (steps:=t.code) ck _ valid small hit
  obtain ⟨db,h⟩ := Option.isSome_iff_exists.mp t.valid
  rw [pathCheck,h]
  simp only [suffix h, List.append_nil, List.all_eq_true, decide_eq_true_eq, List.mem_reverse]
  simpa only [needs, List.all_eq_true, memBounds_iff] using use
end DiskCover.AngleDag
