import DiskCovering.N21.Classification.Digits
import DiskCovering.N21.Classification.Probe

namespace DiskCover.Probe

inductive ProbeTree
  | split (p : I) (w : ℕ) (c0 c1 c2 c3 c4 : ProbeTree)
  | leaf (ia ib iv c1 c2 c3 : ℕ)

abbrev ProbeEnv := List (ℕ × Fin 5 × I)

def lookupProbe : ProbeEnv → ℕ → Option (Fin 5 × I)
  | [], _ => none
  | (id, dp) :: rest, k => if id == k then some dp else lookupProbe rest k

def checkProbe (l h : ℤ) (env : ProbeEnv) : ProbeTree → Bool
  | .split p w c0 c1 c2 c3 c4 =>
    decide (Valid l h p) &&
    checkProbe l h ((w, 0, p) :: env) c0 &&
    checkProbe l h ((w, 1, p) :: env) c1 &&
    checkProbe l h ((w, 2, p) :: env) c2 &&
    checkProbe l h ((w, 3, p) :: env) c3 &&
    checkProbe l h ((w, 4, p) :: env) c4
  | .leaf ia ib iv c1 c2 c3 =>
    match lookupProbe env ia, lookupProbe env ib, lookupProbe env iv with
    | some (da, pa), some (db, pb), some (dv, pv) =>
      decide (da = dv) && decide (db = dv) && decide (Clash pa pb pv c1 c2 c3)
    | _, _, _ => false

def EnvHolds (z : Layout 5) (env : ProbeEnv) : Prop :=
  ∀ id d p, lookupProbe env id = some (d, p) → Hit (z d) p

private theorem envHolds_cons {z : Layout 5} {env : ProbeEnv}
    (henv : EnvHolds z env) {w : ℕ} {d : Fin 5} {p : I} (hp : Hit (z d) p) :
    EnvHolds z ((w, d, p) :: env) := by
  intro id d' p' hlook
  unfold lookupProbe at hlook
  split at hlook
  · cases hlook
    exact hp
  · exact henv id d' p' hlook

private theorem refuteProbe_aux {l h : ℤ} {z : Layout 5} (cov : Cover l h z) :
    ∀ (t : ProbeTree) {env : ProbeEnv}, EnvHolds z env → checkProbe l h env t = true → False
  | .split p w c0 c1 c2 c3 c4, env, henv, ok => by
    simp only [checkProbe, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨hv, ok0, ok1, ok2, ok3, ok4⟩
    exact split5 cov p hv
      (fun h0 => refuteProbe_aux cov c0 (envHolds_cons henv h0) ok0)
      (fun h1 => refuteProbe_aux cov c1 (envHolds_cons henv h1) ok1)
      (fun h2 => refuteProbe_aux cov c2 (envHolds_cons henv h2) ok2)
      (fun h3 => refuteProbe_aux cov c3 (envHolds_cons henv h3) ok3)
      (fun h4 => refuteProbe_aux cov c4 (envHolds_cons henv h4) ok4)
  | .leaf ia ib iv c1 c2 c3, env, henv, ok => by
    unfold checkProbe at ok
    cases ha : lookupProbe env ia with
    | none => simp [ha] at ok
    | some pa_pair =>
      rcases pa_pair with ⟨da, pa⟩
      cases hb : lookupProbe env ib with
      | none => simp [ha, hb] at ok
      | some pb_pair =>
        rcases pb_pair with ⟨db, pb⟩
        cases hv : lookupProbe env iv with
        | none => simp [ha, hb, hv] at ok
        | some pv_pair =>
          rcases pv_pair with ⟨dv, pv⟩
          simp only [ha, hb, hv, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at ok
          rcases ok with ⟨hda, hdb, hcl⟩
          rw [hda] at ha
          rw [hdb] at hb
          exact clash (henv ia dv pa ha) (henv ib dv pb hb) (henv iv dv pv hv) c1 c2 c3 hcl

def initProbeEnv (p0 p1 p2 p3 p4 : I) : ProbeEnv :=
  [(0, 0, p0), (1, 1, p1), (2, 2, p2), (3, 3, p3), (4, 4, p4)]

theorem refuteProbe5 {l h : ℤ} {z : Layout 5} {p0 p1 p2 p3 p4 : I}
    (cov : Cover l h z)
    (v0 : Hit (z 0) p0) (v1 : Hit (z 1) p1) (v2 : Hit (z 2) p2)
    (v3 : Hit (z 3) p3) (v4 : Hit (z 4) p4)
    (t : ProbeTree) (ok : checkProbe l h (initProbeEnv p0 p1 p2 p3 p4) t = true) : False := by
  have henv : EnvHolds z (initProbeEnv p0 p1 p2 p3 p4) := by
    refine envHolds_cons ?_ v0
    refine envHolds_cons ?_ v1
    refine envHolds_cons ?_ v2
    refine envHolds_cons ?_ v3
    refine envHolds_cons ?_ v4
    intro _ _ _ h; simp [lookupProbe] at h
  exact refuteProbe_aux cov t henv ok

end DiskCover.Probe

namespace DiskCover.ProbeCode
open Lean Meta DiskCover.Probe

def signed (n : Nat) : Int := if n % 2 = 0 then (n / 2 : Nat) else -((n / 2 + 1 : Nat) : Int)

private def rawIntExpr (z : Int) : Expr :=
  if z ≥ 0 then
    mkApp (mkConst ``Int.ofNat) (mkRawNatLit z.toNat)
  else
    mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-z - 1).toNat)

private def rawPtExpr (x y : Int) : Expr :=
  let intTy := mkConst ``Int
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) intTy intTy (rawIntExpr x) (rawIntExpr y)

partial def decodeProbeExpr (ns : Array Nat) : Nat → Nat → Option (Expr × Nat)
  | idx, curV =>
    if h : idx < ns.size then
      let tag := ns[idx]
      if tag == 0 then
        if idx + 3 < ns.size then
          let p := rawPtExpr (signed ns[idx + 1]!) (signed ns[idx + 2]!)
          let w := ns[idx + 3]!
          match decodeProbeExpr ns (idx + 4) w with
          | none => none
          | some (c0, idx1) =>
          match decodeProbeExpr ns idx1 w with
          | none => none
          | some (c1, idx2) =>
          match decodeProbeExpr ns idx2 w with
          | none => none
          | some (c2, idx3) =>
          match decodeProbeExpr ns idx3 w with
          | none => none
          | some (c3, idx4) =>
          match decodeProbeExpr ns idx4 w with
          | none => none
          | some (c4, idx5) =>
            some (mkApp7 (mkConst ``ProbeTree.split) p (mkRawNatLit w) c0 c1 c2 c3 c4, idx5)
        else none
      else
        let a := tag - 1
        if a == 0 then
          if idx + 5 < ns.size then
            let e := mkApp6 (mkConst ``ProbeTree.leaf)
              (mkRawNatLit ns[idx + 1]!) (mkRawNatLit ns[idx + 2]!) (mkRawNatLit curV)
              (mkRawNatLit ns[idx + 3]!) (mkRawNatLit ns[idx + 4]!) (mkRawNatLit ns[idx + 5]!)
            some (e, idx + 6)
          else none
        else
          let e := mkApp6 (mkConst ``ProbeTree.leaf)
            (mkRawNatLit (a - 1)) (mkRawNatLit curV) (mkRawNatLit curV)
            (mkRawNatLit 1) (mkRawNatLit 1) (mkRawNatLit 0)
          some (e, idx + 1)
    else none

elab "probeTree%" s:str : term => do
  let ns := DiskCover.Digits.numbers s.getString
  let some (tExpr, endIdx) := decodeProbeExpr ns 0 0
    | throwError "invalid probeTree stream"
  if endIdx != ns.size then
    throwError "trailing data in probeTree stream"
  let covE ← Elab.Term.elabTerm (mkIdent `cov) none
  let v0E  ← Elab.Term.elabTerm (mkIdent `v0) none
  let v1E  ← Elab.Term.elabTerm (mkIdent `v1) none
  let v2E  ← Elab.Term.elabTerm (mkIdent `v2) none
  let v3E  ← Elab.Term.elabTerm (mkIdent `v3) none
  let v4E  ← Elab.Term.elabTerm (mkIdent `v4) none
  let fn ← Meta.mkAppM ``refuteProbe5 #[covE, v0E, v1E, v2E, v3E, v4E, tExpr]
  let fnTy ← Meta.inferType fn
  let .forallE _ okTy _ _ := fnTy
    | throwError "unexpected refuteProbe5 type"
  let okProof ← Elab.Term.elabTerm (← `(by decide +kernel)) (some okTy)
  return mkApp fn okProof

end DiskCover.ProbeCode
