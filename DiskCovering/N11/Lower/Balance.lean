import DiskCovering.N11.Exact.Frame
import DiskCovering.N11.Exact.Polys11
import DiskCovering.Optimization.QuadraticElimination

namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real Cover11 DiskCover.SparseSOS Finset
noncomputable section

private def zExt11 (z : Z) (u : ℕ) : ℝ :=
  if h : u < 110 then z ⟨u, h⟩ else 1

private def addTermQuad11 : TermF11 → QuadForm → QuadForm
  | .const c, q => addSymQ 110 110 c q
  | .var c u, q => addSymQ u.val 110 c q
  | .prod c u v, q => addSymQ u.val v.val c q

private theorem evalQ_addTermQuad11 (z : Z) (t : TermF11) (q : QuadForm) :
    evalQ (zExt11 z) (addTermQuad11 t q) = evalTermF11 z t + evalQ (zExt11 z) q := by
  cases t with
  | const c =>
    simp only [addTermQuad11, evalQ_addSymQ, evalTermF11, castCoeff11_eq, zExt11,
      show ¬ (110 < 110) by decide, dite_false, mul_one]
  | var c u =>
    simp only [addTermQuad11, evalQ_addSymQ, evalTermF11, castCoeff11_eq, zExt11,
      u.isLt, dite_true, show ¬ (110 < 110) by decide, dite_false, mul_one]
  | prod c u v =>
    simp only [addTermQuad11, evalQ_addSymQ, evalTermF11, castCoeff11_eq, zExt11,
      u.isLt, v.isLt, dite_true]

private def polyToQuad11 (p : PolyF11) : QuadForm :=
  p.foldl (fun q t => addTermQuad11 t q) []

private theorem evalQ_foldl_terms11 (z : Z) (ts : PolyF11) (acc : QuadForm) :
    evalQ (zExt11 z) (ts.foldl (fun q t => addTermQuad11 t q) acc) =
      evalQ (zExt11 z) acc + evalPolyFRight11 z ts := by
  induction ts generalizing acc with
  | nil => simp [evalPolyFRight11]
  | cons t ts ih =>
    simp only [List.foldl_cons, evalPolyFRight11, ih, evalQ_addTermQuad11]
    ring

private theorem evalQ_polyToQuad11 (z : Z) (p : PolyF11) :
    evalQ (zExt11 z) (polyToQuad11 p) = evalPolyF11 z p := by
  rw [polyToQuad11, evalQ_foldl_terms11, evalQ, zero_add, evalPolyF11_eq_right]

private def nodalCoordIdx (p d : ℕ) : Option ℕ :=
  if p < 6 then some (2 * p + d)
  else if p == 6 then if d == 0 then some 110 else none
  else if p < 17 then some (2 * p - 2 + d)
  else if p < 19 then none
  else if p ≤ 30 then some (2 * p - 6 + d)
  else none

private def nodalCoordVal (z : Z) (p d : ℕ) : ℝ :=
  match nodalCoordIdx p d with
  | some idx => zExt11 z idx
  | none => 0

private theorem nodal_eq_coordVal_fin (z : Z) (p : Fin 31) (h17 : p.val ≠ 17) (h18 : p.val ≠ 18) :
    nodal (candidate z) p.val = (nodalCoordVal z p.val 0, nodalCoordVal z p.val 1) := by
  fin_cases p <;> first | rfl | contradiction

private theorem nodal_eq_coordVal (z : Z) {p : ℕ} (hp : p ≤ 30) (h17 : p ≠ 17) (h18 : p ≠ 18) :
    nodal (candidate z) p = (nodalCoordVal z p 0, nodalCoordVal z p 1) :=
  nodal_eq_coordVal_fin z ⟨p, by omega⟩ h17 h18

private def dispIdx (p d : ℕ) : Option ℕ :=
  if p < 6 then some (2 * p + d)
  else if p == 6 then none
  else if p < 17 then some (2 * p - 2 + d)
  else if p < 19 then none
  else if p ≤ 30 then some (2 * p - 6 + d)
  else none

private def dispPoint (k : ℕ) : ℕ :=
  if k < 12 then k / 2 else if k < 32 then k / 2 + 1 else k / 2 + 3

private def disp11 (z : Z) (Y : Frame11) (k : ℕ) : ℝ :=
  if k < 56 then
    let δ := delta (candidate z) Y (dispPoint k)
    if k % 2 == 0 then δ.1 else δ.2
  else 0

private def dispVal (z : Z) (Y : Frame11) (p d : ℕ) : ℝ :=
  match dispIdx p d with
  | some k => disp11 z Y k
  | none => 0

private theorem delta_eq_dispVal_fin (z : Z) {Y : Frame11} (fix : Y.rim 6 = (candidate z).rim 6)
    (p : Fin 31) (h17 : p.val ≠ 17) (h18 : p.val ≠ 18) :
    delta (candidate z) Y p.val = (dispVal z Y p.val 0, dispVal z Y p.val 1) := by
  fin_cases p <;> first
    | (ext <;> rfl)
    | contradiction
    | (ext <;> simp [delta, nodal, dispVal, dispIdx, fix])

private theorem delta_eq_dispVal (z : Z) {Y : Frame11} (fix : Y.rim 6 = (candidate z).rim 6)
    {p : ℕ} (hp : p ≤ 30) (h17 : p ≠ 17) (h18 : p ≠ 18) :
    delta (candidate z) Y p = (dispVal z Y p 0, dispVal z Y p 1) :=
  delta_eq_dispVal_fin z fix ⟨p, by omega⟩ h17 h18

private abbrev BilinForm := List (ℕ × QuadForm)

private def evalBilin11 (z : Z) (δ : ℕ → ℝ) : BilinForm → ℝ
  | [] => 0
  | (k, q) :: rest => (-2 : ℝ) * evalQ (zExt11 z) q * δ k + evalBilin11 z δ rest

private def insertBilinQ (k u v : ℕ) (c : ℤ) : BilinForm → BilinForm
  | [] => [(k, addSymQ u v c [])]
  | (k', q') :: rest =>
    if k == k' then (k', addSymQ u v c q') :: rest
    else if k < k' then (k, addSymQ u v c []) :: (k', q') :: rest
    else (k', q') :: insertBilinQ k u v c rest

private theorem evalBilin_insertBilinQ (z : Z) (δ : ℕ → ℝ) (k u v : ℕ) (c : ℤ) (acc : BilinForm) :
    evalBilin11 z δ (insertBilinQ k u v c acc) =
      (-2 : ℝ) * ((c : ℝ) * zExt11 z u * zExt11 z v) * δ k + evalBilin11 z δ acc := by
  induction acc with
  | nil =>
    simp only [insertBilinQ, evalBilin11, evalQ_addSymQ, evalQ]
    ring
  | cons hd rest ih =>
    rcases hd with ⟨k', q'⟩
    unfold insertBilinQ
    split
    · rename_i heq
      simp only [beq_iff_eq] at heq; subst heq
      simp only [evalBilin11, evalQ_addSymQ]
      ring
    · split
      · simp only [evalBilin11, evalQ_addSymQ, evalQ]
        ring
      · simp only [evalBilin11, ih]
        ring

private def addBilinTerm (pDisp dDisp pCoord dCoord w : ℕ) (c : ℤ) (acc : BilinForm) : BilinForm :=
  match dispIdx pDisp dDisp with
  | some k =>
    match nodalCoordIdx pCoord dCoord with
    | some idx => insertBilinQ k idx w c acc
    | none => acc
  | none => acc

private theorem evalBilin_addBilinTerm (z : Z) (Y : Frame11)
    (pDisp dDisp pCoord dCoord w : ℕ) (hw : w < 110) (c : ℤ) (acc : BilinForm) :
    evalBilin11 z (disp11 z Y) (addBilinTerm pDisp dDisp pCoord dCoord w c acc) =
      (-2 : ℝ) * ((c : ℝ) * nodalCoordVal z pCoord dCoord * z ⟨w, hw⟩) * dispVal z Y pDisp dDisp +
        evalBilin11 z (disp11 z Y) acc := by
  unfold addBilinTerm dispVal nodalCoordVal
  cases hdisp : dispIdx pDisp dDisp with
  | none => simp
  | some k =>
    cases hcoord : nodalCoordIdx pCoord dCoord with
    | none => simp
    | some idx =>
      simp only [evalBilin_insertBilinQ, zExt11, hw, dite_true]

private def wtIdx (i : Fin 51) : Option ℕ :=
  if i.val < 42 then some (57 + i.val)
  else if i.val < 48 then none
  else some (51 + i.val)

private theorem wt_eq_wtIdx (z : Z) (i : Fin 51) :
    wt z i = match wtIdx i with | some w => zExt11 z w | none => 0 := by
  fin_cases i <;> rfl

private theorem wtIdx_lt110 {i : Fin 51} {w : ℕ} (h : wtIdx i = some w) : w < 110 := by
  revert i w; decide +kernel

private theorem active_node_valid {i : Fin 51} {w : ℕ} (h : wtIdx i = some w) :
    node i ≤ 30 ∧ node i ≠ 17 ∧ node i ≠ 18 := by
  revert i w; decide +kernel

private theorem vec_eq_nodal_sub (X : Frame11) (i : Fin 51) :
    X.vec i = nodal X (node i) - nodal X (20 + (dst i).val) := by
  have h : node i < 20 := (by decide +kernel : ∀ i : Fin 51, node i < 20) i
  have c : nodal X (20 + (dst i).val) = X.center (dst i) := by
    simp [nodal, show ¬ 20 + (dst i).val < 9 by omega, Nat.mod_eq_of_lt (dst i).isLt]
  rw [c]
  unfold Frame11.vec nodal
  simp only [ite_eq_left h]

private def addRodBilin11 (i : Fin 51) (acc : BilinForm) : BilinForm :=
  match wtIdx i with
  | none => acc
  | some w =>
    let a := node i
    let b := 20 + (dst i).val
    let acc1 := addBilinTerm a 0 a 0 w 1
      (addBilinTerm a 0 b 0 w (-1)
        (addBilinTerm b 0 a 0 w (-1)
          (addBilinTerm b 0 b 0 w 1 acc)))
    addBilinTerm a 1 a 1 w 1
      (addBilinTerm a 1 b 1 w (-1)
        (addBilinTerm b 1 a 1 w (-1)
          (addBilinTerm b 1 b 1 w 1 acc1)))

private theorem evalBilin_addRod11 (z : Z) (Y : Frame11) (fix : Y.rim 6 = (candidate z).rim 6)
    (i : Fin 51) (acc : BilinForm) :
    evalBilin11 z (disp11 z Y) (addRodBilin11 i acc) =
      wt z i * loss ((candidate z).vec i) (Y.vec i) + evalBilin11 z (disp11 z Y) acc := by
  rw [wt_eq_wtIdx]
  unfold addRodBilin11
  cases hw_opt : wtIdx i with
  | none => simp
  | some w =>
    have hw : w < 110 := wtIdx_lt110 hw_opt
    have ha := active_node_valid hw_opt
    have hb : 20 + (dst i).val ≤ 30 ∧ 20 + (dst i).val ≠ 17 ∧ 20 + (dst i).val ≠ 18 := by omega
    simp only [evalBilin_addBilinTerm z Y _ _ _ _ w hw, zExt11, hw, dite_true,
      Int.cast_one, Int.cast_neg]
    unfold loss
    rw [vec_delta, vec_eq_nodal_sub (candidate z) i,
      nodal_eq_coordVal z ha.1 ha.2.1 ha.2.2, nodal_eq_coordVal z hb.1 hb.2.1 hb.2.2,
      delta_eq_dispVal z fix ha.1 ha.2.1 ha.2.2, delta_eq_dispVal z fix hb.1 hb.2.1 hb.2.2]
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring

private def lamIdx (j : Fin 9) : Option ℕ :=
  if j.val < 6 then some (102 + j.val)
  else if j.val == 6 then none
  else some (101 + j.val)

private theorem lam_eq_lamIdx (z : Z) (j : Fin 9) :
    lam z j = match lamIdx j with | some w => zExt11 z w | none => 0 := by
  fin_cases j <;> rfl

private theorem lamIdx_lt110 {j : Fin 9} {w : ℕ} (h : lamIdx j = some w) : w < 110 := by
  revert j w; decide +kernel

private def subArcBilin11 (j : Fin 9) (acc : BilinForm) : BilinForm :=
  match lamIdx j with
  | none => acc
  | some w =>
    addBilinTerm j.val 0 j.val 0 w (-1)
      (addBilinTerm j.val 1 j.val 1 w (-1) acc)

private theorem evalBilin_subArc11 (z : Z) (Y : Frame11) (fix : Y.rim 6 = (candidate z).rim 6)
    (j : Fin 9) (acc : BilinForm) :
    evalBilin11 z (disp11 z Y) (subArcBilin11 j acc) =
      -(lam z j * loss ((candidate z).rim j) (Y.rim j)) + evalBilin11 z (disp11 z Y) acc := by
  rw [lam_eq_lamIdx]
  unfold subArcBilin11
  cases hw_opt : lamIdx j with
  | none => simp
  | some w =>
    have hw : w < 110 := lamIdx_lt110 hw_opt
    have hj : j.val ≤ 30 ∧ j.val ≠ 17 ∧ j.val ≠ 18 := by omega
    have hrimX : (candidate z).rim j = nodal (candidate z) j.val := by simp [nodal, j.isLt]
    have hrimD : Y.rim j - (candidate z).rim j = delta (candidate z) Y j.val := by
      simp [delta, nodal, j.isLt]
    simp only [evalBilin_addBilinTerm z Y _ _ _ _ w hw, zExt11, hw, dite_true,
      Int.cast_neg, Int.cast_one]
    unfold loss
    rw [hrimD, hrimX, nodal_eq_coordVal z hj.1 hj.2.1 hj.2.2,
      delta_eq_dispVal z fix hj.1 hj.2.1 hj.2.2]
    simp only [dot]
    ring

private theorem sum_fin_eq_list {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := rfl

private theorem foldl_rods11_eq (z : Z) (Y : Frame11) (fix : Y.rim 6 = (candidate z).rim 6)
    (is : List (Fin 51)) (acc : BilinForm) :
    evalBilin11 z (disp11 z Y) (is.foldl (fun b i => addRodBilin11 i b) acc) =
      (is.map fun i => wt z i * loss ((candidate z).vec i) (Y.vec i)).sum +
        evalBilin11 z (disp11 z Y) acc := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalBilin_addRod11 z Y fix]
    ring

private theorem foldl_arcs11_eq (z : Z) (Y : Frame11) (fix : Y.rim 6 = (candidate z).rim 6)
    (js : List (Fin 9)) (acc : BilinForm) :
    evalBilin11 z (disp11 z Y) (js.foldl (fun b j => subArcBilin11 j b) acc) =
      -(js.map fun j => lam z j * loss ((candidate z).rim j) (Y.rim j)).sum +
        evalBilin11 z (disp11 z Y) acc := by
  induction js generalizing acc with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalBilin_subArc11 z Y fix]
    ring

private def totalBilin11 : BilinForm :=
  (List.finRange 9).foldl (fun b j => subArcBilin11 j b)
    ((List.finRange 51).foldl (fun b i => addRodBilin11 i b) [])

private def checkBilinEntry11 (p : ℕ × QuadForm) : Bool :=
  if hk : p.1 < 56 then
    decide (p.2 = polyToQuad11 (fPoly11 ⟨53 + p.1, by omega⟩))
  else false

private theorem totalBilin11_ok : totalBilin11.all checkBilinEntry11 = true := by
  decide +kernel

private theorem evalBilin11_zero_of_ok {z : Z} (h : Root z) (δ : ℕ → ℝ) {bs : BilinForm}
    (ok : bs.all checkBilinEntry11 = true) : evalBilin11 z δ bs = 0 := by
  induction bs with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, q⟩
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rcases ok with ⟨hk_ok, hrest⟩
    dsimp only [checkBilinEntry11] at hk_ok
    split at hk_ok
    · rename_i hk
      rw [decide_eq_true_eq] at hk_ok
      have hq : evalQ (zExt11 z) q = 0 := by
        rw [hk_ok, evalQ_polyToQuad11, eval_fPoly11]
        exact congrFun h.2 ⟨53 + k, by omega⟩
      simp only [evalBilin11, hq, ih hrest]
      ring
    · simp at hk_ok

theorem equilibrium {z : Z} (h : Root z) (Y : Frame11) (fix : Y.rim 6 = (candidate z).rim 6) :
    (∑ i, wt z i * loss ((candidate z).vec i) (Y.vec i)) =
    ∑ j, lam z j * loss ((candidate z).rim j) (Y.rim j) := by
  have hzero : evalBilin11 z (disp11 z Y) totalBilin11 = 0 :=
    evalBilin11_zero_of_ok h (disp11 z Y) totalBilin11_ok
  unfold totalBilin11 at hzero
  rw [foldl_arcs11_eq z Y fix, foldl_rods11_eq z Y fix, evalBilin11] at hzero
  rw [sum_fin_eq_list, sum_fin_eq_list]
  linarith

end
end DiskCover.Plantri.Grid
