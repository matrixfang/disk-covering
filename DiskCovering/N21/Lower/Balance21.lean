import DiskCovering.N21.Lower.Mechanics21
import DiskCovering.N21.Exact.E21Polys
import DiskCovering.Optimization.QuadraticElimination

namespace Cover21
open DiskCover DiskCover.SparseSOS Finset
noncomputable section

private def zExt (z : Z) (u : ℕ) : ℝ :=
  if h : u < 173 then z ⟨u, h⟩ else 1

private def addTermQuad : TermF → QuadForm → QuadForm
  | .const c, q => addSymQ 173 173 c q
  | .var c u, q => addSymQ u.val 173 c q
  | .prod c u v, q => addSymQ u.val v.val c q

private theorem evalQ_addTermQuad (z : Z) (t : TermF) (q : QuadForm) :
    evalQ (zExt z) (addTermQuad t q) = evalTermF z t + evalQ (zExt z) q := by
  cases t with
  | const c =>
    simp only [addTermQuad, evalQ_addSymQ, evalTermF, castCoeff_eq, zExt,
      show ¬ (173 < 173) by decide, dite_false, mul_one]
  | var c u =>
    simp only [addTermQuad, evalQ_addSymQ, evalTermF, castCoeff_eq, zExt,
      u.isLt, dite_true, show ¬ (173 < 173) by decide, dite_false, mul_one]
  | prod c u v =>
    simp only [addTermQuad, evalQ_addSymQ, evalTermF, castCoeff_eq, zExt,
      u.isLt, v.isLt, dite_true]

private def polyToQuad (p : PolyF) : QuadForm :=
  p.foldl (fun q t => addTermQuad t q) []

private theorem evalQ_foldl_terms (z : Z) (ts : PolyF) (acc : QuadForm) :
    evalQ (zExt z) (ts.foldl (fun q t => addTermQuad t q) acc) =
      evalQ (zExt z) acc + evalPolyFRight z ts := by
  induction ts generalizing acc with
  | nil => simp [evalPolyFRight]
  | cons t ts ih =>
    simp only [List.foldl_cons, evalPolyFRight, ih, evalQ_addTermQuad]
    ring

private theorem evalQ_polyToQuad (z : Z) (p : PolyF) :
    evalQ (zExt z) (polyToQuad p) = evalPolyF z p := by
  rw [polyToQuad, evalQ_foldl_terms, evalQ, zero_add, evalPolyF_eq_right]

private def coordIdx (u : ℕ) : Option ℕ :=
  if u < 92 then some u else if u = 92 then some 173 else none

private def coordVal (z : Z) (u : ℕ) : ℝ :=
  match coordIdx u with
  | some idx => zExt z idx
  | none => 0

private theorem X_eq_coordVal_fin (p : Fin 47) :
    X p.val = (coordVal solution (2 * p.val), coordVal solution (2 * p.val + 1)) := by
  fin_cases p <;> rfl

private theorem X_eq_coordVal {p : ℕ} (hp : p ≤ 46) :
    X p = (coordVal solution (2 * p), coordVal solution (2 * p + 1)) :=
  X_eq_coordVal_fin ⟨p, by omega⟩

private def disp (Y : Frame) (k : ℕ) : ℝ :=
  if k < 92 then
    if k % 2 = 0 then (Y (k / 2) - X (k / 2)).1 else (Y (k / 2) - X (k / 2)).2
  else 0

private theorem Y_sub_X_eq_disp {Y : Frame} (pin : Y 46 = X 46) {p : ℕ} (hp : p ≤ 46) :
    Y p - X p = (disp Y (2 * p), disp Y (2 * p + 1)) := by
  by_cases hlt : p < 46
  · have h1 : 2 * p < 92 := by omega
    have h2 : 2 * p + 1 < 92 := by omega
    have hm0 : (2 * p) % 2 = 0 := by omega
    have hd0 : (2 * p) / 2 = p := by omega
    have hm1 : (2 * p + 1) % 2 = 1 := by omega
    have hd1 : (2 * p + 1) / 2 = p := by omega
    ext <;> simp [disp, h1, h2, hm0, hd0, hm1, hd1]
  · have hp46 : p = 46 := by omega
    subst hp46
    ext <;> simp [disp, pin]

private abbrev BilinForm := List (ℕ × QuadForm)

private def evalBilin (z : Z) (δ : ℕ → ℝ) : BilinForm → ℝ
  | [] => 0
  | (k, q) :: rest => (-2 : ℝ) * evalQ (zExt z) q * δ k + evalBilin z δ rest

private def insertBilinQ (k u v : ℕ) (c : ℤ) : BilinForm → BilinForm
  | [] => [(k, addSymQ u v c [])]
  | (k', q') :: rest =>
    if k == k' then (k', addSymQ u v c q') :: rest
    else if k < k' then (k, addSymQ u v c []) :: (k', q') :: rest
    else (k', q') :: insertBilinQ k u v c rest

private theorem evalBilin_insertBilinQ (z : Z) (δ : ℕ → ℝ) (k u v : ℕ) (c : ℤ) (acc : BilinForm) :
    evalBilin z δ (insertBilinQ k u v c acc) =
      (-2 : ℝ) * ((c : ℝ) * zExt z u * zExt z v) * δ k + evalBilin z δ acc := by
  induction acc with
  | nil =>
    simp only [insertBilinQ, evalBilin, evalQ_addSymQ, evalQ]
    ring
  | cons hd rest ih =>
    rcases hd with ⟨k', q'⟩
    unfold insertBilinQ
    split
    · rename_i heq
      simp only [beq_iff_eq] at heq; subst heq
      simp only [evalBilin, evalQ_addSymQ]
      ring
    · split
      · simp only [evalBilin, evalQ_addSymQ, evalQ]
        ring
      · simp only [evalBilin, ih]
        ring

private def addBilinCoord (k coordU w : ℕ) (c : ℤ) (acc : BilinForm) : BilinForm :=
  if k < 92 then
    match coordIdx coordU with
    | some idx => insertBilinQ k idx w c acc
    | none => acc
  else acc

private theorem evalBilin_addBilinCoord (Y : Frame) (k coordU w : ℕ) (hw : w < 173)
    (c : ℤ) (acc : BilinForm) :
    evalBilin solution (disp Y) (addBilinCoord k coordU w c acc) =
      (-2 : ℝ) * ((c : ℝ) * coordVal solution coordU * solution ⟨w, hw⟩) * disp Y k +
        evalBilin solution (disp Y) acc := by
  unfold addBilinCoord
  by_cases hk : k < 92
  · simp only [hk, ite_true]
    unfold coordVal
    cases hidx : coordIdx coordU with
    | none => simp
    | some idx =>
      simp only [evalBilin_insertBilinQ, zExt, hw, dite_true]
  · simp only [hk, ite_false, disp, mul_zero, zero_add]

private def addRodBilin (i : Fin 68) (acc : BilinForm) : BilinForm :=
  let a := (ends i).1
  let b := (ends i).2
  let w := 93 + i.val
  let acc1 := addBilinCoord (2 * a) (2 * a) w 1
    (addBilinCoord (2 * a) (2 * b) w (-1)
      (addBilinCoord (2 * b) (2 * a) w (-1)
        (addBilinCoord (2 * b) (2 * b) w 1 acc)))
  addBilinCoord (2 * a + 1) (2 * a + 1) w 1
    (addBilinCoord (2 * a + 1) (2 * b + 1) w (-1)
      (addBilinCoord (2 * b + 1) (2 * a + 1) w (-1)
        (addBilinCoord (2 * b + 1) (2 * b + 1) w 1 acc1)))

private theorem ends_le46 (i : Fin 68) : (ends i).1 ≤ 46 ∧ (ends i).2 ≤ 46 := by
  revert i; decide +kernel

private theorem evalBilin_addRod (Y : Frame) (pin : Y 46 = X 46) (i : Fin 68) (acc : BilinForm) :
    evalBilin solution (disp Y) (addRodBilin i acc) =
      weight i * loss (vec X i) (vec Y i) + evalBilin solution (disp Y) acc := by
  have hab := ends_le46 i
  have hw : 93 + i.val < 173 := by omega
  have hdiff : vec Y i - vec X i = (Y (ends i).1 - X (ends i).1) - (Y (ends i).2 - X (ends i).2) := by
    unfold vec; abel
  unfold addRodBilin
  simp only [evalBilin_addBilinCoord Y _ _ (93 + i.val) hw, Int.cast_one, Int.cast_neg]
  unfold weight wi loss
  rw [hdiff, Y_sub_X_eq_disp pin hab.1, Y_sub_X_eq_disp pin hab.2]
  unfold vec
  rw [X_eq_coordVal hab.1, X_eq_coordVal hab.2]
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

private def subArcBilin (j : Fin 12) (acc : BilinForm) : BilinForm :=
  let p := 20 + j.val
  let w := 161 + j.val
  addBilinCoord (2 * p) (2 * p) w (-1)
    (addBilinCoord (2 * p + 1) (2 * p + 1) w (-1) acc)

private theorem evalBilin_subArc (Y : Frame) (pin : Y 46 = X 46) (j : Fin 12) (acc : BilinForm) :
    evalBilin solution (disp Y) (subArcBilin j acc) =
      -(radial j * loss (arc X j) (arc Y j)) + evalBilin solution (disp Y) acc := by
  have hp : 20 + j.val ≤ 46 := by omega
  have hw : 161 + j.val < 173 := by omega
  unfold subArcBilin
  simp only [evalBilin_addBilinCoord Y _ _ (161 + j.val) hw, Int.cast_neg, Int.cast_one]
  unfold radial li loss arc
  rw [Y_sub_X_eq_disp pin hp, X_eq_coordVal hp]
  simp only [dot]
  ring

private theorem sum_fin_eq_list {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := rfl

private theorem foldl_rods_eq (Y : Frame) (pin : Y 46 = X 46) (is : List (Fin 68)) (acc : BilinForm) :
    evalBilin solution (disp Y) (is.foldl (fun b i => addRodBilin i b) acc) =
      (is.map fun i => weight i * loss (vec X i) (vec Y i)).sum + evalBilin solution (disp Y) acc := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalBilin_addRod Y pin]
    ring

private theorem foldl_arcs_eq (Y : Frame) (pin : Y 46 = X 46) (js : List (Fin 12)) (acc : BilinForm) :
    evalBilin solution (disp Y) (js.foldl (fun b j => subArcBilin j b) acc) =
      -(js.map fun j => radial j * loss (arc X j) (arc Y j)).sum + evalBilin solution (disp Y) acc := by
  induction js generalizing acc with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalBilin_subArc Y pin]
    ring

private def totalBilin : BilinForm :=
  (List.finRange 12).foldl (fun b j => subArcBilin j b)
    ((List.finRange 68).foldl (fun b i => addRodBilin i b) [])

private def checkBilinEntry (p : ℕ × QuadForm) : Bool :=
  if hk : p.1 < 92 then
    decide (p.2 = polyToQuad (fPoly ⟨81 + p.1, by omega⟩))
  else false

private theorem totalBilin_ok : totalBilin.all checkBilinEntry = true := by
  decide +kernel

private theorem evalBilin_zero_of_ok (δ : ℕ → ℝ) {bs : BilinForm}
    (ok : bs.all checkBilinEntry = true) : evalBilin solution δ bs = 0 := by
  induction bs with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, q⟩
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rcases ok with ⟨hk_ok, hrest⟩
    dsimp only [checkBilinEntry] at hk_ok
    split at hk_ok
    · rename_i hk
      rw [decide_eq_true_eq] at hk_ok
      have hq : evalQ (zExt solution) q = 0 := by
        rw [hk_ok, evalQ_polyToQuad, eval_fPoly]
        exact congrFun root.2 ⟨81 + k, by omega⟩
      simp only [evalBilin, hq, ih hrest]
      ring
    · simp at hk_ok

theorem equilibrium (Y : Frame) (pin : Y 46 = X 46) :
    ∑ i, weight i * loss (vec X i) (vec Y i) =
    ∑ j, radial j * loss (arc X j) (arc Y j) := by
  have hzero : evalBilin solution (disp Y) totalBilin = 0 :=
    evalBilin_zero_of_ok (disp Y) totalBilin_ok
  unfold totalBilin at hzero
  rw [foldl_arcs_eq Y pin, foldl_rods_eq Y pin, evalBilin] at hzero
  rw [sum_fin_eq_list, sum_fin_eq_list]
  linarith

end
end Cover21
