import DiskCovering.N11.Exact.Polys11
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Lean

namespace Cover11.Newton
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev I := Fin 110
abbrev Row := List (I × ℤ)

private def intEqZero (z : ℤ) : Bool :=
  match z with
  | .ofNat 0 => true
  | _ => false

def insertRow (k : I) (c : ℤ) : Row → Row
  | [] => if intEqZero c then [] else [(k, c)]
  | (k', c') :: rest =>
    if Nat.beq k.val k'.val then
      if intEqZero (c + c') then rest else (k', c + c') :: rest
    else if Nat.blt k.val k'.val then
      if intEqZero c then (k', c') :: rest else (k, c) :: (k', c') :: rest
    else
      (k', c') :: insertRow k c rest

private theorem intEqZero_iff (z : ℤ) : intEqZero z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      simp only [intEqZero, Bool.false_eq_true, false_iff]
      intro h; injection h with h'; exact Nat.succ_ne_zero k h'
  | negSucc n => simp [intEqZero]

def addTermJac (num : BinTree11 ℤ) (scale : ℤ) : TermF11 → Row → Row
  | .const _, r => r
  | .var c u, r => insertRow u (c * scale) r
  | .prod c u v, r =>
    insertRow u (c * num.getD 0 v.val) (insertRow v (c * num.getD 0 u.val) r)

def polyJac (num : BinTree11 ℤ) (scale : ℤ) (p : PolyF11) : Row :=
  p.foldl (fun r t => addTermJac num scale t r) []

noncomputable def evalR (scale : ℝ) (x : Z) : Row → ℝ
  | [] => 0
  | (k, c) :: r => ((c : ℝ) / scale) * x k + evalR scale x r

private theorem evalR_insertRow (scale : ℝ) (w : Z) (k : I) (c : ℤ) (r : Row) :
    evalR scale w (insertRow k c r) = ((c : ℝ) / scale) * w k + evalR scale w r := by
  induction r with
  | nil =>
    unfold insertRow
    split
    · rename_i h; rw [intEqZero_iff] at h; simp [h, evalR]
    · simp [evalR]
  | cons hd rest ih =>
    rcases hd with ⟨k', c'⟩
    unfold insertRow
    split
    · rename_i heq
      have hk : k = k' := Fin.ext (Nat.beq_eq.mp heq)
      subst hk
      split
      · rename_i hsum
        rw [intEqZero_iff] at hsum
        have hc : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hsum
        simp only [evalR]
        have hcomb : (c : ℝ) / scale * w k + (c' : ℝ) / scale * w k =
            ((c : ℝ) + (c' : ℝ)) / scale * w k := by ring
        rw [hc, zero_div, zero_mul] at hcomb
        linarith
      · simp only [evalR, Int.cast_add]
        ring
    · split
      · split
        · rename_i hc0; rw [intEqZero_iff] at hc0; simp [hc0, evalR]
        · simp [evalR]
      · simp only [evalR, ih]
        ring

noncomputable def jac (i : I) : Row := polyJac numTree11 (10^88) (fPoly11 i)

noncomputable def J : Z →ₗ[ℝ] Z where
  toFun x i := evalR (10^88) x (jac i)
  map_add' x z := by
    ext i
    change evalR (10^88) (x + z) (jac i) = evalR (10^88) x (jac i) + evalR (10^88) z (jac i)
    induction jac i with
    | nil => simp [evalR]
    | cons a r ih => rcases a with ⟨k, c⟩; simp only [evalR, Pi.add_apply, ih]; ring
  map_smul' t x := by
    ext i
    change evalR (10^88) (t • x) (jac i) = t * evalR (10^88) x (jac i)
    induction jac i with
    | nil => simp [evalR]
    | cons a r ih => rcases a with ⟨k, c⟩; simp only [evalR, Pi.smul_apply, smul_eq_mul, ih]; ring

theorem coord (w : Z) (i : I) : |w i| ≤ ‖w‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i

theorem term_error {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (j k : I) :
    |x j * x k - z j * z k - mid k * (x j - z j) - mid j * (x k - z k)| ≤
      2 / 10^65 * ‖x - z‖ := by
  have h1 := mul_le_mul (hx k) (coord (x - z) j) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (hz j) (coord (x - z) k) (abs_nonneg _) (by norm_num)
  simp only [Pi.sub_apply, ← abs_mul] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2]

-- 1. Residual bound at 88-digit midpoint
private def evalTermInt (num : BinTree11 ℤ) : TermF11 → ℤ
  | .const c => c * 10^176
  | .var c u => c * num.getD 0 u.val * 10^88
  | .prod c u v => c * num.getD 0 u.val * num.getD 0 v.val

private def evalPolyIntRight (num : BinTree11 ℤ) : PolyF11 → ℤ
  | [] => 0
  | t :: ts => evalTermInt num t + evalPolyIntRight num ts

private theorem evalTermF_mid (t : TermF11) :
    evalTermF11 mid t = (evalTermInt numTree11 t : ℝ) / 10^176 := by
  cases t with
  | const c =>
    simp only [evalTermF11, evalTermInt, castCoeff11_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  | var c u =>
    simp only [evalTermF11, evalTermInt, castCoeff11_eq, mid, ← numTree11_eq u,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  | prod c u v =>
    simp only [evalTermF11, evalTermInt, castCoeff11_eq, mid, ← numTree11_eq u, ← numTree11_eq v,
      Int.cast_mul]
    ring

private theorem evalPolyFRight_mid (p : PolyF11) :
    evalPolyFRight11 mid p = (evalPolyIntRight numTree11 p : ℝ) / 10^176 := by
  induction p with
  | nil => simp [evalPolyFRight11, evalPolyIntRight]
  | cons t ts ih =>
    simp only [evalPolyFRight11, evalPolyIntRight, evalTermF_mid, ih, Int.cast_add]
    ring

private noncomputable def checkResiduals : Bool :=
  (List.finRange 110).all fun i =>
    Nat.ble (evalPolyIntRight numTree11 (fPoly11 i)).natAbs (10^101)

private def ResidualGuarantee : Prop :=
  ∀ i : I, (evalPolyIntRight numTree11 (fPoly11 i)).natAbs ≤ 10^101

private theorem mkResidualGuarantee (h : checkResiduals = true) : ResidualGuarantee :=
  fun i => Nat.le_of_ble_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

open Lean in
local elab "residual11_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkResidualGuarantee) p

private theorem residual_int_ok : ResidualGuarantee := residual11_kernel%

theorem residual : ‖F mid‖ ≤ 1 / 10^75 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs, ← eval_fPoly11 mid i, evalPolyF11_eq_right, evalPolyFRight_mid]
  have hchk := residual_int_ok i
  have hint : |evalPolyIntRight numTree11 (fPoly11 i)| ≤ (10^101 : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hreal : |(evalPolyIntRight numTree11 (fPoly11 i) : ℝ)| ≤ (10 : ℝ)^101 := by
    exact_mod_cast hint
  rw [abs_div, show |(10 : ℝ)^176| = (10 : ℝ)^176 by norm_num]
  linarith

-- 2. Quadratic Taylor remainder and Jacobian truncation weight
private def termQuadWeight : TermF11 → ℕ
  | .prod c _ _ => c.natAbs
  | _ => 0

private def polyQuadWeight : PolyF11 → ℕ
  | [] => 0
  | t :: ts => termQuadWeight t + polyQuadWeight ts

private theorem term_rem_bound {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (t : TermF11) (r : Row) :
    |(evalTermF11 x t - evalTermF11 z t) + evalR (10^88) (x - z) r -
      evalR (10^88) (x - z) (addTermJac numTree11 (10^88) t r)| ≤
      (termQuadWeight t : ℝ) * (2 / 10^65 * ‖x - z‖) := by
  cases t with
  | const c =>
    simp [evalTermF11, addTermJac, termQuadWeight]
  | var c u =>
    have heq : (evalTermF11 x (.var c u) - evalTermF11 z (.var c u)) + evalR (10^88) (x - z) r -
        evalR (10^88) (x - z) (addTermJac numTree11 (10^88) (.var c u) r) = 0 := by
      simp only [evalTermF11, addTermJac, evalR_insertRow, castCoeff11_eq, Pi.sub_apply,
        Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    rw [heq, abs_zero]
    simp [termQuadWeight]
  | prod c u v =>
    have heq : (evalTermF11 x (.prod c u v) - evalTermF11 z (.prod c u v)) + evalR (10^88) (x - z) r -
        evalR (10^88) (x - z) (addTermJac numTree11 (10^88) (.prod c u v) r) =
        (c : ℝ) * (x u * x v - z u * z v - mid v * (x u - z u) - mid u * (x v - z v)) := by
      simp only [evalTermF11, addTermJac, evalR_insertRow, castCoeff11_eq, Pi.sub_apply,
        mid, ← numTree11_eq u, ← numTree11_eq v, Int.cast_mul]
      ring
    rw [heq, abs_mul]
    have habs : |(c : ℝ)| = (c.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs]
    simpa only [termQuadWeight] using
      mul_le_mul_of_nonneg_left (term_error hx hz u v) (Nat.cast_nonneg c.natAbs)

private theorem poly_rem_bound {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (ts : PolyF11) (r : Row) :
    |(evalPolyFRight11 x ts - evalPolyFRight11 z ts) + evalR (10^88) (x - z) r -
      evalR (10^88) (x - z) (ts.foldl (fun acc t => addTermJac numTree11 (10^88) t acc) r)| ≤
      (polyQuadWeight ts : ℝ) * (2 / 10^65 * ‖x - z‖) := by
  induction ts generalizing r with
  | nil => simp [evalPolyFRight11, polyQuadWeight]
  | cons t ts ih =>
    let r' := addTermJac numTree11 (10^88) t r
    have hsplit :
        (evalPolyFRight11 x (t :: ts) - evalPolyFRight11 z (t :: ts)) + evalR (10^88) (x - z) r -
          evalR (10^88) (x - z) ((t :: ts).foldl (fun acc s => addTermJac numTree11 (10^88) s acc) r) =
        ((evalTermF11 x t - evalTermF11 z t) + evalR (10^88) (x - z) r - evalR (10^88) (x - z) r') +
        ((evalPolyFRight11 x ts - evalPolyFRight11 z ts) + evalR (10^88) (x - z) r' -
          evalR (10^88) (x - z) (ts.foldl (fun acc s => addTermJac numTree11 (10^88) s acc) r')) := by
      simp only [evalPolyFRight11, List.foldl_cons, r']
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 := term_rem_bound hx hz t r
    have h2 := ih r'
    dsimp only [r'] at h2 ⊢
    simp only [polyQuadWeight, Nat.cast_add, add_mul]
    linarith

private def QuadWeightGuarantee : Prop :=
  ∀ i : I, 2 * polyQuadWeight (fPoly11 i) ≤ 24

private theorem mkQuadWeightGuarantee
    (h : ((List.finRange 110).all fun k => Nat.ble (2 * polyQuadWeight (fPoly11 k)) 24) = true) :
    QuadWeightGuarantee :=
  fun i => Nat.le_of_ble_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

open Lean in
local elab "quadWeight11_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkQuadWeightGuarantee) p

private theorem quadWeight_le : QuadWeightGuarantee := quadWeight11_kernel%

theorem remainder {x z : Z} (hx : x ∈ box) (hz : z ∈ box) :
    ‖F x - F z - J (x - z)‖ ≤ 1 / 10^55 * ‖x - z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |F x i - F z i - evalR (10^88) (x - z) (jac i)| ≤ _
  rw [← eval_fPoly11 x i, ← eval_fPoly11 z i, evalPolyF11_eq_right, evalPolyF11_eq_right]
  have hrem := poly_rem_bound hx hz (fPoly11 i) []
  simp only [evalR, add_zero] at hrem
  unfold jac polyJac
  have hqw : (2 : ℝ) * (polyQuadWeight (fPoly11 i) : ℝ) ≤ 24 := by exact_mod_cast quadWeight_le i
  have hnn : 0 ≤ ‖x - z‖ := norm_nonneg _
  refine hrem.trans ?_
  have hmul : (polyQuadWeight (fPoly11 i) : ℝ) * (2 / 10^65 * ‖x - z‖) =
      (2 * (polyQuadWeight (fPoly11 i) : ℝ)) * (1 / 10^65 * ‖x - z‖) := by ring
  rw [hmul]
  nlinarith

-- 3. 6-digit truncated Jacobian & 3-digit packed approximate inverse (32-bit integer arithmetic)
private def S82 : ℤ := 10^82

private noncomputable def num6Tree : BinTree11 ℤ := (.node (-404609) (.node (914489) (.node (378542) (.node (-914490) (.node (989492) (.node (-378543) (.node (49754) .empty .empty) (.node (28677) .empty .empty)) (.node (0) (.node (12811) .empty .empty) .empty)) (.node (315881) (.node (0) (.node (32750) .empty .empty) (.node (10668) .empty .empty)) (.node (298369) (.node (12811) .empty .empty) .empty))) (.node (-677250) (.node (378542) (.node (598608) (.node (27952) .empty .empty) (.node (19849) .empty .empty)) (.node (-673612) (.node (3322) .empty .empty) .empty)) (.node (-315882) (.node (-598609) (.node (3637) .empty .empty) (.node (15813) .empty .empty)) (.node (27493) (.node (13205) .empty .empty) .empty)))) (.node (-378543) (.node (-989493) (.node (220065) (.node (0) (.node (26411) .empty .empty) (.node (28677) .empty .empty)) (.node (673611) (.node (2934) .empty .empty) .empty)) (.node (-378543) (.node (694424) (.node (34625) .empty .empty) (.node (22374) .empty .empty)) (.node (30112) (.node (9762) .empty .empty) .empty))) (.node (677249) (.node (-220066) (.node (0) (.node (19467) .empty .empty) (.node (16027) .empty .empty)) (.node (-298370) (.node (8946) .empty .empty) .empty)) (.node (378542) (.node (-694425) (.node (3322) .empty .empty) (.node (18756) .empty .empty)) (.node (28942) (.node (41419) .empty .empty) .empty))))) (.node (-925584) (.node (-925584) (.node (144584) (.node (-582750) (.node (529412) (.node (30112) .empty .empty) (.node (41419) .empty .empty)) (.node (355787) (.node (9762) .empty .empty) .empty)) (.node (-306040) (.node (-94837) (.node (27952) .empty .empty) (.node (10668) .empty .empty)) (.node (144387) (.node (8023) .empty .empty) .empty))) (.node (735753) (.node (-582750) (.node (-892522) (.node (32750) .empty .empty) (.node (16027) .empty .empty)) (.node (764706) (.node (6878) .empty .empty) .empty)) (.node (116366) (.node (-94837) (.node (2934) .empty .empty) (.node (15813) .empty .empty)) (.node (28942) (.node (8946) .empty .empty) .empty)))) (.node (-404609) (.node (735753) (.node (-306040) (.node (-615812) (.node (34625) .empty .empty) (.node (56917) .empty .empty)) (.node (355787) (.node (3637) .empty .empty) .empty)) (.node (-61775) (.node (-615812) (.node (26411) .empty .empty) (.node (18756) .empty .empty)) (.node (49754) (.node (6878) .empty .empty) .empty))) (.node (144584) (.node (-61775) (.node (-272978) (.node (19467) .empty .empty) (.node (22374) .empty .empty)) (.node (764706) (.node (13205) .empty .empty) .empty)) (.node (116366) (.node (149428) (.node (8023) .empty .empty) .empty) (.node (27493) (.node (56917) .empty .empty) .empty))))))

private noncomputable def checkNum6Tree : Bool :=
  (List.finRange 110).all fun i =>
    intEqZero (num6Tree.getD 0 i.val - (numTree11.getD 0 i.val) / S82)

private def Num6Guarantee : Prop :=
  ∀ i : I, num6Tree.getD 0 i.val = (numTree11.getD 0 i.val) / S82

private theorem mkNum6Guarantee (h : checkNum6Tree = true) : Num6Guarantee := by
  intro i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  rw [intEqZero_iff] at hi
  omega

open Lean in
local elab "num6_11_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkNum6Guarantee) p

private theorem num6Tree_eq : Num6Guarantee := num6_11_kernel%

private theorem mid_sub_num6 (i : I) :
    |mid i - (((num6Tree.getD 0 i.val : ℤ) : ℝ) / 10^6)| ≤ 1 / 10^6 := by
  rw [mid, ← numTree11_eq i, num6Tree_eq i]
  let N := numTree11.getD 0 i.val
  have hpos : (0 : ℤ) < S82 := by decide
  have hdiv := Int.mul_ediv_add_emod N S82
  have hr0 : (0 : ℝ) ≤ ((N % S82 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg N hpos.ne'
  have hr1 : ((N % S82 : ℤ) : ℝ) ≤ (S82 : ℝ) := by exact_mod_cast (Int.emod_lt_of_pos N hpos).le
  have hcast : (N : ℝ) = (S82 : ℝ) * ((N / S82 : ℤ) : ℝ) + ((N % S82 : ℤ) : ℝ) := by
    exact_mod_cast hdiv.symm
  have hgap : (N : ℝ) / 10^88 - ((N / S82 : ℤ) : ℝ) / 10^6 = ((N % S82 : ℤ) : ℝ) / 10^88 := by
    rw [hcast]; norm_num [S82]; ring
  have hg0 : (0 : ℝ) ≤ ((N % S82 : ℤ) : ℝ) / 10^88 := div_nonneg hr0 (by positivity)
  have hg1 : ((N % S82 : ℤ) : ℝ) / 10^88 ≤ 1 / 10^6 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10^88)]
    refine hr1.trans ?_
    norm_num [S82]
  rw [abs_le]
  constructor <;> linarith

private noncomputable def jac6 (i : I) : Row := polyJac num6Tree (10^6) (fPoly11 i)

private theorem term_jac6_diff (u : Z) (t : TermF11) (r88 r6 : Row) :
    |(evalR (10^88) u (addTermJac numTree11 (10^88) t r88) - evalR (10^88) u r88) -
      (evalR (10^6) u (addTermJac num6Tree (10^6) t r6) - evalR (10^6) u r6)| ≤
      (termQuadWeight t : ℝ) * (2 / 10^6 * ‖u‖) := by
  cases t with
  | const c =>
    simp [addTermJac, termQuadWeight]
  | var c k =>
    have heq : (evalR (10^88) u (addTermJac numTree11 (10^88) (.var c k) r88) - evalR (10^88) u r88) -
        (evalR (10^6) u (addTermJac num6Tree (10^6) (.var c k) r6) - evalR (10^6) u r6) = 0 := by
      simp only [addTermJac, evalR_insertRow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    rw [heq, abs_zero]
    simp [termQuadWeight]
  | prod c k l =>
    have heq : (evalR (10^88) u (addTermJac numTree11 (10^88) (.prod c k l) r88) - evalR (10^88) u r88) -
        (evalR (10^6) u (addTermJac num6Tree (10^6) (.prod c k l) r6) - evalR (10^6) u r6) =
        (c : ℝ) * ((mid l - ((num6Tree.getD 0 l.val : ℤ) : ℝ) / 10^6) * u k +
          (mid k - ((num6Tree.getD 0 k.val : ℤ) : ℝ) / 10^6) * u l) := by
      simp only [addTermJac, evalR_insertRow, mid, ← numTree11_eq k, ← numTree11_eq l, Int.cast_mul]
      ring
    rw [heq, abs_mul]
    have habs : |(c : ℝ)| = (c.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs]
    have h1 := mul_le_mul (mid_sub_num6 l) (coord u k) (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul (mid_sub_num6 k) (coord u l) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h1 h2
    have hsum : |(mid l - ((num6Tree.getD 0 l.val : ℤ) : ℝ) / 10^6) * u k +
        (mid k - ((num6Tree.getD 0 k.val : ℤ) : ℝ) / 10^6) * u l| ≤ 2 / 10^6 * ‖u‖ :=
      (abs_add_le _ _).trans (by linarith)
    simpa only [termQuadWeight] using
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg c.natAbs)

private theorem poly_jac6_diff (u : Z) (ts : PolyF11) (r88 r6 : Row) :
    |(evalR (10^88) u (ts.foldl (fun acc t => addTermJac numTree11 (10^88) t acc) r88) - evalR (10^88) u r88) -
      (evalR (10^6) u (ts.foldl (fun acc t => addTermJac num6Tree (10^6) t acc) r6) - evalR (10^6) u r6)| ≤
      (polyQuadWeight ts : ℝ) * (2 / 10^6 * ‖u‖) := by
  induction ts generalizing r88 r6 with
  | nil => simp [polyQuadWeight]
  | cons t ts ih =>
    let r88' := addTermJac numTree11 (10^88) t r88
    let r6' := addTermJac num6Tree (10^6) t r6
    have hsplit :
        (evalR (10^88) u ((t :: ts).foldl (fun acc s => addTermJac numTree11 (10^88) s acc) r88) - evalR (10^88) u r88) -
          (evalR (10^6) u ((t :: ts).foldl (fun acc s => addTermJac num6Tree (10^6) s acc) r6) - evalR (10^6) u r6) =
        ((evalR (10^88) u r88' - evalR (10^88) u r88) - (evalR (10^6) u r6' - evalR (10^6) u r6)) +
        ((evalR (10^88) u (ts.foldl (fun acc s => addTermJac numTree11 (10^88) s acc) r88') - evalR (10^88) u r88') -
          (evalR (10^6) u (ts.foldl (fun acc s => addTermJac num6Tree (10^6) s acc) r6') - evalR (10^6) u r6')) := by
      simp only [List.foldl_cons, r88', r6']
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 := term_jac6_diff u t r88 r6
    have h2 := ih r88' r6'
    dsimp only [r88', r6'] at h2 ⊢
    simp only [polyQuadWeight, Nat.cast_add, add_mul]
    linarith

private theorem J_sub_jac6 (u : Z) (i : I) :
    |J u i - evalR (10^6) u (jac6 i)| ≤ 24 / 10^6 * ‖u‖ := by
  have h := poly_jac6_diff u (fPoly11 i) [] []
  simp only [evalR, sub_zero] at h
  change |J u i - evalR (10^6) u (jac6 i)| ≤ _ at h
  have hqw : (2 : ℝ) * (polyQuadWeight (fPoly11 i) : ℝ) ≤ 24 := by exact_mod_cast quadWeight_le i
  have hnn : 0 ≤ ‖u‖ := norm_nonneg u
  refine h.trans ?_
  nlinarith

open Lean Meta in
private def decodeBase46 (s : String) : Array Nat := Id.run do
  let mut buf := #[]
  let mut a := 0
  let mut m := 1
  for c in s.toUTF8.data do
    let x := c.toNat
    let u := x - (if x < 35 then 33 else if x < 93 then 34 else 35)
    a := a + (u % 46) * m
    if u < 46 then
      buf := buf.push a; a := 0; m := 1
    else m := 46 * m
  return buf

open Lean Meta in
local elab "packedInvTriples11%" s:str : term => do
  let arr := decodeBase46 s.getString
  let natTy := mkConst ``Nat
  let colTreeTy := mkApp (mkConst ``BinTree11) natTy
  let mut cols : Array Expr := Array.mkEmpty 110
  for j in [:110] do
    let mut ts : Array Expr := Array.mkEmpty 37
    for t in [:37] do
      ts := ts.push (mkRawNatLit arr[j * 37 + t]!)
    cols := cols.push (buildBinTreeExpr11 natTy ts 0 1)
  return buildBinTreeExpr11 colTreeTy cols 0 1

private noncomputable def invTripleForest : BinTree11 (BinTree11 ℕ) := packedInvTriples11% "}qrx}s]Q)Rc}lcdhR)cfSY}kh|(txg{Zc[Q)VveSZagW)[qp[ftp~(u]~z|ycR)TX]]~T|~(d}VTxxX}(X]bY~We{(_Vv{~gxQ)UYrf`va~(bf]fdPoS)wZfrqlm~(qQ]jdWQ}(~TXs[ps{(xwQa[akQ){XmXkzvP)s``y_^nP)mZp_zt]S)gxe}ewc}(jecaiwmP)vz[k^RbP)reZv{^]Q)eSwjpQZQ)P[q|RxS{(W|X|jwuU)l`kTQVnU)fl_Qx~yy(y~TlnmX|(Ygin{kzT)ZQrh{cyQ)SX~hSYq|(}{nWg[}P)WwaieaTP)tzk`t{lP)s[x[|y{P)x}mWPuiR)vYlwfmRV)|^^QS|Yx(TlmZnu|P)wSsw]odY)_qretpSQ)axd`aRUQ)QzPjazZ|(coafcsY{(}uhvPvvw(u]xu{}xS)S[gTf^nP)Ydr|hl_S)rYtXRhu{(wwdp{zzy(n_tW`Y]x(cevi|SiQ){pcjlSWP)}kWd]ZeP)r^ugh`zS)Ux}fwvt|(oUgVc^nP)zcl]iSWP)lUW|gSnQ)`~QSglwQ)zmq~bXxy(pf^TRg~W)nxXVeivV)sqc}xciv(U`XZTpP{({UjbPdRW)]~[u~RgR)wivdWx`z(]WZ{yRPQ)mwwk]kw~(oYlPdtdP)nSqb}y{P)h^]uUWt}(QUoj~izn(i~YcypkZ)~l_apQ}Q)S}`gS_my(qd^iccbw(bspn`QaY)o]f~cYQR)vYkc{uqY)|WodwywV)^~tdZuRQ)[YyRjqTw(U{U[nbrR)nty]qRsQ)slV~|iQ[)sT[VjQVW)|S]{~~]R)leSSf[qQ)^iRTznoP)ouyvZuyz(cen`v`nT)PolqjY^Q)qio`q]gQ)xuvZx~RP)sRk{vkfP)c}PSVxnX)mzpZ`dby(iQ[iRhrx(jqyzZZi[)xf^_Y`qW)diuZ^Puy(UhRpP{Z~(_~UWQxpU)dkX_r]sP)cn`|~dcR)bS[migZQ)YaaW{y{P)QVqqqYWx(XnXnoYon(Roj}^sm[)mxXR^n[R)xz~YWYsy(mR`|y]yv(zjb[QiQY)SdiXp^PR)gcrys[rY)VWgUYRQW)dpmyiy^P)}[zaX_ov(iQV]wkkR)qr]xvtuQ)zqpwtke[)l{kqzP[W)QwpallkR)er`hlYQR)pPXVXsnP)_WXYmtr{([~bhdaiT)xxgn^|ZQ)jZwkjrgQ)Vpurr]PP)zaYzctdP)plz[ea}X)RwkZRWlx(PfU][^~x(UTwo`ir])^yeoPjeW)o{^Qnsmy(~kys_wV~(sravRT}U)Slzxw~uP)po|ayq`R)dqX~Zc[Q)Se`U{y{P)ZaR|w{~W)bRxqWv|d)~y{q^Ysy(cYlzhSnQ)WTbWhsm[)TWj~PQz^)oVddvYv~(b|f^u[ZP)bWcdceix(~Q]|a`cy(kPVVVy^P)oTi}elo^)g_p[}lkR)Tne]Zw~~(^hdRuUcz(qV^}{smy(j~anexyQ)ZiZ{go^Q)WSaRWsnP)X~ntYaiT)qY`^`tr{(^YWYhtdP)qUQhr]PP)Wrq_jrgQ)}Yoob|ZQ)qar`^^~x(zvx[UjeW){oQtga}X)m^^{bi^v(x~WZWWlx(Wzum_pkX)odeRXmfR)UX|hanxy(^cqmwcVQ)U^mkp}i~(WXVZUpeP)PawY|y{P)en}`_czW)]}rx}_ZV)YoemY_my(qlZgt{`Q)tyvxSqkZ)YikaUhp^)jdsRsj|~({~l^Zgx~(WfhnW[dy(YTwxzxgy(qgVTwtRQ)dZm[wWe^)ShqjscrR)nenX|Vm~(SVue|g_z(yrmr`sry(djTtkWmQ)jPfqYW~P)gjzPynoP)k|d_l`nT)pfcXPuyz(hr_uzkfP)R_q}w~RP)R|jUq]gQ)gX^WoY^Q)luYpThrx(ZRfT_`qW)lYUgXxnX)t]sgWhhv(WURqddby(fmlzr_vW)i]T}XecR)dPbuP_az(SogwxZSQ)^r~lhlm~(aggsvkfP)iUZ`|y{P)[~vlT`w}(olyZlPP|(rlxT^odY)wPgqg[qQ)RZhl|{Yx(adq[QwSy(Rc]cvq`R)l[Yrui]R)kR}mm^m[)Sih^QpwW)V[}Td~xS)|V|m^{_x(xiX~Zl_S)YydTSnhQ)b~fjxzP_)}u]{sklX){fr[_]`R)Qorr`yQQ)RTtr^ZeP)b]]gPwt|(fsypv`zS)zoZy`lwQ)gq]YhSnQ)hsSmiSWP)]tap`^nP)TaracivV)e~nwPpP{(kkf~`Xxy(yXUekj^Z)owf`|f~W)qt}Pejty(k{QrX^W~(kcuvXc|T)T[}j{flP)cf}XpTWR)qqyzc|ZQ)[zUc{y{P)XuvYdd^P)T{TakzSP)RSbhRagW)b_UpSeoQ)ix^Pzkh|(Qxk^rr_{(rzSjiupQ)Tbh{VZ{Q)uaY}utqW)xlhdqhqT)VcqY]hxQ)Wj|TsV{z(vYQ~`PoS)P|XrWnhQ)W^[fkxiX)b{VmpTUU)Yk`VsYQR)wpSXaU_Q)X~_l`^nP)ukn]lwc}(RmiaRu]S)|kklkQZQ)`Z^|{^]Q)phpt^RbP)^Q_|fwmP)ZV]p~UnU)^~mRlmX|(ycn`QxS{(dj[bwcRW)xeQngwuU)^^ScnT~{(~dX|iby~(g~}nxR}S)iytVr]sP)fX^hatzQ)bdiVlVTQ)j~Ta{y{P)Utvr|yVS)p]RdlkUW)hhrwqqVt(tzc|mbTR)SwSgwUzT)zX~j_tlU)w|YVnSd~(sjtpX{eQ)q`RWPXX|(v~^|_nQP)`{rQuhi~(`PmSQmdU)eqerRdo~(Q_cYzs]Q)zs^az}ay(hihXt`YP)_PwedSbR)}qkRvcyQ)WPzxqTpP)hbtPnY^Q)lurjvkfP)T_p^eaa~(cRfZb|ZQ)|ozSRm~P)^trbSe{P)ghdtaiWP)qgZRRYcQ)QPWsyZvQ)ce`^~iRP)k_p^lj|~(TfyP[~nQ)~_[]~UYQ)upc}V{qP)pYZjVhUQ)iqvZr]sP)hkzwUhUQ)T`]q{y{P)fdzpjgqR)]arx}_ZV)rs`cYfwX)lUhQyvYR)]kaRSWpT)kb}gTfaW)ousdsr]~(]`ZZbqqQ)_qT[[_az(lkvb~^iP)qqcQuT|~(W}icqcRW)uSVWu_f|(m}uU~ncQ)bvRujZRx(nR[gbawP)X~]nRhlR)s}hioxyQ)[hTuQQlP)nfdmyncQ)n{b}rTpP)ku|Za^nP)l]||hgZQ)cUZUZ~zP)SbYUvWyP)SyvwXW[P){|_bmbmP)g[VsfdtQ)zp^pj_WQ)hjRy^f}~(otpdZchP)`bQdQuRQ)kjkUhoQR)lRyRQuRQ)bu|wpevP)RhlpclTQ)Yekn{y{P)VWkowkdS)oudxmZrW)^}wiXPfu(fRfPo]Vv(RhX|sZtT)p_z{hjUU)lyc[gip}(Wojmho^Q)~kSRSo}{(waoSqYv~(~afy`fg}(~PtVbUPU)ynpx{xo~(dUTxaZXQ)a}kyVdgy(bwUxwn{~(_a~V}k`w(QZpqQ`]S)QV[WQYoP)YYW|mu|P)VwcPsTpP)bodeSe{P)Szb`WW~P)`d{p_yQQ)`gdcg[}P)`PsQ`^nP)lZhPdtWQ)VR~X]ZXQ)Wvokj_dP)l|SS`^nP)ethjqxVQ)UnseoY^Q)pv`RsTdQ)_V|Rg[}P)y{ktpevP)YkegSe{P)X[^s{y{P)r`ulQbdT)qbrezueZ)TsVm^Phr([lbZX`iR)PfrjydwV){lbs^UgV)fsfd]hz}(XPX~rejQ)yo^}_ps{(fgb]YT_~(tdWYV]n}(rYiPzc_V)Pj]UtwmP)fd_[`sbQ)jmknbV`w(~|ZPmuf~(`R^]pSvt(Rzoome^R)fgRer{lP)SuUWp]gQ)j]{}v~RP)|TQsb|ZQ)ZRa[fX^~(Qelh~|UQ)SklVRm~P)q^Zqdlm~(W{{zqe^R)vy|sbibR)SpsUbip}(p}eriz`~(X}cmRb|R)juPhX{eQ)Sst[m}i~(cr}TTx[Q)]vRu{flP)ljze_fqP)uXnt{y{P)XY_pe[P}(q^[SeW`y(Ruwn]wuU)wloynuWS)mfz[VcPv(l_x[l_r{(dQvmdz^R)SSrzh}]P)eixwb[eR)lhb{UnhQ)ii]aaRn~(WS{v]^Y{(SqdaqR]P)jxtfY|s~(a[lU]o~T)xxn`eoQR)|hTihd[S)~|ZfQ`]S)nwsaP^sP)lQVnw~uP)k~XmT]xP)pTq`omyP)}{gUbizP)f^S_hSzP)~_jVvWyP)wQWhzRPQ)a}|]dXtP)p|[YZ~zP)cwP]yZSQ)zvZqT]xP)z~T}t`|P)s^viyZSQ)t_cqZc[Q)iTh~Yk_Q)X}RdomyP)va]UfdQQ)}b{o{y{P)gPnZtTnS)PYimXPTX)wV[X}bPv(h|`{[yWw(W^v_^wuU)gdqYVWdU)_loaR_R~(fzVgd|ZQ)balWRoq|(waQQysu~(TYUv^Rn~(vxk]oubU)dipRVS]P)xnx^TVYQ)|^Vm|Yny(lwV}`Uw~(zjdhfUXx(v[rSrWPw(YkXnn]sP)nq{sT]xP)zm~_w~uP)`^ZWvWyP)RzcRiSzP)XWse`izP)~PrbomyP)P~kXZ~zP)Y|inT]xP)X~gizRPQ)`]mr{y{P)dqPddXtP)V{QafdQQ)W{~vrpSQ)Z[Z}oQZQ)ktcnxvfQ)jZkXvWyP)]P|Q^RUQ)galp{y{P)R|bQvvQ|(Pf^o[_cw(b`oXwdwV)XXgvUpoR)nRpeTPhr([RV~vhTz(qq{UXqXS)j][qsZ`P)t~z]Q{{R)r}kVXakQ)R]QkY]n}(jXThr`^y(gmZ]YwmP)WnYZoRi~(juiwxzyU)TfuxU~bR)|a^|nr}R)ZsbgUWfR)sPhpr{lP)wkPcy~RP)yzpVr]gQ)xSk`Qm~P)gPqr~|UQ){[}UfX^~(rX`pb|ZQ)[vc^bibR)e[]khz`~(wTb^dlm~(y]a^SeyS)ozfzpe^R)fcvZ`id~(^`|[ZvTP)nqj^q]ZR)emhhUpXQ)bqrjpxVQ)ub_okVTQ)fosQ|y{P)`nwa[RW}(fbvburwy(_YvmqZtT)dbP~shsQ)|WZYcPfu(Wu|mvsw{(hhbQdSnQ)hcjwSW[P)dVxUmejQ)~jcbfbaQ)vWXXcfg}(SccmcP]{(ab`dixo~(h]Pwoco~(^wuo}r`T)[w]byU|Q){jXX^kRR)mR|Z^feQ)Z]pe}XoP)okQosTpP)~mmZnu|P)e~^Vg[}P)tQUb_yQQ)pjwRYW~P)|msdSe{P)TZ|T]ZXQ)Waox_^nP)^Xq|_^nP)Zie^|^]Q)wlsvctWQ)tYSfRQlP)|||qigZQ)Y~js|qlQ){}lesTpP)zZiRZ~zP)ae^YRm~P)`]mr{y{P)pd}_WWt}(dafimdl{(~bspQWpT)iuo]r]ZR)RhphSfwX)jvlyRmQ}(]fb]ya[~(umRgleU|(Z_mvd}gR)regoYRbP)[anutT|~(jghYwZb|(guyag_f|(mRfQZif{(`wZi~YVT)}wk`edQQ)jkhzbVkR)yiPth_zQ)}ftuQQlP)b[^dvTpP)qUhuyncQ)nkgPvWyP)w}kXZ~zP)sjkyhgZQ)QVXxZ^nP)~zncfdtQ)iuT[^f}~(_[SoXW[P)Xw]PelaP)UXhtmbmP)lytaUpXQ)Xc[hthsQ)zyyygo^Q)lRyRQuRQ)Pua]g[}P)YVsyt`|P)Sjsjzy{P)rcywkbc}(uXX[|Thz(hRR{uUzT)jr^sljWR){z[nkqVt(^x}Vi[]|(RwznQ{eQ){}Ug~de~(wp~xpWaR)tZpasZSQ)yWekvhi~(ttQd[Rp{(u}ZSqco~(^SYsqZx}(wgPwpf^T)tY^UQeoQ)cw|]sycR)hYpSgg}Q)os|~qTpP)QsPoxkfP)hnwznY^Q)XfzPSe{P)Xd}YRm~P)VXtWb|ZQ)Q||ddaa~(jkpeyZvQ)Zqalkj|~(b|_jaiWP)y~WPTx~Q)zQetQYcQ)RinvUhbP)c_elQYoP)W[hm|qlQ)d^[nrpSQ)nWoml}PQ)Ti]WRm~P)U[rZ{y{P)zjcksjQ[)zYf{}}ei)q[QXU_nn(ghufZct~(nVf[urnb)Xwhin{YZ)lmlqagYx(z_{yYsi}(dnRW{foq(i}smsXfr(p{fsQotR)p}twkh{h)aZ[|u]SS)nnVsoQb}(^d{s}dVo(j~ht^zmr(fbYri^u~(_udTeqg~(wuxkhSzP)ensPhffY)[xR}`tQx(XPozdvTP)Qv]uaqg~(e]jt]yhR)onVoqxyQ)hnh^mxVo(rae_n^Wa){~ZoiUTa)ku^frQ_i(Qkl|UWpr(yi~r[gz^)Wk]we{cT)jQfUWuqu(ws|v}|UQ)w[X{RSR}(qihbT]UP)woZT}y{P)YYvZYeRY)_gbWbPvd)P_[}fdTr(~d~nUTRP)WmigYgi_){yfjYyhd)`lWkdQpy(fTQyPpS~(PhnfR``t(ZgwcbpTu(WXvysS]R)ws]yS~bd)gnUeU`nR)xbvXzt|}(XQslm^er(UnqThkZu(ySdPoiRP)}r~{]kw~(Wm`taizP)TTb}towW)ow]rucgy(~YxUYm[P)u]Pp[ct~(axh~}aYR)_]_fnupQ)cVrjgrer(tR{nX_T^)pg}WWb^^)gZ[~qQsm(ywzwfgVu(]}eZdhf[)W^q}aTsS)PWqUTjow(x`x[dlTQ)eshYUjk}(^`mfsh]P)kZtu|y{P)ZU_WakXZ)Q}wQTZhg)ebWkkwYp(lkauzfx~(u{p]a]]a)^_[iV{je)Xggiyw}x(Qa]hnmt}(wZ_Q{UPs(jy|cx_ls(izYPV_nR)s^y^}oyf)ywlRs]SS){]Qp|am}(vYUefmkp(v`X[jkss(Z[mtTwy~(QrotoVm~(hebxaizP)PqltqwnX)[Pz{Shrx(UaRtiiWP)kwf~elm~(teYb`ibR)j_SkyZvQ)UqW`xycp(mvmxcTw_){wqtVjw_)dQunUeZk(bRxwjbus(`ZxWpir])X{tbptUT)~}b`tYpv(U[_c]RUQ)v^pvZx^}(e^RWSeXP)d{W}|y{P)iWefq`vw(^mdslzem(UrfjzqPb)z^eyomaR)]_dezYft(ipi_xYpv(iz|yjiXX)w]vbXQqR)_x]cquc^)cl|eksyZ)pZcex[s}(T{WQvX_u(wfj`vWhQ)^b_qnPvR)~WPl{rk_)_|eVUttZ)e{UxfWfR)wmPmh}gR)wynVT]xP)tfg[Y[Wz(Xtj`puxV)RcTiawaQ)mc~zQQSR)P]vSQ}n~(pmcraiWP)dWtVw{W^)U~yulvWs(UZ_tzX_u(p]zwSTPe)l{klfXbZ)fUrWZoYu(qtw|kk[}(lbn]jQTZ)ztbW]vwP)x]thT~US)a[bfT]lQ)X_fozy{P)hvdl]a]s(wZgqxXRc(_loukXWl)~obwTxfS)}Xri{zSn(~qjd~mTq(U}btXwq[)Z}pVazoS)h~ezU|`e)e_nZ{Yqa)cXimmum{(Sgugql~n(^}SWsdjQ)xjw{iV|S)qTj{yXmg)|Sppkdea)pWo`mslS)dkuP}SsS)TQTSv~uP)Yf[}T~Vw(hQr_sQTZ)nhulhejQ)Sd^xz^sR)d}ywmVy}(|Wdectp~(rPtvRVpd)_UvbxmSk(yVYgfmmo(oyZ`phRq)Xy{e~fb`)WsXmW}Po(Q`jWYVo{(uk_ztik`)R]|U~qxP)Vxc{db_T)d`vv{^PR)fhhQzy{P)yhvlQTXv(h}h{ZYli(iSri^oVf)VlrQx~PS)mbnnuSlr(Zi^S`xdt(Rz_UUmPY)bsfWkVYS)zyhp}ac`){h^VU|R^)te^QjeZ|(niuZexwr(tnvX[UYQ)i^wbfUdS)ssejdvmb)bg|zY}w])P^k`~mTS)Rpuq_d[S)hz}zaawP)Pxpswdby(hPPXZ`qW)ru|jzXcQ)obYkoe^R)rllhkz`~(s{YPlj|~(hzxSYTw_)hWVVzrbo(vyS|fbus(XtipRpwi)wouwv{p[)SdS|Ra]s(lz_V`bo|(gQX]oW}[)rXpU[~zP)YZ{`pkdS)veRashsQ)^z_azy{P)Xeein{Yx(xjiwQzSl([ZU]zfi_){yyRelTQ)YRgXYdTr(U]XgW_um(aSfkdnP[)ke]iye{R)t~pX~yl`)}grr_Ve[)VwgkeT]R)_mZwQ[lm(aRp~z^nR)brgmz{qR)~Wsiyrk_)QTaceYn[)vbx|xgZQ)eqqWrpSQ)_UXmcizP)vy]oWdgy(o{ukXpwW)e^}SgupQ)XXaa~aYR)~aZW]ct~(`l~SRm[P)XumfSb^^)Wnh`_gVu(Uzlmcrer(eyT]hzSb){pdYP_T^)Ry|UtdTt(_i`myw^}([jrXxicZ)nsp[vsiP)rhYglp^S)iavv[vkQ)lWwrzy{P)ifk[{d_v(vy_TicZg([}Secrnb)sxQ_yZSQ)jSkbt^nn(wrxeWogi(QXmYZrqS)kwhrQ_bS)vxs}P]Zd)xTp|jn}^)jqnUzotR)xQ_VRdZi(yR^x^[SS)[Ynd{RUS)sxtnvpxb)auj[pyZ_){ffUv|ZQ)vvs^_yQQ)bekyjSzP)scVsutQx(krjVPgfY)Wb[`hxyQ)YfsY^yhR)Tpybbqg~([er[[vTP)P|hUeUTa)VqTs{Vpr(Rs^ogxVo(otxyzqve)vZ~qc^Wa)erSohRZq(lX_XZwo|([_xtZao])q|xmdtdP)TaZ^aSxS)V~|~zRsQ)hjcizy{P)ckuaRWUw(Sqkvnl^i(kp`~~[]a)`XYRQuRQ)Zj^T]wYp(naxZky`k(VTxrvqpz(}azj~c[S)cvndZvrb)b~beWdx])qVyQ{_nR)TTY__TTk(gh{ra[SS)ap{nrm~R)sjqZ`hda)`ZRbdYU^)c{ujYlYQ)k`Twl}PQ)|fo|cizP)n{h~ghrx(j~srWxnX)YbkUqZvQ)[rbt`ibR)uvbiflm~(}jssaiWP)iQhmRjw_)ipacbbus(aamdsycp(|sTrssPd)ww[YYTw_)^mfTSXfr(QuVo~}||(ct[R`wq[)bvXkwkfP)_}QyfbkS)r`rW|yoQ)Vdtlzy{P)Wgzj_cbY)TPS{`Pje)bq}g|^xp(Tyf~{^u~(hztaf~Rb)noRvWPu[)Z[XsYt}r(~zzPV{jQ)n}cuvwit(pel`_{au(lvQjxbfS){]cPWVQ^)Xymdqg|x(_TrV`SPQ)Upc{lr^s(YzTYUt{u(S}tXb{x~([gohy`f~(kinf}qxP)pqeToqtV)vovbyysz(ZvWkbZeP)|uWf~Ur~(s{qlludR)]jXhcXhQ)mrfexfht(rtwQ|eU_)qijcacxZ)ySuj|nsh(vbw`_UZu(zniheh|])[_fWdxYT)Zmr^~vxv(tVfZXW~P)vq{mz`r}(R}}pg[ZP)Q^x[|y{P)heeoq}a[)l~|sQy_j)v]i_u}Wl(pkXws{U~(Rbd{gUzf)na|gfsk_)PuuggjPq(mYRk~a~~(^q|WTZ[r(xVduffcr(nyvQnSZU)QfWW_xQa)vRyk~Y]x(]QT~}PeQ)ryszjqvo(Pi]Qcr^s(U}f^Y]]~(Tr_Y}Wo}(Qrnr]vwP)[a~PY_vW)iXkxbPuy(zyzP^hbP)}~sRcid~(u`t[}a|R)]rYvX~nQ)U|d]aXfr(`aq^oida)n}ckhir])RurW[~`b(]V[w`a]s(|]sfYPl`)Pxtbj]^U)nXkoXYkt(uvVZY~zP)yfwhuY`}(cP^vdXQP)PWZ`|y{P)uYn~~coa)d{Xuwqlv)Yv^ppTSc(P_sdV{g}(cXRZf_Tq)mj_ZlwYf)Y|^olPzh(tehpaWur(tUkx`fUk(^dZ[cTwk(|{u|erjV)jeZ`Vteh)QzbtwbPt(^yXPnPjQ)Ucykdt~g(mwrXk_Rm(Pc]lsRp}(uzwrXjw|(cnqzx~uP)U~krqYi[)|Ud_Rhhv(TrWYYjRP)hyslcip}(}~~^PeyS)Zq}SRx~Q)gS]n}dZk(fSczjpwi)vtyrPtPd)yT]k^kZR(feY^n]il(n[n_[f~g)fnhe[k`W)_p`rpdQo(fv^]_q}P)VeXcj^|{(||csyZl~(`jQo|y{P)gWir[es])Upvp}Zzp)hpRZb{Sn(vb~apQ}Q)i|r||XWl)`T[jdxsl)Q_qgl`_P)x|Pi}q}P)ttQ`u~~h(mt~inqep(ZZhYmtm{(ltlnRZul)Q{zxlfjQ)WebmlSPQ)}{dyr|xm([XnePadp(hZvfRxyQ)c~_~zU|Q)sTybs~uP)cerh[QTZ)pWWug}Vw(oacdntp~(htpcmVy}(x{lSz^sR)olZeoejQ)ngsbkmmo(U[edYgb`)eyY~XVpd)~SSyxWPf(mcdgYnSk(VgtnbdTf)Pm}Q{z[U)fvz_gn~p(}v|Rt`pQ)rs|rxQi|(P{lhrT|~(nTka|y{P)r^T^jlgX)xqhwo`ue)Xdk`XZft(w{dtQYcQ)eQjuVrPb)vcuee}Pc)TsiTl^nP)hP`dxPqP)o]dgtW|q(fZSwnPTv(|[sQZ[s}(Pcs|mhPc){St[PYhQ)YkeWzPqP)etpY^Rct(el|SmPTv(~n{mSwaQ)zRjllbaQ)|TjeR]xP)jnhhauxV)n[vvuZWz(z]]thiWP)uu`uP}n~(Y^UfQQSR)YhZZfwaQ)qzs}}X_u(WSyUmXbZ)S][W{{W^)nzUxlrgo({h`WuvWs(`TzqXw^^)|WgSwjnS)]vsPnopv(^rSQmbaQ)k}zmgip}(hksU_y^P)ScWY|y{P)scuxTVSZ)v`r}}bui)sPltVTlr(e~cj^RxQ)fvkikoVf)w`tg}r`f)nozQmnQP)[ZaYcz{P)gr|oVjWn(uSfze~St(SiWdtdZ|(`{ThP{cf)UgUapVYQ)XnpYeSPQ)][hQWuUr(]kUzcvPt(wfPivxtQ)sfPTThxQ)jvQx_awP)gS~Xx_qW)^aPbbdby(ugvotj|~(oXuXkz`~(ojl}ne^R)XX]oPYcQ)^pcljbus(XQw]~{p[)T|[n^Tw_)f_Tzs]il(ugzVWsbo(gmjxtida)uZ^XZ_ZT)lrX[ZQht(`Wvg}iiQ)na{iRgb}(lSeoY~WP)dcWY|y{P)dYeyZyzw(uSQdTr]k(nSk`X~Rb)[mWm]ntP)z{y}q^xp(PVzpixRu(dlXTzqUP)brfotzeQ)]_W~Vxmd){Sf`v|rZ)_PsuhcfS)wmq~duxt(_lwsef|x(ap^}ow[Q)jWhPi}Y_)`l}P{P|Z)gj}s]SPQ)vnU~gwmP)z[TYPrxP)ncx{Yzsz(gX]aQrtV)T^sx^XhQ)cbhyludR)rxb|~Ur~(zP^p]ZeP)iiha^cxZ)^rnjVUZu(gygvtfht(SV{QtsPd)wZbWreU_)ijxrkiPq(TS}sfxX}(ds|V`Sf^)vf]V~UfP)ejuRvyVS)Qscf{yoQ)a_QX{y{P)`w_XP{{p(xPRjtjfX(oszi{^Tq)soqlkVaP)fPy[]TSc(w^aP^zUk(bi}b{dXP){mvcXZvQ)`VvVpum`)]dozWSbd)RmRYqsjV)Unbeugpj(la_Wh`Pt(puxwpvaQ)~icygVPk)y^^gofvd)jxiucfvP)kzhggXQP)~fXW|~uP)nXiiohhv(ivwYcZi[)o}]}xw~Q)RPzuPeyS){~Xkdip}(_YiePjRP)cqqXzsPd)gYwX`]il(ZR^RwdZk(tRhyQ]Us)]`}~Wpwi){d[if}`b(mXwyR[uz(U`Pshnuj)bUcZX{}~(xhz_ks}T){}^xnmaR)gSXtzy{P)bXYp[U}u(WbgpkZdf(`yyZVUzf)b|bU^RbP)]yfnh}Wl(~gh[kpQr(URXiawmP)~tk`ff`Q)Rniu]tp~(clbyhT[^)fZYdfTZU)vZQo`rqq([jgTeX]x(oTerZhPQ)rxc~qipb)|pigsRk^)Ul{kufqP)jURmPrUP)uk}z_vwP)n[l_uPuy(oh]in_vW)WkWkS~nQ)[rzj}a|R)rqRrcid~(b]ShWhbP)XTU}dir])R[dnVa]s(`aw~[Xfr(d]wune~g)]WVrcida)_Z|qldZk(|bxmUtf|(qxpzghPc){{Q|Rm[P)]frdtfjS)gqmUj_zQ)iapV{y{P)ZaWfQh~w(u^vwdXyn(o_~ykaS[)]^txomaR)QiiVm^`r(ZVdyqUss(^S`|[Q]`)[SwtwnTU)^i_}VUeY)Zbk]ZzaU)~yzhXYoP)uvWQd[{q(QVyys^tZ)xbdpp_]S)zuxktzkY)ansrf_xT)]n{TV|vR)ysc`nQ}Q)nWq{{^iP)TqegVrd{(dQgu~qjT){{dyZ^bQ)trcwxZvQ){duf|fx~(v{ysx~iQ)zlPmSYiY)ejyrRcnv(m`|g^|wx(vYooS]^g)kv{W}yuY)cinjSfwv(zY`upw^}(xX~akYfV)bvpyrpSQ)~d~QQpoR)_lh`XsbQ)gieT|y{P)izY^yaxv(}aetx{gl(b|QlTb{^)[QyW{RZS)}gVW[Pxk(gelulkiq(duvpacX`)}WoXrkWT)}Woeg{YZ)}akhlWyb)Tzob^]b~(Pistvnco(cwvj_r[Z)dnvW|nQR)btTeU}a[)pni[|PQU)lku}`XwS)ecQ_WcrR)ZSx{[RbP)v|Y]Y_az(R^XeVxpU)zPgdwqlQ)|[ohq]ZR)thy|n}i~(zqoPY{qP)exVbiwq[)R_P{wPht(SthkiYpv(QYXlxnuj)Veu}wW}[)wxXqsXkt(omsTQgu{(Y]{dnprW)sodyXsbQ)pb[c~[SS)qbtSvWmQ)}qWg{y{P)wQtbXcj|(Ztj_fWlx(hhiysiqV)oaX|zRgR)vw^j_]tt(uQYweUcz(fyQUyXmS)QkunfrsP)c`vRZqXS)_im}bjdQ)bZ[m}Zx}(t}[Qgony(ih]enRsQ)m`qTarPP)T|u^kW_U)fijtaPXR)pZbybxrR)oXutfz^R)sdlxVsnP)T]x[[{Z~(U^{WTecR)aXdq{UYQ)veRUW{eQ)g}}i]vTP)s_VVSYoP)UmSjdtUT)ZnVtjbo|(vshjX~||(|ta~kj`W)n|Pw|^ZT){uqx_tf|(WrR`tkh|(gnvSuWTS)ir{kaU_Q)`Zz`TTiQ)rljeb|ZQ)qa{o{y{P)urrZUxzW)hkTX^|`e)mWq]|^`r(cu~xb|}Q)UVlcraS[)aUj]fhQW)QgshU`]S)|rSoTdyQ)vbTvY`iR)`nQwXeg{(hP^`zXoP)Zktm[ghV)U}XUz_tZ)|yUtQ|`Q)oqh|tusr(f^ggcfP|(wdeuee^R)S[ktjrgQ)pfR[{^iP)vz[irqjT)R[tczqd{(}dwTz~iQ)PeVh|fx~(jb{gxZvQ)jW_P`^bQ)b~lq`|wx(hvktTzuY)jaj]VYiY)mztUX{cr(jxppYcnv(dVUVWXo`)rduqdRlR)twrroXrq([VSpnY^Q)cY~fSj_~(U|rPflaP)ZevW|y{P)tjixYW|S)bgnmdpYY)sh~qg]tt(VelmvWaR)eu`puiqV)kZ[[|q^U)qqw{iP}~(suixl_zQ)vPndXbt|(se]U[Wh~(ne|szZx}(QyVtuTUU)gXSvUSsQ)cZUcfqqQ)YW]PzShx(fyalbtp~(fpwtf}gR)xfRdpTWR)zwgnVsnP)~wp[~dcR)]y]_V{Z~(jPz_SYoP)dkSt]vTP)jS[uV{eQ)iyYf}UYQ)|zlgY~||(WZeZP_ZT)|nxietUT)]QZxg[uz(c}YVmbo|(bPliY]^U)RpUw|RsQ)ze~ohgu{({Tz|fwaQ)|omRay^P)paZ}usiP)S{a{{y{P)vrfgs]yX)_ry|vtUh)iWZunPxk(eUdo{fvR)s_c^[b{^)Qrg^qlZY)kmljZkuR)ph`YugqR)lyzlpSWP)}ifpe^Y{(YhTYl[b~(mybZ^VlX)g_wXms[Z)WRZVbQSR)gwT~qt]o(Zjksxsw{(VuR]slYS)jQy^bX[R)vdxY[RbP)T}QpuwpU)kRe^y^az(`a}x[{qP)cS`Yo}i~(qac|p]ZR)m}Zt|qlQ)hRwflYpv(hbvUQX}[)t[`rlwq[)XugggdQo(knWbQQht(hsvaWiPc)~kX~}WTS)ary}]j_m(Xr^z|qlQ)}[rUU}z}(t`UPh[ZP)bVZ`|y{P)SXYfaizP)[^TbzRPQ)Wgdl]ct~(QWS{dPg}(Ubwq`ct~(^yv}g_dP)bUkzY`w}(mcQ^_tWQ)tP|Wp}R}(qyqpzqxP)QePYbV}Y)cW[Xsp`P)o_UZgly}(ZbmrclTQ)m^mVUeXP)UzU[vy{P)~dkvet|}(x]cu[Yq|(kXeo}vrP)R`]TSe{P)x`wlSe{P)_}qkoQZQ)^Qn`yncQ)iceoyncQ)X~]TpQZQ)a^}aljpP)^rjgW{eQ)ng[]ljpP)lZnVvWVP)cmpQW{eQ)`TQgPu_P)nfi}w~iQ)|RdizRsQ)fetYzR]P)i]d|aizP)_|Ypg[}P)xwq|{y{P)rs[}go^Q)lgj~lYQR)m}jqrY`}(zwrYV{s|(meZStpSQ)oVb|]^bQ)RZ|oUee~(XxvlmQZQ)zx`mRjk}(w^jzp]sP)jYdp^c^}(mw^oaU_Q)TP~bbyj~(~Zs_qxVQ){xs^Qrb~(XzmXmevP)[stQyk[}([hmrQ|z{(kha[`ntP)[ScmxZSQ)UaP{q]sP)vrfcrpSQ)n]unTpXQ)lar^Tx[Q)r[yhVhUQ)feVrvkfP)b|_n~iiQ)nadb^RUQ)_Y[WW{}~(rVjTZ~zP)Qu^^Z~zP)Z[TcgwaQ)dgZeXsbQ)onP|XchP)Rzek[vwP)l{vpw~uP)rPpx{y{P)iRdfoQgP)[bmW_nQP)|``TrpSQ)R_nrSxt~(ayi`vY`}(xRYsxn{~(`qTn|^u~(`ep]Q]xP)ocRdh[g~(rjhvW~zP)Xtx{^c^}(Vlrj|^u~(Vhaj_yj~(n^jSU{qP)~Pbi]RUQ)gqnPT`RQ)myd|daTP)_plZ[T_~(^t}ucntP)ntfYr]sP)nhddyZSQ)oV`RVhUQ)nagtSx[Q)j~_wUpXQ)ReYjrpSQ)mec`^RUQ)STzUZ~zP)RtrjvkfP)dW]o`q}P)VzTW~iiQ)VnSjQm[P)zn]maU_Q)us|x|qlQ)i]Y[daa~([ob_g[}P)khhSYW~P)nQPx{y{P)u{TUw]PP)^rgfpVV}(pkTcPhST)n[kXvWyP)TSSkzsw{(jazVzy{P)]TcQY~zP)g`ftu|lR)^ZxZ{a|R)~bd|d}qT)|zXUZxt~(XjSpYRUQ)hrxmqhi~({nn^UUuR)fitsn~sS)zfSX]aiT)yj|pqbmP)i{RsggZQ)RbqZqxVQ)^]gtzWc~(d^yQh[eR)uP~V}|UQ)WmbUaU_Q)XyTrXsnP)WeW}mYjP)}sepYW|S)WvywXvy|(vazmlu~|([ucYmbRU)S_swUpcS)PjoUfg]}(|pgt^qZP)PP`p~t]S)]sYZbizP)ibbmU{eQ)VlSvctWQ)^p|~zy{P)fcUdo_Y}(^fkvYlPW)aqrRow{{(S^xZaUkP)lui]e[XS)lP`^p{^T)a|lRq_f|(ToSwWxhP)Q~ZV[]W|(p[ein}u}(oRWPt~uP)WUXxzadT)XUQcZ}n~([m{bc^nP)hb~lXrW|({Vl}cip}(rdUbYZeP)sn_jsTpP)`QUb_yQQ)|QrXaX[R)b{qet`f~(xmot]vwP)[vlcW{qP)VPPR|^]Q)Z^YhVhUQ)aPgVZc^}(yZ]o~^gS)`a{vu{jS)tXY^SQz{(SQeQQYe}(VSwr]kiS)iep[lzjQ)grYWuhu}(~pdxl}PQ)u^tYmVaP)pxQ{izvP)gyQ|{y{P)Rx}mxne}(vztj^cly(WUkUc[XS)pxwU~iuP)sgypkw{{(~Sl|jr_{(pV`udwmP)mzZvtRPQ)cVXuo`WS)yfU`ZR`S)dQYrz~uP)zjtlaif{(]z_{v|n~(tfdfkxVQ)z}ckVf{R)P~{od[XS)wu]spjpP)psmmt`|P)w]^t_yQQ)xprWx`f~(`hVSeX[R)RbfyThUQ)VvqV|^]Q)Yq^fW{qP)]Sdg[vwP)|zjQu{jS)Ygn]~Xe}(mmt_Yc^}(w|gzhg{T)anv{|^gS)W]aVy^_}(Z^u}op`P)Z`adwv|R)Y|gUbizP)b]lep]gQ)afR_^RUQ)Wjyk{y{P)pgmn|fSR)Xq~{[qXS)aVjsusw{(YlgY|^iP)|wb[ShST)QcxWvnaT)t`]spby~(uybn|v~~(]TmZbcS{(k}lWTYq|(SPvp~wt~(i~{acdrT)Wrfxxhi~(Tw^lpVaP)lkXXx]wy(Tcx|gd`|(yVfTUW[P)qob`pevP)oidmpxVQ)~|sTd[eR)f{~]uWc~(TXdrpYjP)qRrlXsnP)n|^|`U_Q)uPqr~|UQ){l}hmu~|({{hjWpcS)uuZpZW|S)XYPhhox{(XsvzZvy|(xq[avTnS)]esxTmrQ)hhWtSQU~(PmljkVTQ)Pgkfn}]P)Vmtwv~uP)quR~{y{P)n}gyXkw~(ZtzhxTr|(os^YjudR)jTtst`YP)tm{hmzl}(ufPzysk|(vxgvTWrQ)VpcaTpeP)bUfsbztS)nT}rYc[Q)RPaoS]lQ)k_SdhPs|(i[vdT~bR)XgVzq{lP)sY{cSv]U)`ZzYlVTQ)qvpT{v~~(u]|`_RbP)d}wXWhUQ)jZrwTxhP)atziaU_Q)RejXSx[Q)|{kaW{qP)sc^uhSzP)axfQu`|P)xrtVu`pQ)rbuRt{lP)g_dqbaTP)juSScakQ)hi~`^RxQ)bnvkSxhP)Uo_q}iuP)adnnkVTQ)eiYWcawP)qScZrpSQ)lsXbqevP)~Z^s{y{P)uZUkXWh~(bvq|VbQ|(tbssdbiV)[T_rV_R~(m[cngXj}(Q~n^ZWt}(}[WWXc~Q)Xr[szflP)kxeiQTPS)bkX{{qlQ)UZr[RecR)it~QPuw}(~}ZYUc[Q)~nlgpTpP)v^n`SviT)ypwWWTiQ)RW`wdorU)cmVcwhi~(arfPlVTQ)Qw[Xa^nP)_xuwQYcQ)zc~xq]sP)~bf_j_WQ)skVk]ntP)]U][vWyP)zrtVu`pQ)rVo}S]UP)m~W_{yXP)qToS~i]R)fi{`nupQ)lnzu]f}~(kg^XfwmP)ip{tainQ)`dxpomyP)Z[j{]RUQ)|VbXrpSQ)cb{o{y{P)WlazX`iR)gWd^Q{cT)io}zhXj}(pY}{oQgP)ofncjbiV)jah|nQeS)quQVUm[P)gthcYhUQ)azdaWpeP)VqnvpjpP)tqTzPecR)gkcrjztS)[hat`c[Q)vwcXUbfQ)fmahZp}}(_ksQup`P)xZWv]y^P)|il|QYoP)vjZpmVTQ)PV|oPYcQ)nXb}_^nP)WXWsvWyP)^[Zs]ntP)_qRWj_WQ)ze_xq]sP)ci|i{yXP)cfwynupQ)p]jbu`pQ)QapSYWh~(Q|{kT]UP)w~zQflwQ)e`UgSQ`Q)TthhRm[P)hjsuPuRQ)QSZ_jzvP)PukrT]xP)nnxi{y{P)]S_deX[R)gasU|XmS)h~]_nzl}(an{g{yXP)_tYqmudR)zz|gs{vR)UvPsvTdQ)uugcrQqR)psQtpj|~(d[[zsxVQ)tWmhS]lQ)PQo|YWYS)Z{mx]~bR)aTYxX]SS)Pe|wZxQ~(dzie^ntP)dWUUw]PP)fymzlVaP)}PhWWhUQ)fWj]_U_Q)|vPQTxhP)u^|_u`|P)`j{qhSzP)bvlcW{qP)YYoyTx[Q)}ry~baTP)g^|}^RxQ)^`Yau`pQ)|k|j_y^P)VSYZt{lP)xvZVZk_Q)P|Ypg[}P)^Zg_TxhP)P]qb[vwP)piis[vwP)oVuPbizP)iXY^|y{P)TyhZ~]Ps)`hdXrVUt*z~]iYl`d(dRThcg]l(`ea}hRWb)yVhlx~]u)mUkTRT~V(uSzmZqzi(^UtoaVZw(jWzyoZ{m(hsZSj_uQ)tsfdWvgx)]ykRSaQv(hsxeihUm(qf}utsWY(WlyRbdqj(ynXlcY{m(|UYf^umh(VQQUYy{P)~h_[XyVo(si_kWdcs)fn}kxh[[)`UoUUp}`)v[bYSX^k(oZcYjb_r(hhfa|eSU*sYr_`_}Q(WPun[~P}'smf{RWdl*f`eWyx{S*|[`mTmYP(YxyyYpgm(eaRZ_bop)w]Z`_km|(cUyW^hw])sycVw`xV)wR~tpy{P)iawa[Tk`)qhlVnxcu)^rcnaZrs(v~qeblZw(jivzqzTX){su]X`ka)egkQ^m[n([p]cYjXv(l{jXXnS|(goQS_W}w(owjz{j_Q)y|wdjm~b)}]jqcXj{(fz_jkwlw(yYoWgRZo(Xkn{{xiv(Y_q]sV}w(sx]YPrmu(ygxwly{P)capokihx(eUhotur`)lY~outgU)uZgn{ykW)p`Qp]ouv(_zadhzzy(cRmVz`Uh)tuiZplQl(iWcjsa^j(mwdbmQPr)Puri`Zmg)VcV_Uu[k(YUmPyhtw(zuQ|bgi_)]sZSw`f~(ntcq[dYV)mbhR|fjS){gSyvy{P)Tkh]Wmha)|kU{sfvw)_QpSup_w(Xiy^WkXx(]a}jTV}Y)qt{WypU`)cXRqXbrn(^Q]ZRllv(}T~mXUa}(RdquruXw(frnzR^z~(]Sw^i[la)PRwR{yo~(eSwaqVSx(sZ_emqSo(x_uoS[ru(ZelV`cxx(RSSsYcsv(lfixly{P)fY|zhyl{(hx~rvex_){T[^n`bU)ea`[|^{W)ydn|VtVx({~^h^yxz(Waf~dqed)gtRd}]dl(si}k[d^n(]bkyjbcq)kXY]SbYd)qaju]`~k(Q}p}[eWy(y{QZXUwa)]biq_nQP)xwgd{vzU)dkuUjztS)yqWvwy{P)Q]hnQ|Qx)^YngyVkQ+c|taVqxj(yaTZqk~l(nvlnay~g)^{}}xSnt)sZQigmxT(rcirPeUi(j[grbsmy(VcZX|Xjj(}nmhU{b}(QkpmkkZx)Vl}Pohx|(gvRVyfql(WuawWPsU(`i}sSW}f(_Wadqwmn(ugq}fZgi(aWfcVy{P)dxkcTk`u([wSRbm~s)zr}j|eu[)pR^ishPc)]op^WSzl(oiawZRjs(Y`W}ahYP*et[[YwY~']fm~hXuS(WoQwsRyp*]hm`T_m~)U{vRqxV}'TolWVrbo(aQosXbux)StfZsur}({cpf[^T^)ffz^[czW)Ye]Wry{P)Z~mib[ep(Vn}RgyvX(icgazU}Y)RavRe|aY)qqvQkp_w(gfUuWauq(ZQVzpWo`)ZpjV|bUZ)aQ[oQlYQ)^~ozsczY)T]lYn^z~(k_|satip(VzXZjwo~(csbUVvxX)W}cdq|Pc)ZZqpqiV[)evR}UcnX)~r`^dP|Z)pdfaZz{P)S^phZex_)yx_Q{xl{(R}p}eyxz(pQ|ousVx(_nqVl^{W)smwfu`bU)ycxZbd^n(w]{z`bYd)dqfzjqed)XTjTe|{a(wXwz[^dl(o}bnvRvf)c`|W~}{V)YX~f^xtm(itRaQeoQ)dcqlqQcV)fr{VePs|(bVd}~y{P)o|emchvw)ecahuSUR+dZS^~zxi(Q{SctR_k(vRwm[TPg)PRrSwnht)SvU]~x{Z(WYhRtYgi(ce|zoV[P)~RlV~[Pj(`{Ql`wfS)v}QWdYkw)Vheh~bPT)Rznyg_il(vud[PvVU(pzb_[W}f({^dZmUTm(TxsebYgg(WiVbYy{P)ZW[|{Xy](uSgY[[i[)zbz`Zr_^)mpY{jr}d)iTd[}]xn(wtl_i_Su(y`pmQlS})d||XTf[R(}qXQX]oQ(^tzTWR^m*yuQY|{nR*jicVZRzz'PYvhcx[q(iPp}pV`~)zQuQlwV~(Sfcxmxl^)__Q_|frX)ja`tsy{P)nbhYwXV_(}{sz]aS]'uq|iTRWb)i_rR}~Pe)UWbWyk`d(foaeVW]e(vlyT^wZl)`WpVkVt`)}Q}y_glP)xy[bawmd)U^`lr`uQ)v_`oTXrb(XqtcR[Qv(p[oaiWZ^)jkXXySdv)lbW{iaWg)_|l|wf`c)aXqgrqjh)So_`pz{P)[{sribcs)cbpljxVo(Uf|^uc_r(}[hPYW^k(s`ox]o}`)Wb^rei[[)WhUVl~P}'c}zamy{S*e|qb^fSU*prt[eyvg'n_]sP`}Q(sydgaiWS*Zrd|u]d^)pgVq|Xr}'ij]f{lrQ)ceg[s~~y(_f`o[R[w(lSvZUz{P)zy`uUYe`)wzxZZfqu)_[]U`ysx({kZUkbgw(^oxknjV^)~vZkoir])ji`cZh^t(dyqsy}ay(wQdYjpSQ)~hxjkjow(|SqccYjP)}z]``Zx^)emjton_U)[sdijogz({TWcTauo(jnUuzxiv(|YT]hwZx(SYR{k_{u(W`ocly{P)PVRzu~Uq({h]ej[aX)X]csux|V)Pszi}USZ)[hcr^z]y(sRusu~a{(c{bQ}ckg)gm}sXj[j(sgcYvdsi(oakoW~|p)`Xr^yWwe)Zbjg{clj(zUQksPdz(vR{dWa]g)gxZW]kkP)TY]fpfjS)YqT[sptT)Tfz|wy{P)yVbc{o_w(_RvjUzxi(gw|rT~rR*jmptVjok)_ZpURmey(kYskdaxc(QS]{VuSY)w{YvWeYX)v{omacuW)uvzpWnmS)ZzkngYon(dgwb^Ulc(ebuuu_[_)}{SbXs{W)PgP^Sm_g)kqxy^yyS)j[nlU`li)n^enQ{dp)vtntfz{P)oiQWvgZe)nwoTxq^s(UVvZySah(yunkwnRe(Xu~^Wds])q|{QSbxX)TSjWnsg`(~sPfRgaz)e}Uxxolp)VhSn_vXt'PdTZ~[[e(wm|]zwx{)keowlYg])kb_[vjtV(UimPhQZQ)qW_zWXe{(Yncfqzrt(hVsmSz{P)ffn~oxo~(uPd^Poq|(To]^s^{W)s^Zl{RqT)Xz{gTb~~(}p{nQ_w{(zSnTUsUR)_lmkPx~Q)z]Q^zU|Q)tv^P}P`Q)bQ{{iwc}(yh^Pmgu{(PWjQzXyR)|Q~{kQ}Q)e}rRalRT)c_|nbwaQ)]uQYaPcT)dqvRaubU)fa]bPz{P)t_nuwisS)thsm`UT~(ue}kcZg|(kT{i^fP|({d^zUZoR)y[]st{SR)rxxk[n`{(hjRiXewV)WiSe[WdU)~aS`gwgw(`}ql~aQ|(TjY[xxRW)neux{cmR)dYfdZWSz(c]tj_q}P)|ywXvh]P)~ijjmn^~(Ybcr|y{P)^r_RQpux(poxd[`|l(pgYuipmi)UYd}fizb)kzncn}vr(wujZ~Xar(llPlxqn}(V{r~mdoQ)uya]ie`~(X}T_{YVT)c]vR]jXv(SZsiUTgr(pdZnllvz(kRz^t_uQ)h]|xwRp`)p}]~t_PT)ckvycufa)chW`^URf)a]oX`z{P)xX|UyfvR)ZqQ`oupQ)PqwbT]SS)j^q]k}xS)evwooYVT)mwqSZWYS)^npr[Z}}(aerauptT)dq^pj_WQ)kmi`ome{(|wVhwcmR)ReVyWsz~(m^oysetS)tq}R_fcT)hbXmf}u}(}lSQVpXQ)}is~Q|~u(Ycis}y{P)~Vv}TkXx(a[xUoS_k(roSRUiok)}vlVnSbd)sl`wjwpq(lX_yd[Xq(WrRVune}(lSv~jlrQ)rnoSkTY~([onQuzcT){[pnsPau(}Rdmdl_q(ezWqPobz(Tkyrj|xQ)XQuUr~|a)y^k^uj]T)si`q^zvb)eQ~PZaug)X[Ruaz{P)wb^Qir}R)W_mXn}sQ)nP]{ed[S)yPp]qsUT)sg{bhzcT)r]Y[^ZcS)qTdcshu}(~dx}|nTU)SQoY]ZXQ)wSgeb|R{(uVR]nYtR)bbkjgov~(busgTuPT)Yvn{shqT)gXwgTvm}([k|vpQZQ)v`bbPmpT)qRm{}y{P)xcUkdUqX)bbokwvac)`mnrj}vr(Vu}R{ieu(`xPV[pmi)r]ce^rmY)sQjqZ|ht(ixRmmp^S)Yow~nWpr(kVT~oX^~(^hixTjXv(fin{hfR[)~axurmvz(XUoSxdrT)r{cx`vUt(bgvgeex|(~kZQr``v(To{svugs(k|qw]y{P)y]uhoupQ)f`jp|fvR)t{WdWWYS)dQqwZZVT)mo[X^~xS)swWzU]SS)ujosj_WQ)QxWQycmR){Ta~ZZ}}(Zuorzfx~(Xep_rptT)we`gVkm|(W}fe}fjS)Xr`l^fVU)~PcwvhTz(V^wl|qlQ)s}sbgdtQ)a}gq}y{P)Salacwgw(jSamhl~l(rpalb|W`)~|x{e|_])o]iZS]Yf(TtRlyVgv(|WrY{W`^)fjr{_ka}(jfx~VY``)fm[[}brR)]|dm]th[)]]iTb}{t(_gqRmTgV)XPXevbv{(]^]x`os^)^nvrfk]T)inZ|vha[)g_^U~be_)sr`Xnz{P)`tWQZvTP)wmhj[Rz}(wt~Snjf}(T^slrxe|(}tQdbPs|(qujxaam}(jpiWljpP)bqshXkT~(ayWxU]SS)txtPnbTR)nnXt}Ut{(kbojfaiT)[bp|[yS}(lmhg~ia{(PxV[jb]W)nyXknuYP)bRyWcXQP)d_^jyy{P)wwfslV}Y)Ske}kTPg)Rb}T~ley(cjietvpq(RlVXh}rR*vUyVc`iR)^_]tT|lP)v]lrleU_)le]rhVUu(Z}tT}a[~(enmVaYon(vXQuRbuS)goelVa[_)Z`eb]gb`)mYe^qe~q(g]dZey}|(nV{lRo~r(sZRyTvRo(^YRd|x{P)V{srur^s(PcUv~hZe)lT]slaxX)YghXRes])tvkVwoRe(Qj[[}Sah(YW^moolp)}qx]k[[e(p]kzcsg`(wRuhWZ]b*sRSacfaz)ZpqeUPdW(gnpqnWli(mdjR|_{k)razqnSrz(`TyWh~{X)ValyUxpU)uck[wy{P)sYVnkVm~(Yqywuex|(p|VbtcyQ)}tyt~iPS)vReXYg|x(g|eUdPqP)nxtrVW~P)uZmyigP~(t~_vZyhR)Rrrb]ZXQ)wwre`|eS)Zqpl~whP)uzkbtk~}(fVpU]yv}(lcvvbr}R)g|oVjwaQ)rRQaw{vR)]latTZcS)js]`Sz{P){gkdbotR)iumnwZU}(bgauVxt~(^syjljY~(qnmZd_xT)|i~[ejbT)wbdanme{(aXdl{cwT)PtaanViU)ipe^fPwv(oag_t`Qz(rYchUjqV)ps}tg|XT)r~`sdaV|(qdVamupQ)lyUvd|s~(Whlf`qZP)]tikmy{P)~w[qwWo`)UgUj]VP|){a]}`|lP)vxnaalis(oQSXiuSY)lZkr]P|V)Zuk~~eQg)htUlq`r{(rvjTZ}Ws)oo`xU^Xs(StUcjQ^h)Vpm]Y^^U)lWfzqSh})uz_bgSTz(sq]uWWfn(l{]_YPwt(lofX~iqt(ebxcj~Zq(XQlSQz{P)t~PacZ}}(zTnpcntb)tVpwe|}Q)inbrwReU)k_fsiUy{(`kvQS]z|(n`bayjeu(zW_qmbV~([{U}wtPr(rn[pbid~(vRfWnzSb)qQnW[XTb(P[V|]p}}(Shss]{dn)uloZSe}|(aSrtbgyW)wjZQgz^R)Ptiayy{P)^zkizpU`)`l]lPmht)_Pykvaxc(g^hUc[Xq(}hbPw_iR)_[g~pP~i)^ZgU]wtk(SnUkXdwr(YV{pTucy(eZ{lW[ux(x^W`xmzX)cRbw{c]k)T`Rs[xdr(|_qddvUt(}rP]hX{k(hV`s{wgw(p[r~`oar(opw}Zqen(SwRTky{P)fxvp|zvn(wVg]sodk)_PUXbn]Z)Rhthu`Q])ksrkVW]t(jUnZXWlx(`kVzQiXy)RyiQwu{h(PljsYxsU(ZeThXvgz)nV|[eRtz)P[V_wfVd(^rpRU`xt(Xf]tpsib)Soqg{c{}(sd|pasVZ)R[Uhha]U)f|bTvy{P)PQhgh[ga)_P|Qejzw)dqtkeTV[)r[pePY}{(gYqcjitm)^zitlP^R)oa|dYZux(YYY`VuuQ)hjxmk~]R)r}kaoqTw(laWx~|js(Ttm^jgoS)qxmgRSxc)RwsS|qXS)QkSrvWRr(iegwqZru(WR`jyQd|(Rc|i`YZ{(}QiZfy{P)o^n[X}^V)jtU{e|VW)}RW`Uj]R)knrx~tZV)zT{PZ[fv(^sq_`Stw(z]~h^RlR)fTo{QYV_(}cbPrp`P)e}SVQx^q)ZVh}jr{U)xg}Rozsk(^hsktXPy(ks~]}Yyf)pkQRjov~(|Spl]cfS)||RdZy[S)fS_}ry{P)Qgy_jrTy(byPaZkpn(ofxR{nuv(ZjVSUh|z(pecmjaS[)}z]]|xv}(mdp{Ug~W)Pjm_P`{Y)bj[hRhwx(^TuaqlzV)ZTsVP|b}(ki~^veg}(XeaoZex|(PdQbyzkY)ieT|syyS)wxb_wP[W)lf^nTTa{(deadWaQz(nj|}oy{P)gzZRfp_w(Rt|zbRhX)slW[bmRV)xheR^n|U)hxUxR||x(ST[Zl`^y(_Qadf|Pa)WzVmgYgi(fZfqlsPp(qTa~qpU`)b}`^R}`e)WsyR^P_x(xTZdzPpy(bQY_rQ{T)lhSbftp~(P{gPgQXT)][mlSjPS)zVYfsy{P)Rspkwarn(Y~YsPz{Z(xQ]YSuSY)WYjVyne}(P|cUX|lP)pbTlPxtk([k^mgq{Z*nQbTzv_d)}^}Z[Vmr)QnQXdZmW)`bz[XR^h)w~f[`]ag(YsvT^Qh})]zdtY[z_)vt]_vmv_)^oohTvQ])nkr_Wqs}(r}jzvu~|(}zwicz{P)aPnUzmtb)`[nwZZ}}(}ScXZ]z|(~V]P_Uy{(Wt[SpReU)fcde[|}Q)d]Ua|tPr(PcYoxzSb)ZTzncjeu(Zi_YxTxP(Q`cnnbV~(rtqowZ`P)bgRySS^V)V][k`[oT)ZZ]sR]n}(au~SRPjQ)gyqc_yv}(hV}]zy{P)iQWmhdS`)rV{d[Rnt)d~^mZf`~(cri~hVgv(efPf|cPn)RdUiqWzV)Uzwj_v{y(meUg`{XR)Yttvwn{~(b|z}auox({b`qiV}w(gk{phkSX)sPu{s}d_)ftsc^yaS)f}krThSp(i`{Rdwgw(~Xx[V|aw(h|}P]{rt(oigsay{P)SPrPcVef(|dSShyQc)blP^km]X)Qe`^]nl])[}cxlewt(sP[gtUlv(~Wjza{T{)pfXZuqTV(pi[Yd]pW(sah}mxi{)caXwo}{h)y^y~hVnd(Xd{qptXw(xjUuz}rn)nVcTSjRP)uw{SW}oW)kbqz]n|U)acdsqy{P)u`i^vkYQ)ylp[wP[W)Psay`VUu(brs`Ukiq(Va}[scuW)wsoPPW|Q)Yvntg}Ws)VTPhS|mV)QmkQkqfl)ibZ]ao`}(oToohiXj)oqea}v[~(gkkTegxt)nluwQm|S)g_tdUZzx(^zd{b~PQ)Pt~tZhvr(b`ibRsxn(vgot~y{P)VQhsoR{r(Zusdrrgc)gmUgeetS)ky[zfg{T)Tl~_lfkw(YnhVhedx(juucvYjs)c[h{^qb[(_qkj_uSf(fybr|[_o)bsV_ldxn)}oggohjd(jb[uQ_my(~bdv_}gd)uU}aRYZ{(fuxR]VgX)uX`dl_zQ)fgt[sy{P)QVg`rklv(dWR`xYgi(lfTV_eYX)mR`fRmrQ)aXZr^eU_)p[|vPdwr(uVcSUv_d)wpiWiQ]`)pqaRuSbR)dXcyrsSW)ozdwg`yz(m~cggmwq(yrplhnU^)dxPw~Z]_)VSr_]PkY)eqs}cTSX)WRbaQqqQ)YmbP||xQ)XyyXwy{P)sXfmSiUS)blgpzRu}(SSQcd|}Q)VmicePXR)onsZrQs~(cb[SR~||(~hUzV`m{(z]~iidfU)tP]TR}jU)ecgdnxne(eomP{y{P)ztX[|RsQ)[jtv]QlP)Vn`r[nfT)ye_p^ntP)hYo_WTuP)d]~o}qlQ)tdzfvy{P)zrehydcp(YQfYW}zX(mSlxjitm)zT|X^kV^)|jjyPTV[)hxZWRZ|d([hxbxjqj)Uxg[Ql_e)yfUodfVU)]kyep_vY)[zTWk}js(cPssbPmc(wq~npPxc)qf~wab~c)XlPfR}}e)z`cx`iV[)bduapQY])raRxpac`)aQuqSz{P)lwqU_|VW)_pzdT}^V)c|{~{Stw(h^P_xZfv(`_~YotZV)Tb[^wi]R)]Yomrp`P)[dbbnr{U)qrtu^RlR)pqb`zcwa(Wufs~YV_(Rv}VRTlf)oy~tgrtV)z~{iS}vr(|}jp[feQ)SbbP{R}S)~TYeU~Y|(}gjUzy{P)}XW^{^yx(iSsaVhZo(UQoszcuu(cTV[X~[y(l~ealUSZ)oQQbzdq}(|~tomrR_)e`lnsT^Z)Zsqp`ze~(VtV`soaV)laWZZxfS)a|`wnSw|(XawVk_PT)yh|ThscY){s~TsZ^S)X[vx~P[W)YmaePbvy(ruczR`Qx(e{m|ry{P)bdl`}rax(jmm|wTjY)fj{tudkW)gURfTxzW)t^xuxV{z(Pn_fQWvz(sSiuVQxa)|uW`gvhl(Rptb^wwp(xYZ]Upi[)afSsukbh)mafVvXRv(tndtWWj{(jPZiZveZ)fUj{eaTP)V}YcxlpT)cUSltmwS)jTlRuy{P)TZvb^Ua}(}TSVZW[P){}jzpcuW)]hcmrTY~(`XuipVUu(zeVb[vcy(va`YlUmr){]kk`TbR)`w]`hxjr){il`rqz|(agQQhiXj)oq`W|pfv(o}QTZgxt)be{lyde~(xmy^gwwR)oRdjQwwP)QihcjSd~(RibxqVy}(]ZUSgz{P)~|[_xqgc)|]hQhQ{r(Zzwx^fdx(vx|R[fkw(PQdfZg{T)t_]^retS)zTwfguSf({Uv{Qexn)Yn~VRZjs)Z^gwbf_U(y|wfyqb[(UwyWzoe}(jl^rT~eU)jvz}{[b~(uby`}lQ}(sbPYk~f{(p^ni^|u{(Zq{m~y{P)hwfqmbsv(Pv|j^eUi(YQSdW`sr(b}nwXka}(yb{ra`ox(_QPgizXR)f{a]hfVU)Q^P^_XrS)cQZsUyZz(X~PuzSeW)qW~bte~U)upt[qyjQ)qfg~{Tss(pz}^`mTS)TRsclrjV)vVk~rTSX)dfZub{g}(nQVeevy|(bozT}y{P)[wmnvqSS)iy_mf[s}(^rh~muzS)ejfVYsUR)^WrRgtp~(fcvoewy~(zxzqwv^{(Vjjl{y{P)fzvVse[U)lQtRYsW~(Yjjvbac{(i}{ldcwR)ymkUfgP~(hwo}^hfy(mVPyelaP)tWv^daTP)[ohd_k_Q)_S^]zy{P)h]czdZqa)WvYQimaw)W_sqchik(m~oh{i{v(syzSw|W}(x`s[wush)Yq__nsjc(zjPnxejo(zUgznQmv(VSga]onw(tfVqgvpS)_uX_zYpj)S~~~q^bm(T^fp{xfq(vbk_Tejm(ZrP_Y[ru(Qgzv}rmw(k]rze|[u(i[ySoy{P)UcjgXwpS)[~ppcaiT){bVmqQqR){ajehSUS)[}_{si`s(`pPqRQYx(oc}wW`uQ)wivRbqqQ)ds}vedj~(Y|omrphs(iZwfUpZ}(p~W[RVzT){Zc|mj}s([qid}qlQ)xReeYsp|(SV`w_feQ)`{ncu{`Q)RPbRvy{P)s^ri}tXw(TQUyR[Pj(fetqjnmS)qoxWX{cT)QVxxTb[~(zi_tPZux(mXfXi[mW)fQ`aXtSW)fui[Yrz|(gU_gzemV)kQjq~{b}(]l[x_T^x(kd~|Sex|(YgldgnkV)|XZkdRyY)ulYWsUUW)ZZb_nxTT)rYkoYwRU)x^by~y{P)wUl|Uys])TiX]awRs(wmjrzbV~(tPpgXsp|(VRxzsvYR)ZXjxtkYQ)Z{|yzX]g({Wq[^PYj)rtgqdhti)bdv][srV(mhhwdS[h(PS~zW`jj)ZSojXq{Q)zVUWP[fv(U]xdaizP)oh]__QW{(htk~rpl~(flnR{y{P)nphWoxmp(axRX[QbX(bpj~h|W}(tw{[Y{TX)Y[tj^hik(mQ|xUfdz(QjchVjgT)khV_zuRS)^Rs{ghfy(oote^]aZ)dPTPSwpS)mQ_trrmy(YwaWa[bm(R}Peai]R)ZUp^Xpga)lm{_wiV[)[xantrcW)[[wYvTeY){ZVk]z{P)tZfUfaiT)]lnezvpS)_|sibQYx(xPwyai`s(pWcUYSUS)ylbdqQqR)]QvXfdj~(uvYnRpZ}(l`ybX`uQ)vVaXel]V)}o~}`qqQ)jWk^Q~Qw(W{emzRsQ)mQfSew`])Uf}S{i_~(YdQ[}U|Q)nt|oig_z(idmY}y{P)b~oh`a}v([Zwy}Wjj(ZQzbjcmR)xYx`[crR)|ozlVV[}(moRy}tox(|sj{Php^)nUVeSTeW)_~~dgUiS)TThYTSSV)n]nuYxfS)RPmbWrmw(k`fed_PT)hxP|[QcV)lY^~[x]Y)W~mqzUUW)waeUjVkR)ri^WUvRS)poRxRz{P)dmm[n{u^)lbx^vyTt(kk_]`YoP)bm]z~|n~(cgkxjQXT)fs|SZcrR)o}U]l]Th(~U|_uqmi)_ZvbUllj)siq|o}RZ(mcoe|tog(|tzv~^~l)rjqdgvuS)}k`l{`R^(~x_~`U_Q)vj~pplo{(amq~dtdP)vhqo|y{P)^lmua^z~(_Tev~wfS)UQYkdYon({~ZhbPau(~|jxtYon(Pgd_vnzX)jm{ipQ^h)[aQYSayz(x`o|giXj)^o]X{{b}(_~SWwZsq)mqhtmUbV)U~crZbmb)Rd^cQb`x(kbkWeoU{(~Ua}|z{P)}hmlP{Yv(nbh^evbs(_}Ra`z{P)zPdheZXQ)ac|zYZXQ)PRoiqVV}(~f^_Zn`{(~xgq^n`{(|kRwkVV}(ltgd`^`T)he[bU~hx(Pvw{a^`T)}tzpelX])|Tdn[~hx(Z_hng^hY)Z[Yovkt{(q_SSSTw|(te`sgznz(nzucUpXQ)[g`Xv`~|(n{btyy{P)[usTVqsl(f]bxmhQP(jZeiVQ_R*o_jU{e^u)xrzZYtj~'kkXvPq[c(PUikb[p])u~_gyxv}(qbvpzw{`)oPxVX^XW)P[w~Uz{P)d[zQbmka(_dXjfx{P)gt}qZuV|([PPvafUt)R~izvaxX)rv|b{S_r)ysz]fxw{)h[i}]{{P)pthhdSbR)WYXT`qg~(QosQfXtP)V}ayQglP)er{Qs^]Q)e~UydlTQ)}Qj`PuT}(mTd^t]qS)fuc~x~sS)ywmSaqi{(PnpTVhW}(usUl^~xS)r{TXqQZQ)WRXsW{}~(g[eP]~Xt(xksmrxcP)YadPe[XS)gSnt{y{P)zgqvzTfq)|Xzsuzyp*]pVT`[g|(vycazUUu(d}cckilh)Xcrdeqtf)Xz^s|W_b(X~TQhecp(tlbRbflP)gSjQgPem([Zx|YmZy(vs^vfbli)jWRXYP]Y)yTociUZs(rPUq}fy`(kvtclylj(|nSc|aUv(b]SQkUUs(c_cv`y{P)cyRpvrsP)g_WyVVde)y]dPkjxU)][T{rha[)Tjy_mQQs(wv|vnx]w(pszTdyrf)bQpdVsu[(yupi[wVm(VcbUnTnX*^ibb_vif)UjjpWl[](}T]_mmdu(XftwQPsp)sWgU|Zl~(tsxrwUxW)ylpkfz[U)eYi{ty{P)dfgvR[la)uto~dVkw)}qTqvUlc(Tslq`l_q(^vTu}`uS){w}`cc]k)jadmY^ag(UkSS|mwq(mlTRxpfv(czoSrU^x(_QtbkUbV)]ujiz{|l)XWnsXdao(ncp[eWis(wutc_`rj(]kRzYllv(o~otkTgr(jgbjy|ln(xPWahy{P)ZRYvVi]n(US_q{e|j)hPyZn_{Y)e`[zt{p[)_xZpZvnr(UawcmYdw({]qvhfw{)]Rfl~vse(~mg`w][U(RkcRlm}~)d}]obczz)Ru_rnTgc(QYbw^das(v`[ntv[a)cb]hQrn}(|eTjfRyY)n|iUxTUU)TSZ~ty{P)X{RWTpq~(Ty`qZq{S)qPnq|{dz(XhU_mQmv([reTY|dz(Vmtfq~]P)sTo{Zoes)_u|u[g{R)XQ`{yR|p)ZPhmbS||(~Zlacq|m)k~Vt[W^|(RR[ud}zs)ayg`oT|~(t{fivbo|(lrU`wz{P)eXgWZQfw(SxpbRryt(cXrU^z{P)ujrjicZ])]uou{cZ])k]`yo]gQ)psmRRx~Q)aYZbSx~Q)stgqq]gQ)m]ts{aWs(P{ppe{s_)TocPxaWs(xmee_vXh(ade^[{s_)~v^^a{vp(STkl{gqR)t}PVdQi_)^vqvewc}(XfXZmr{U)ci`kjzvP)f]X[|y{P)zplaybkv)VRkSfmh}*rZj[V|Uk(]{~msZxl(_iyxYxrf)PavlWq`s)su[]cm^Y(etc~ctTj(Vu^bnwj|(Wrfqb_Rk(smXq[y{P)Wwg{lRjv)srRQr|{P)urS_xU_m(QQeehc{V(]S{mucxg(SrZcm|gn(Yrgbw}_i(l}aVYy{P)wVptS~b](sQ]mXwft)eQR]w_V])m[VVt{`c)u[ae{xhn(aP`znert(mPbcoPk|)~yWeXabR(^dpczs^T(SwjQhubl*sbeXPdg~)t`_oyZv}'SgsVTXyp(rVpyT_Sz)ePlZngP~(rbimV~a^)nR_eRYRX)k_e]sy{P)xoyUlxo~(Zl~kR`PT)vprYm`[_)Q][efobz(fkX|n`[_)fQZwkxdr(ejRecRh})i~Yz`pU^)suaodgxt)f^ycWex|(dzd^`bmb)qq]s]cao(sxQZkVTX*q{[vQZRZ)tjSkWcmP)^xvgfz{P)buYktoP{(vfc|_Say(tsqgVz{P)`e{zsehT)}jlrqehT)W}rVP|b}(iPqpT`_P)bygeV`_P)SYstl{b}(qQ[W^nYU)Wa~zyvfQ)`ivd_nYU)`[^pt]Th(soksyvfQ)U}qjrglp(Qm^Ze[jR)rgVeRlkd)qPZWpxX}(icinvsgS){zlxZy^P)Rn_cwy{P)zz}QcXnw(Zr|{uQnk(pr^}zyRw(nTRgWWvz(TfhljyuY)p`UzZgi|(m~zoQgd])pk`w[U{Z)qbzzeVt{(`dQzVrcW)PS_`Vz{P)quulw{u{(Tmtn^y{P)labixjXZ)cpWjT^SU)hqW|pvUX)lr`xxnZ{(]|nlonxy(WcXqry{P)rqx{[Syw(Qj^rRr~X)^zZ|[gcV)fp}o^R^V)Qfu~vrkz(YwqRW^fz(gsYkte`a)hsbkkqnl(gXiU~_ip(n]yXfdnZ)xwWV}RZe)vWbofb}x(Tninq{W{(RXjdn}XV)]uhaaf}~(vy`WbreT)rx`ry`WS)]Qbkty{P)}pVor}Pc)q_ffauU{)RQ{P`e~q(bsh`oTUs(V~frnl_g)pm~|P_ua)TlYu^Vfn(v^~{xQ_z(Scc~qYzx(TT]Yx{kw(xyi}_oU{(`uUzZ{jc)ekWb{cmP)ctuySoS|(r_tkt~_k(xhd[n_vu(TRes`yYt(m[S~Ryrp(Qufh_y{P)fyYTTkqt(v~]mfZVf)jdqzchoW)nh^Sb|wZ)nvczobrn(bx_|SRvr(sQjtvm{p)vRwuan_d([mfUrwYa(RYX|ezSU*V[ch]`_s)pYs~k{q_([jY{huRq(wn]oZluf)tpt[{~w|(kepQrteX)wZu}k_xT)y{svny{P)WqbmyUSx(ln]gd^il(~fWPfs{W)ZhdRP}xQ)pf|gefb`)}vTYruUt(S^`kR]z_)xmgo][]_)ayqnbee~(cxVa^nkV)y{xnab`x(grlXfVis(~j]meYRZ)bnWzxQp^)PVgfSWbX)sx}`j^XW)Vu_V]VwQ)aUTwdoQR)|R~ety{P)jq~fdpjR)nh_UTx^}(]SuepmmQ)YdpudlwQ)VRTT}ZU}(P|l~mkt{(vu[swv^{(^biZ|vzU)RTioobRU)]bb_sTWR)}tuWPuRQ)|_bospSQ)PQflfUT~(fg~l`qXS)fyQ|[chP)qZvW]chP)~}c^_feQ)cjrauy{P)Tv[}U|e`(hePaUiw`'dr|lWilh)PR[zpjYa)YZmvpZg|(Q[ezfY^^(rgtk|YVw)[znekrhk)T~qZ[UzR)wzQZ|Tkd)eczTdnZy(x_][eylZ(^lticz[Y)kfguicwh)YvYYqXXt)XxcUwy[g)oY_USS|_)awyvXTRd)kX{s`z{P)lcd`eUde)pa|imrsP)ets]Py]w(oc[nRQQs(UYswXha[)hk{|fjxU)~divbwVm(TflUmvif)]vYpjyrf)vpkTwply'hTu[osu[(c{uP_b_u)qrdeVjhZ)kfY{YS{c(eXm]nxyQ){sweV_PR)vtfZResz(dPYP}y{P)k~WUz~_a)QhqxkhZx)U~vnSeS}(Xrmsi}{t(|~|Y~n]n)mwhZZkSX)qlyushk{(SXR_wzjQ)fdday|lR)y[qd}rmw([~Patngz(Vrf{_rTY)wswdQdhb)dz~~{RlR)[skilz^n([Yrrxklv(xtQTVU}u(qTkSvVzr([T]~ay{P)fP^X[a{f(fhc^^]lc)j[qUUkeY)tW[wY~Y_)~ufonxWu(vhPVhe|v([hxUsgm{)xvurwa}U(SvdWR_QU(qlpudod|)Th]Sf|Tl)afngx|qa(UV~SPfkw(bcuygv~r)wfdoWeXP)U{u_nwzW)[ndtW{mV)ae_[ry{P)e_qskpSo(}iis_uVU(sadjnl_g)dbdajP}a)if~ZYe~q(|]WqqW{k(^^vWRnv_)hVx{PPkY)sia_hwwR)^jTmTRyY)ztinyoU{(pQVWR_rj(sv~h`amP)V^gcaVbX)ha~dZxYh)lk_zzeR[)QWTYfel`)pbqtSe{d)xgX^dz{P)[aRicYVf)^cvryiqt(rkY}SSvr(vV]p~arn(odk[s{wZ)sWmRvhoW)e][|{wYa(^Zibu`_s)kw|hQn{p)jskghlR~'Sz[Xun_d(ctlmT[es)Xy~]WfpY)^RY_vSn^(QaZyiY^Q)kRQvhs|{(sgZUXRrx(VkWaRz{P)jugYP}~w(Qfksteql(zPleP_gq(V}rlYcv{(nmQs[Q|x(msZ|XxaS)u{Z]TrtV)Rsd`omTS)npx]WX{|(~_VZhQcV)^fw]xciX)ew_ghQlR)tYjgYjvv(b`RoUa_R)yvrYTVuT)hpY{Q_XW)^RdmbTT|(iWch~QR{(oXaa}y{P)nwXvo{jS)PngTUT_~(sSbSQYTU)f~i{~isS)QPuxhXQP)Yy[`XW[P)XYZ|Ycv{(kl`aw~uP)QcSdR}jU)j]|y~iRP)QlYk~||z(g]bVyn{~(jnf[{qb~(Pp`Sz`r}(UhadjggP)U[pizZ`P){zZ^Yx~Q)_UXtzy{P)^lmua^z~(_Tev~wfS)UQYkdYon({~ZhbPau(~|jxtYon(Pgd_vnzX)jm{ipQ^h)[aQYSayz(x`o|giXj)^o]X{{b}(_~SWwZsq)mqhtmUbV)U~crZbmb)Rd^cQb`x(kbkWeoU{(~Ua}|z{P)}hmlP{Yv(nbh^evbs(_}Ra`z{P)uiwVt_zQ){f`sh_zQ)v[celdv}(yrh]mmX|(rrz`pmX|(xdyzfdv}(rxbrPbdT)qsvW_ttx(gwS]RbdT)gp[i_fi])Rtz[ettx(}e{rUrrY)hnsRxkh|(bepkRT_~(ygmj`|R{(qt`mPbfQ)kkaTobc}(njbgzy{P)mrv[vZru(ZkYqgW}f(uriljyyS)TZtkZk]T)eV}wTz}|(_|vc_wgw(aRipkuQ])XcYmkTSX)R`azevwP)]sbtgUUW)aPUzUz{P)qybVaklv(XkS}Vy{P)gcmlf^XW)wd^XteR[)sVWQfbPX)~t[^j}}S)kqxwqUzT)cVmlRz{P)PmRTuq_^)VnpvWRjs(Sz^eu[g~(bXYUYWQ}(onhRimwS)o|`p`ibR)cnvQZqkg(iSWkylsi)srjUvS^j)hlayPrWY(uaPq`XUh(pgfhaqYk)uwnRXVdS)]]V^{Wsw(ZvuXctWQ)fgUfYrd{(pa~Ujgs~(wfvW|y{P)adr~^cnX)wSihs{Zc)XouuRp~r({vPmQ]hu(|hzhp_li)~wmeYwgY)bdb^ejqt(zimdlxaS)WgXclhvr(pYhQin^~(UiRnozYv(tXTYrozZ)ctefupP{(zwTXUqtT)c[{QQzYt(Wh`]Pvy|(_yYewRcv(djijndks(uoe~]y{P)tdTVz~]R)pSqUuTnS)oQbfzyyS)Znl_`UPU)oooct]pi(mcyt~qvS)cZy{xvfQ)~Xxik_nR)xcSmV`w}(~u]YePqP)XboRca]U)XV~|dol|(Qa[paRST)regwoerV)vrjz{vjz(jSar[Z{Q)zrmjX{XR)pexg~y{P)mwuiour}(PURZec`z(zYlwPxj|(qngVQ}jU)yPX_P|uh(Un`qqdaU)huZ`mVqx(wz|`ljvv(yzVdRW~P)W~yhyQZQ)i|ch}ghX)RzgPPa]U)USVgjauq(]~Toyfrv(^tbpyWfT)ubSYlU_Q)vgSiYoTU)npwlybdV)f~os^z{P)em`V|^~])]wvtTZyr(b_nwhW^|(i_j]aqRz(^by]Sa}X)]QnP]Uqv(]hUhq~cg(~}km]lUi)~fobc][j)nry[}nc{'ScQs`XYb(h{otiXXp)Qahd_kUg)Xof^Tzcp(av|wq{SR)vxsX`Qdz(p^tWt{b}(PuU^sy{P)wvPkVcxx(qa`~QVTm(TWTX~_li)fvpznzvb)}~eeVp~r(]}hswnar(t_x[[qs}(fQPdzpqQ)`eR[aSd~(xz[jaxTT)YcntvzYv(UuwsUTgr(XT`pooP{(zlmcXVwQ)rZqVQel`)ytu^Z}}S)e{kRemca)YWkStk|e)kg]S`z{P)fUm~qTnS){Rwux~]R)PouS}qvS)r_pPS]pi(nu_|sTPU)wbqc}yyS){vTdW`w}(Yoiffa]U)dVz}xvfQ)akpkT]d{(zXwPj_nR)~P{|vkfP)vX^dY]jT)ddciW`gU)YnaZya[~(njn_mjdQ)Ql}]{u`v({~Xg~y{P)ja~ixqn}(PuodYbjz(PcSfVxRi)WiPa}RmZ)emnmw{^T)}lskvZVr(uYuhXSQY)Wpg{]t`V)lz_XbmiW)xko~iRPQ)rwqez]ax(uqzy[Xwq(S~mZ}cS`)simZrqQV)gbmvh_jX)__ipTU_Q)vTSqhRyY)mSrqfjc])gw}xTz{P)iTS[vi~^)vimlXfys(eUcgjoWZ)ZrW^edzw(m|cyWSvV)SvusomkT)Zntzmhmg(gvVr~loo)sbVc_uej)z{oV_vgR({tWg|Xsh(jRs{}hUt)uaQRhhQW)lqmitVcY(]nrUU`uQ)|Zg`lyl{(~}hgqPs|(qt{m~y{P)SaWxx]k])xhVnbR|p)eq~pzk[X(^^oWXUZd(szZ`fR`g)hiWmPzTh)VV|ln[oT)Sx[gcRs~(udQ|_QjS)gUW{aXqz(Pf`jsjwa)rYPPQbzg)Xhb{dy]Y)lnfxcii~(__QX`dxg(SW]iaqzz(Tf`PUUjf(|[]dy}S_(wf{j]y{P)hjm`vmVP)gPrnhg}Q)rljbXhn~(f}cdtZx}(^]hdu]d}(gynSbid~(ySPZyvdT)qjsdTsfz(WmXUcawP)brRXpQaY)bf^j~U~}(YpqoycaS)dW~onmo}(rdll}a~~(ZQfSsorU)rz`wPYcQ)w|mcTmQ}(j[gqzy{P)fYmVhbsv(Pf|[qXgg(XuRZ}{dp){WgRtbug)aWcWxuRo(TjRZRpen(wRslhu~|(ygpdd|xQ)VW~ZbVy}(xqzkQwRU)lu[w~ubs(f]qys{ln(Y`j}_Ray(u]f`~nQR)}UvWee{d)XTVpfUzT)q^~{sl|e){dw{vYwk)XZcgez{P)~gwPUWfR)mnl}m}PQ)Tv[es{vR)_g}oiPoS)]~oqox~S)uaz_^n~R)PwsVb|]}(qzcWS}jU)kP|nVhUQ)qUk[Xsry(ZhgxXkuR)Ze]Z}i_~(|ar]afoS)_kmWu{jS)ao|oV^p|(]TuZTe{P)x|ckTTsS)^Prd}y{P)mwZdke[s(XYcnpZfc(S{}`lR`g)~}XSVuRc)onTPcl[X(W[Ydrnrq(sslo}ojd)wuqdlXS|(P[zqTckg)fwR~fnmS)}vp_Pkwa)jueginco(yfVtkw]Y)USt[jrry({agqQVYe)k]QWiT}U)iaZ_wpla)adXlgrZf)VuSh~z{P)Rtryjg}Q)ipW~mmVP)|rQyeid~(Xvvlb^d}(zVWzsZx}(UPafVhn~(c~d{bawP)tYtn|U~}(Yf]jzvdT)hR}fjztS)Y|RvXsfz(bzcqitSW)fbWqTxQ~(nXdXQmt}(wt`bYfu[)i}ZjyvrP)SwngnmyP)s}wtzy{P)XX{dqs{u(vSR`xYgi(Qs_QU~ub)oVXQ|ce_)xwUv]xda(eac^zzrt(uPk|num`)yvzsbvy|(XYmd_RPc)r^Ri{uRS)tqXzR~f^)bk}mpUzr(fa[_SqhW)aueTXQR{([Yf`xzUa)iXa|]VzT)bukXTb^^)b{wvqS|a)^acXtz{P)akmY[vwP)Yxhwmmc~(lVe_nVy}({Qxpkzx|(^Qmt_tY}(^{W]SxQ~(avjoq]sP)kg|wmYS~(vtk^hwkS)wPPjTxrR)edV}xv^{(ZmuS]`gU)synl]fg}(tfoiW`a|(Twkc_a}X)[uzTk_dP)qomW]RbP)WcXRzy{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)VwUP~UYQ)hd~p}UYQ)cqgfUpXQ)ho_VTx[Q)zz[PTx[Q)cjxiUpXQ)m_fgg[}P)g|a`fdQQ)^^Vhg[}P)fWXPQuRQ)UTP]fdQQ)Y[YTm}PQ)tQXlpQZQ)lfP~jrgQ)cScwkVTQ)oqXj_yQQ)i~cykVTQ)Ztr~{y{P)"

private noncomputable def extractSlot (w slot : ℕ) : ℤ :=
  let shifted := if Nat.beq slot 0 then w else if Nat.beq slot 1 then w / 65536 else w / 4294967296
  ((shifted % 65536 : ℕ) : ℤ) - 32768

private noncomputable def yColTree (j : I) : BinTree11 ℕ := invTripleForest.getD .empty j.val

private noncomputable def getColEntry (ct : BinTree11 ℕ) (k : ℕ) : ℤ :=
  extractSlot (ct.getD 0 (k / 3)) (k % 3)

noncomputable def y (k j : I) : ℤ := getColEntry (yColTree j) k.val

noncomputable def col (j : I) : Z := fun k => (y k j : ℝ) / 1000

noncomputable def Y : Z →ₗ[ℝ] Z where
  toFun w := ∑ j, w j • col j
  map_add' x z := by simp [add_smul, sum_add_distrib]
  map_smul' t x := by simp [smul_sum, mul_smul]

private noncomputable def evalZCol (ct : BinTree11 ℕ) : Row → ℤ
  | [] => 0
  | (k, c) :: r => c * getColEntry ct k.val + evalZCol ct r

private theorem evalR6_col (j : I) (r : Row) :
    evalR (10^6) (col j) r = (evalZCol (yColTree j) r : ℝ) / 10^9 := by
  induction r with
  | nil => simp [evalR, evalZCol]
  | cons a r ih =>
    rcases a with ⟨k, c⟩
    simp only [evalR, evalZCol, col, y, ih, Int.cast_add, Int.cast_mul]
    ring

private noncomputable def colEntriesOk (ct : BinTree11 ℕ) : Bool :=
  (List.finRange 110).all fun k => Nat.ble (getColEntry ct k.val).natAbs 10000

private noncomputable def rowErrSum (r : Row) (i : I) : List (I × BinTree11 ℕ) → ℕ
  | [] => 0
  | (j, ct) :: rest =>
    (evalZCol ct r - (if Nat.beq i.val j.val then 1000000000 else 0)).natAbs +
      rowErrSum r i rest

private noncomputable def checkNewtonWithCols (cols : List (I × BinTree11 ℕ)) : Bool :=
  (cols.all fun p => colEntriesOk p.2) &&
  ((List.finRange 110).all fun i => Nat.ble (rowErrSum (jac6 i) i cols) 200000000)

private noncomputable def checkNewton1000 : Bool :=
  checkNewtonWithCols ((List.finRange 110).map fun j => (j, yColTree j))

private def NewtonGuarantee : Prop :=
  (∀ k j : I, (y k j).natAbs ≤ 10000) ∧
  (∀ i : I, rowErrSum (jac6 i) i ((List.finRange 110).map fun j => (j, yColTree j)) ≤ 200000000)

private theorem mkNewtonGuarantee (h : checkNewton1000 = true) : NewtonGuarantee := by
  unfold checkNewton1000 checkNewtonWithCols at h
  have hb := (Bool.and_eq_true _ _).mp h
  refine ⟨fun k j => ?_, fun i => Nat.le_of_ble_eq_true (List.all_eq_true.mp hb.2 i (List.mem_finRange i))⟩
  have hmem : (j, yColTree j) ∈ (List.finRange 110).map (fun j => (j, yColTree j)) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hcol := List.all_eq_true.mp hb.1 (j, yColTree j) hmem
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hcol k (List.mem_finRange k))

open Lean in
local elab "newton1000_11_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkNewtonGuarantee) p

private theorem newton1000_ok : NewtonGuarantee := newton1000_11_kernel%

private theorem col_entry_le (k j : I) : |(col j) k| ≤ 10 := by
  have hk := newton1000_ok.1 k j
  have hint : |y k j| ≤ (10000 : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hreal : |(y k j : ℝ)| ≤ 10000 := by exact_mod_cast hint
  unfold col
  rw [abs_div, show |(1000 : ℝ)| = 1000 by norm_num]
  linarith

private theorem col_norm_le (j : I) : ‖col j‖ ≤ 10 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro k
  rw [Real.norm_eq_abs]
  exact col_entry_le k j

private theorem rowErrSum_map (r : Row) (i : I) (js : List I) :
    (rowErrSum r i (js.map fun j => (j, yColTree j)) : ℝ) =
      (js.map fun j => |(evalZCol (yColTree j) r : ℝ) - (if i = j then (10^9 : ℝ) else 0)|).sum := by
  induction js with
  | nil => simp [rowErrSum]
  | cons j js ih =>
    simp only [List.map_cons, rowErrSum, Nat.cast_add, ih, List.sum_cons]
    congr 1
    have hbeq : (if Nat.beq i.val j.val then (1000000000 : ℤ) else 0) =
        if i = j then 10^9 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · have hne : Nat.beq i.val j.val = false := by
          rw [Bool.eq_false_iff]; intro e; exact h (Fin.ext (Nat.beq_eq.mp e))
        simp [h, hne]
    rw [hbeq]
    set z : ℤ := evalZCol (yColTree j) r - if i = j then 10^9 else 0
    have hz : (z.natAbs : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hz]
    simp only [z, Int.cast_sub]
    split <;> norm_num

private theorem sum_bound (w a : Z) {r : ℝ} (h : ∀ i, |a i| ≤ r) :
    |∑ j, w j * a j| ≤ 110 * (‖w‖ * r) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hb : ∀ i ∈ univ, |w i * a i| ≤ ‖w‖ * r := by
    intro i _
    rw [abs_mul]
    exact mul_le_mul (coord w i) (h i) (abs_nonneg _) (norm_nonneg _)
  simpa [I] using sum_le_card_nsmul _ _ _ hb

theorem Y_bound (w : Z) : ‖Y w‖ ≤ 1100 * ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(∑ j, w j • col j) i| ≤ _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply (sum_bound w (fun j => col j i) (fun j => col_entry_le i j)).trans
  linarith [norm_nonneg w]

theorem error_bound (w : Z) : ‖J (Y w) - w‖ ≤ ‖w‖ / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(J (∑ j, w j • col j)) i - w i| ≤ _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrew : (∑ j : I, w j * J (col j) i) - w i =
      ∑ j : I, w j * (J (col j) i - if i = j then 1 else 0) := by
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [hrew]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ (univ : Finset I),
      |w j * (J (col j) i - if i = j then 1 else 0)| ≤
        ‖w‖ * |J (col j) i - if i = j then 1 else 0| := by
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (coord w j) (abs_nonneg _)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  suffices hrow : (∑ j : I, |J (col j) i - if i = j then 1 else 0|) ≤ 1 / 2 by
    nlinarith [norm_nonneg w]
  have hcell (j : I) :
      |J (col j) i - if i = j then 1 else 0| ≤
        24 / 100000 + |(evalZCol (yColTree j) (jac6 i) : ℝ) - if i = j then 10^9 else 0| / 10^9 := by
    have hd := J_sub_jac6 (col j) i
    have hn := col_norm_le j
    have hd' : |J (col j) i - evalR (10^6) (col j) (jac6 i)| ≤ 24 / 100000 := by linarith
    have heq : J (col j) i - (if i = j then 1 else 0) =
        (J (col j) i - evalR (10^6) (col j) (jac6 i)) +
        (evalR (10^6) (col j) (jac6 i) - if i = j then 1 else 0) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add hd' ?_)
    rw [evalR6_col]
    have hite : (if i = j then (1 : ℝ) else 0) = (if i = j then (10^9 : ℝ) else 0) / 10^9 := by
      split <;> norm_num
    rw [hite, ← sub_div, abs_div, show |(10^9 : ℝ)| = 10^9 by norm_num]
  refine (sum_le_sum fun j _ => hcell j).trans ?_
  rw [sum_add_distrib]
  simp only [div_eq_mul_inv, ← sum_mul]
  have hconst : (∑ _j : I, (24 : ℝ)) = 110 * 24 := by simp [I]
  have hsum_eq : (∑ j : I, |(evalZCol (yColTree j) (jac6 i) : ℝ) - if i = j then 10^9 else 0|) =
      (rowErrSum (jac6 i) i ((List.finRange 110).map fun j => (j, yColTree j)) : ℝ) := by
    rw [rowErrSum_map, Fin.sum_univ_def]
  have hrow_nat := newton1000_ok.2 i
  have hrow_real : (rowErrSum (jac6 i) i ((List.finRange 110).map fun j => (j, yColTree j)) : ℝ) ≤
      200000000 := by exact_mod_cast hrow_nat
  rw [hconst, hsum_eq]
  linarith

theorem coercive (x : Z) : ‖x‖ ≤ 2200 * ‖J x‖ := by
  have lower (w : Z) : ‖w‖ ≤ 2 * ‖J (Y w)‖ := by
    have h := norm_sub_le (J (Y w)) (J (Y w) - w)
    rw [sub_sub_cancel] at h
    linarith only [h, error_bound w]
  have inj : Function.Injective Y := by
    apply (injective_iff_map_eq_zero Y).mpr
    intro w hw
    have h := lower w
    simpa [hw] using h
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective inj x
  linarith only [lower w, Y_bound w]

theorem jac_bij : Function.Bijective J := by
  have h : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    simpa [hx] using coercive x
  exact ⟨h, LinearMap.surjective_of_injective h⟩

def A := (LinearEquiv.ofBijective J jac_bij).symm
theorem right (x : Z) : J (A x) = x :=
  (LinearEquiv.ofBijective J jac_bij).apply_symm_apply x

def T (x : Z) := x - A (F x)

theorem contraction {x z : Z} (hx : x ∈ box) (hz : z ∈ box) :
    ‖T x - T z‖ ≤ (1 / 2) * ‖x - z‖ := by
  have h := coercive (T x - T z)
  have e : J (T x - T z) = -(F x - F z - J (x - z)) := by
    unfold T
    simp only [map_sub, right]
    abel
  rw [e, norm_neg] at h
  linarith only [h, remainder hx hz, norm_nonneg (x - z)]

theorem in_box (x : Z) : x ∈ box ↔ ‖x - mid‖ ≤ 1 / 10^65 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10^65)]
  simp only [box, Set.mem_ofPred_eq, Pi.sub_apply, Real.norm_eq_abs]

theorem maps : Set.MapsTo T box box := by
  have hm : mid ∈ box := by rw [in_box]; simp
  have err : ‖T mid - mid‖ ≤ (1 / 2) * (1 / 10^65) := by
    have he := coercive (A (F mid))
    rw [right] at he
    rw [show T mid - mid = -A (F mid) by unfold T; abel, norm_neg]
    linarith only [he, residual]
  intro x hx
  rw [in_box]
  have tri := norm_add_le (T x - T mid) (T mid - mid)
  rw [sub_add_sub_cancel] at tri
  linarith only [tri, contraction hx hm, (in_box x).mp hx, err]

theorem root_unique : ∃! z, Root z := by
  have hy (v : Z) : A v = 0 ↔ v = 0 := by simp
  apply root_of_contraction A hy (⟨1 / 2, by norm_num⟩ : NNReal) maps
  constructor
  · change (1 : ℝ) / 2 < 1
    norm_num
  apply LipschitzWith.of_dist_le_mul
  intro x z
  change dist (T x.val) (T z.val) ≤ (1 / 2 : ℝ) * dist x.val z.val
  rw [dist_eq_norm, dist_eq_norm]
  exact contraction x.property z.property

end
end Cover11.Newton
