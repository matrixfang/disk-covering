import DiskCovering.N21.Exact.E21Polys
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Lean

namespace Cover21.Newton
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev I := Fin 173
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

def addTermJac (num : BinTree ℤ) (scale : ℤ) : TermF → Row → Row
  | .const _, r => r
  | .var c u, r => insertRow u (c * scale) r
  | .prod c u v, r =>
    insertRow u (c * num.getD 0 v.val) (insertRow v (c * num.getD 0 u.val) r)

def polyJac (num : BinTree ℤ) (scale : ℤ) (p : PolyF) : Row :=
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

noncomputable def jac (i : I) : Row := polyJac numTree (10^88) (fPoly i)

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
private def evalTermInt (num : BinTree ℤ) : TermF → ℤ
  | .const c => c * 10^176
  | .var c u => c * num.getD 0 u.val * 10^88
  | .prod c u v => c * num.getD 0 u.val * num.getD 0 v.val

private def evalPolyIntRight (num : BinTree ℤ) : PolyF → ℤ
  | [] => 0
  | t :: ts => evalTermInt num t + evalPolyIntRight num ts

private theorem evalTermF_mid (t : TermF) :
    evalTermF mid t = (evalTermInt numTree t : ℝ) / 10^176 := by
  cases t with
  | const c =>
    simp only [evalTermF, evalTermInt, castCoeff_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  | var c u =>
    simp only [evalTermF, evalTermInt, castCoeff_eq, mid, ← numTree_eq u,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  | prod c u v =>
    simp only [evalTermF, evalTermInt, castCoeff_eq, mid, ← numTree_eq u, ← numTree_eq v,
      Int.cast_mul]
    ring

private theorem evalPolyFRight_mid (p : PolyF) :
    evalPolyFRight mid p = (evalPolyIntRight numTree p : ℝ) / 10^176 := by
  induction p with
  | nil => simp [evalPolyFRight, evalPolyIntRight]
  | cons t ts ih =>
    simp only [evalPolyFRight, evalPolyIntRight, evalTermF_mid, ih, Int.cast_add]
    ring

private noncomputable def checkResiduals : Bool :=
  (List.finRange 173).all fun i =>
    Nat.ble (evalPolyIntRight numTree (fPoly i)).natAbs (10^101)

private def ResidualGuarantee : Prop :=
  ∀ i : I, (evalPolyIntRight numTree (fPoly i)).natAbs ≤ 10^101

private theorem mkResidualGuarantee (h : checkResiduals = true) : ResidualGuarantee :=
  fun i => Nat.le_of_ble_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

open Lean in
local elab "residual_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkResidualGuarantee) p

private theorem residual_int_ok : ResidualGuarantee := residual_kernel%

theorem residual : ‖F mid‖ ≤ 1 / 10^75 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs, ← eval_fPoly mid i, evalPolyF_eq_right, evalPolyFRight_mid]
  have hchk := residual_int_ok i
  have hint : |evalPolyIntRight numTree (fPoly i)| ≤ (10^101 : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hreal : |(evalPolyIntRight numTree (fPoly i) : ℝ)| ≤ (10 : ℝ)^101 := by
    exact_mod_cast hint
  rw [abs_div, show |(10 : ℝ)^176| = (10 : ℝ)^176 by norm_num]
  linarith

-- 2. Quadratic Taylor remainder and Jacobian truncation weight
private def termQuadWeight : TermF → ℕ
  | .prod c _ _ => c.natAbs
  | _ => 0

private def polyQuadWeight : PolyF → ℕ
  | [] => 0
  | t :: ts => termQuadWeight t + polyQuadWeight ts

private theorem term_rem_bound {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (t : TermF) (r : Row) :
    |(evalTermF x t - evalTermF z t) + evalR (10^88) (x - z) r -
      evalR (10^88) (x - z) (addTermJac numTree (10^88) t r)| ≤
      (termQuadWeight t : ℝ) * (2 / 10^65 * ‖x - z‖) := by
  cases t with
  | const c =>
    simp [evalTermF, addTermJac, termQuadWeight]
  | var c u =>
    have heq : (evalTermF x (.var c u) - evalTermF z (.var c u)) + evalR (10^88) (x - z) r -
        evalR (10^88) (x - z) (addTermJac numTree (10^88) (.var c u) r) = 0 := by
      simp only [evalTermF, addTermJac, evalR_insertRow, castCoeff_eq, Pi.sub_apply,
        Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    rw [heq, abs_zero]
    simp [termQuadWeight]
  | prod c u v =>
    have heq : (evalTermF x (.prod c u v) - evalTermF z (.prod c u v)) + evalR (10^88) (x - z) r -
        evalR (10^88) (x - z) (addTermJac numTree (10^88) (.prod c u v) r) =
        (c : ℝ) * (x u * x v - z u * z v - mid v * (x u - z u) - mid u * (x v - z v)) := by
      simp only [evalTermF, addTermJac, evalR_insertRow, castCoeff_eq, Pi.sub_apply,
        mid, ← numTree_eq u, ← numTree_eq v, Int.cast_mul]
      ring
    rw [heq, abs_mul]
    have habs : |(c : ℝ)| = (c.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs]
    simpa only [termQuadWeight] using
      mul_le_mul_of_nonneg_left (term_error hx hz u v) (Nat.cast_nonneg c.natAbs)

private theorem poly_rem_bound {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (ts : PolyF) (r : Row) :
    |(evalPolyFRight x ts - evalPolyFRight z ts) + evalR (10^88) (x - z) r -
      evalR (10^88) (x - z) (ts.foldl (fun acc t => addTermJac numTree (10^88) t acc) r)| ≤
      (polyQuadWeight ts : ℝ) * (2 / 10^65 * ‖x - z‖) := by
  induction ts generalizing r with
  | nil => simp [evalPolyFRight, polyQuadWeight]
  | cons t ts ih =>
    let r' := addTermJac numTree (10^88) t r
    have hsplit :
        (evalPolyFRight x (t :: ts) - evalPolyFRight z (t :: ts)) + evalR (10^88) (x - z) r -
          evalR (10^88) (x - z) ((t :: ts).foldl (fun acc s => addTermJac numTree (10^88) s acc) r) =
        ((evalTermF x t - evalTermF z t) + evalR (10^88) (x - z) r - evalR (10^88) (x - z) r') +
        ((evalPolyFRight x ts - evalPolyFRight z ts) + evalR (10^88) (x - z) r' -
          evalR (10^88) (x - z) (ts.foldl (fun acc s => addTermJac numTree (10^88) s acc) r')) := by
      simp only [evalPolyFRight, List.foldl_cons, r']
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 := term_rem_bound hx hz t r
    have h2 := ih r'
    dsimp only [r'] at h2 ⊢
    simp only [polyQuadWeight, Nat.cast_add, add_mul]
    linarith

private def QuadWeightGuarantee : Prop :=
  ∀ i : I, 2 * polyQuadWeight (fPoly i) ≤ 20

private theorem mkQuadWeightGuarantee
    (h : ((List.finRange 173).all fun k => Nat.ble (2 * polyQuadWeight (fPoly k)) 20) = true) :
    QuadWeightGuarantee :=
  fun i => Nat.le_of_ble_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

open Lean in
local elab "quadWeight_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkQuadWeightGuarantee) p

private theorem quadWeight_le : QuadWeightGuarantee := quadWeight_kernel%

theorem remainder {x z : Z} (hx : x ∈ box) (hz : z ∈ box) :
    ‖F x - F z - J (x - z)‖ ≤ 1 / 10^55 * ‖x - z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |F x i - F z i - evalR (10^88) (x - z) (jac i)| ≤ _
  rw [← eval_fPoly x i, ← eval_fPoly z i, evalPolyF_eq_right, evalPolyF_eq_right]
  have hrem := poly_rem_bound hx hz (fPoly i) []
  simp only [evalR, add_zero] at hrem
  unfold jac polyJac
  have hqw : (2 : ℝ) * (polyQuadWeight (fPoly i) : ℝ) ≤ 20 := by exact_mod_cast quadWeight_le i
  have hnn : 0 ≤ ‖x - z‖ := norm_nonneg _
  refine hrem.trans ?_
  have hmul : (polyQuadWeight (fPoly i) : ℝ) * (2 / 10^65 * ‖x - z‖) =
      (2 * (polyQuadWeight (fPoly i) : ℝ)) * (1 / 10^65 * ‖x - z‖) := by ring
  rw [hmul]
  nlinarith

-- 3. 6-digit truncated Jacobian & 3-digit packed approximate inverse (32-bit integer arithmetic)
private def S82 : ℤ := 10^82

private noncomputable def num6Tree : BinTree ℤ := (.node (840524) (.node (208937) (.node (600051) (.node (897503) (.node (-897504) (.node (455615) (.node (-673632) (.node (9636) .empty .empty) .empty) (.node (28780) (.node (15463) .empty .empty) .empty)) (.node (918663) (.node (-700594) (.node (10839) .empty .empty) .empty) (.node (15079) .empty .empty))) (.node (211314) (.node (-423832) (.node (459582) (.node (12585) .empty .empty) .empty) (.node (21188) (.node (4911) .empty .empty) .empty)) (.node (-993761) (.node (-247003) (.node (11407) .empty .empty) .empty) (.node (22418) .empty .empty)))) (.node (423831) (.node (-600052) (.node (-211315) (.node (700593) (.node (5061) .empty .empty) .empty) (.node (13257) (.node (3704) .empty .empty) .empty)) (.node (212517) (.node (-340762) (.node (22418) .empty .empty) .empty) (.node (11052) .empty .empty))) (.node (-343260) (.node (838305) (.node (0) (.node (5061) .empty .empty) .empty) (.node (17863) (.node (3419) .empty .empty) .empty)) (.node (-838306) (.node (247002) (.node (21649) .empty .empty) .empty) (.node (7059) .empty .empty))))) (.node (796851) (.node (668684) (.node (-796852) (.node (0) (.node (340761) (.node (20421) .empty .empty) .empty) (.node (18296) (.node (3419) .empty .empty) .empty)) (.node (673631) (.node (-551874) (.node (8282) .empty .empty) .empty) (.node (20920) .empty .empty))) (.node (-455616) (.node (468227) (.node (211314) (.node (5090) .empty .empty) .empty) (.node (13025) (.node (5845) .empty .empty) .empty)) (.node (-918664) (.node (-459583) (.node (17399) .empty .empty) .empty) (.node (21230) .empty .empty)))) (.node (0) (.node (-208938) (.node (-668685) (.node (551873) (.node (6005) .empty .empty) .empty) (.node (15079) (.node (5838) .empty .empty) .empty)) (.node (-212518) (.node (0) (.node (11407) .empty .empty) .empty) (.node (21188) .empty .empty))) (.node (343259) (.node (993760) (.node (-211315) (.node (8542) .empty .empty) .empty) (.node (11126) .empty .empty)) (.node (-468228) (.node (11793) (.node (24657) .empty .empty) .empty) (.node (10839) .empty .empty)))))) (.node (656209) (.node (285645) (.node (-476270) (.node (285645) (.node (15833) (.node (613125) (.node (24657) .empty .empty) .empty) (.node (28780) (.node (19840) .empty .empty) .empty)) (.node (-739068) (.node (190392) (.node (9636) .empty .empty) .empty) (.node (20206) .empty .empty))) (.node (-54194) (.node (883607) (.node (-666170) (.node (12585) .empty .empty) .empty) (.node (15324) (.node (3704) .empty .empty) .empty)) (.node (-395042) (.node (-317009) (.node (15463) .empty .empty) .empty) (.node (11192) .empty .empty)))) (.node (-822484) (.node (840524) (.node (-476270) (.node (190392) (.node (5090) .empty .empty) .empty) (.node (11126) (.node (5845) .empty .empty) .empty)) (.node (-977158) (.node (-247012) (.node (21230) .empty .empty) .empty) (.node (11793) .empty .empty))) (.node (350292) (.node (111535) (.node (-666170) (.node (7059) .empty .empty) .empty) (.node (13025) (.node (5838) .empty .empty) .empty)) (.node (883607) (.node (69087) (.node (20421) .empty .empty) .empty) (.node (9030) .empty .empty))))) (.node (-133050) (.node (-820844) (.node (656209) (.node (-403325) (.node (41060) (.node (21649) .empty .empty) .empty) (.node (20920) (.node (6234) .empty .empty) .empty)) (.node (-977158) (.node (613125) (.node (11192) .empty .empty) .empty) (.node (18296) .empty .empty))) (.node (350292) (.node (545201) (.node (-559639) (.node (6005) .empty .empty) .empty) (.node (17863) (.node (6234) .empty .empty) .empty)) (.node (545201) (.node (105706) (.node (19840) .empty .empty) .empty) (.node (8542) .empty .empty)))) (.node (-133050) (.node (-403325) (.node (-820844) (.node (-317009) (.node (14969) .empty .empty) .empty) (.node (20206) (.node (4911) .empty .empty) .empty)) (.node (111535) (.node (105706) (.node (13567) .empty .empty) .empty) (.node (15324) .empty .empty))) (.node (-54194) (.node (-395042) (.node (41060) (.node (9030) .empty .empty) .empty) (.node (13257) .empty .empty)) (.node (-739068) (.node (11052) (.node (17399) .empty .empty) .empty) (.node (8282) .empty .empty)))))))

private noncomputable def checkNum6Tree : Bool :=
  (List.finRange 173).all fun i =>
    intEqZero (num6Tree.getD 0 i.val - (numTree.getD 0 i.val) / S82)

private def Num6Guarantee : Prop :=
  ∀ i : I, num6Tree.getD 0 i.val = (numTree.getD 0 i.val) / S82

private theorem mkNum6Guarantee (h : checkNum6Tree = true) : Num6Guarantee := by
  intro i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  rw [intEqZero_iff] at hi
  omega

open Lean in
local elab "num6_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkNum6Guarantee) p

private theorem num6Tree_eq : Num6Guarantee := num6_kernel%

private theorem mid_sub_num6 (i : I) :
    |mid i - (((num6Tree.getD 0 i.val : ℤ) : ℝ) / 10^6)| ≤ 1 / 10^6 := by
  rw [mid, ← numTree_eq i, num6Tree_eq i]
  let N := numTree.getD 0 i.val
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

private noncomputable def jac6 (i : I) : Row := polyJac num6Tree (10^6) (fPoly i)

private theorem term_jac6_diff (u : Z) (t : TermF) (r88 r6 : Row) :
    |(evalR (10^88) u (addTermJac numTree (10^88) t r88) - evalR (10^88) u r88) -
      (evalR (10^6) u (addTermJac num6Tree (10^6) t r6) - evalR (10^6) u r6)| ≤
      (termQuadWeight t : ℝ) * (2 / 10^6 * ‖u‖) := by
  cases t with
  | const c =>
    simp [addTermJac, termQuadWeight]
  | var c k =>
    have heq : (evalR (10^88) u (addTermJac numTree (10^88) (.var c k) r88) - evalR (10^88) u r88) -
        (evalR (10^6) u (addTermJac num6Tree (10^6) (.var c k) r6) - evalR (10^6) u r6) = 0 := by
      simp only [addTermJac, evalR_insertRow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    rw [heq, abs_zero]
    simp [termQuadWeight]
  | prod c k l =>
    have heq : (evalR (10^88) u (addTermJac numTree (10^88) (.prod c k l) r88) - evalR (10^88) u r88) -
        (evalR (10^6) u (addTermJac num6Tree (10^6) (.prod c k l) r6) - evalR (10^6) u r6) =
        (c : ℝ) * ((mid l - ((num6Tree.getD 0 l.val : ℤ) : ℝ) / 10^6) * u k +
          (mid k - ((num6Tree.getD 0 k.val : ℤ) : ℝ) / 10^6) * u l) := by
      simp only [addTermJac, evalR_insertRow, mid, ← numTree_eq k, ← numTree_eq l, Int.cast_mul]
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

private theorem poly_jac6_diff (u : Z) (ts : PolyF) (r88 r6 : Row) :
    |(evalR (10^88) u (ts.foldl (fun acc t => addTermJac numTree (10^88) t acc) r88) - evalR (10^88) u r88) -
      (evalR (10^6) u (ts.foldl (fun acc t => addTermJac num6Tree (10^6) t acc) r6) - evalR (10^6) u r6)| ≤
      (polyQuadWeight ts : ℝ) * (2 / 10^6 * ‖u‖) := by
  induction ts generalizing r88 r6 with
  | nil => simp [polyQuadWeight]
  | cons t ts ih =>
    let r88' := addTermJac numTree (10^88) t r88
    let r6' := addTermJac num6Tree (10^6) t r6
    have hsplit :
        (evalR (10^88) u ((t :: ts).foldl (fun acc s => addTermJac numTree (10^88) s acc) r88) - evalR (10^88) u r88) -
          (evalR (10^6) u ((t :: ts).foldl (fun acc s => addTermJac num6Tree (10^6) s acc) r6) - evalR (10^6) u r6) =
        ((evalR (10^88) u r88' - evalR (10^88) u r88) - (evalR (10^6) u r6' - evalR (10^6) u r6)) +
        ((evalR (10^88) u (ts.foldl (fun acc s => addTermJac numTree (10^88) s acc) r88') - evalR (10^88) u r88') -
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
    |J u i - evalR (10^6) u (jac6 i)| ≤ 20 / 10^6 * ‖u‖ := by
  have h := poly_jac6_diff u (fPoly i) [] []
  simp only [evalR, sub_zero] at h
  change |J u i - evalR (10^6) u (jac6 i)| ≤ _ at h
  have hqw : (2 : ℝ) * (polyQuadWeight (fPoly i) : ℝ) ≤ 20 := by exact_mod_cast quadWeight_le i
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
local elab "packedInvTriples%" s:str : term => do
  let arr := decodeBase46 s.getString
  let natTy := mkConst ``Nat
  let colTreeTy := mkApp (mkConst ``BinTree) natTy
  let mut cols : Array Expr := Array.mkEmpty 173
  for j in [:173] do
    let mut ts : Array Expr := Array.mkEmpty 58
    for t in [:58] do
      ts := ts.push (mkRawNatLit arr[j * 58 + t]!)
    cols := cols.push (buildBinTreeExpr natTy ts 0 1)
  return buildBinTreeExpr colTreeTy cols 0 1

private noncomputable def invTripleForest : BinTree (BinTree ℕ) := packedInvTriples% "o~wzXmpr(YYcV[SbR)rpfVrYx{(lZ[ozv^{(xbhrwt]S)ev^b~qlQ)txYpPjuP)njSy}qn}(xWetwcVQ)vWVZgVkR)SgmscPqP)qmkggX^~(RXdSTsxR)vXRTkSw_)fyUVdQYx(s~eZgu~|(`gWfTkw~(z|Rdp_r{(y_gcdwkS)XXhf{RsQ)pWtnggeS)Rf_xy|lR)nhkRn_f|(|Ppz[Rz}(iYsar~uP)Qmu|jdS}(b{cSfwTR)xvnsv~iQ)po|a`|ZQ)gUqksQs~(sp^ypevP)TevjZnhQ){aVrPbrP)h}zspevP)YuThomyP)wkR{|qxP)u[zWvWyP)u[zWvWyP)u[zWvWyP)lgWRs{SR)kfwdfPqP)[eh[vkYQ)hrsefdQQ)}spx`q}P)Vj}wT]xP)e{ySnu|P)c|e~t`|P)^VuPbizP)rST{t`|P)_d}YRm~P)l`~[Rm~P)cxhWbizP)bb|i~|UQ)Y|hbznoP)wWUPbizP)t|[YZ~zP)}ndeSe{P)|_]q{y{P)V|fuT[^q(ShVRS^UR)jTu}seU|(xRZ}n}k{(VkP^uqSS)][RhPjiQ){X`^kzvP)~^PZSmt}(h{[~pxVQ)f_[cn]ZR)nZQrSTuP)}Vz`rmc~(lq_TPxrR)SkmQqoU{(VT]~}ujx({~U]ytT}(f_av{X{~(c_y_w]R|(n}tPoxaS)mjlm|yoQ)Z_bqdd[S)[gqmuvfQ)bpkqsex|(ngqh|U~}(_}jXezvP)qXUZ`c^}(]sivtsPR)kj~_q]gQ)qfof`|ZQ)sQnakov~(esb|izvP)halQeo^Q)zV`RfPqP)_]shw~uP)Wf|shSzP)T^ZWvWyP)v[zWvWyP)v[zWvWyP)u[zWvWyP)WqWhxnVR)iSyRa^nP)~svn{^]Q)n~ePX`RQ)aqQz`q}P)whnxT]xP)s|YSnu|P)c|e~t`|P)]VuPbizP)fb{o{y{P)le^YRm~P)`nvPYW~P)}zWVbizP)nSUuwcVQ)ufpkW{qP)kVuPbizP)QodeSe{P)q|[YZ~zP)|_]q{y{P)fs{_uYRv(ee~zfazU)fZasfUqv(Xjk]aRtu(rZkszpyV){pSZRVpR)RnjqRVfP)jP{p}UQ{(n_}`Sx[Q)Xgjp_{hV)_r|xfly}(cuvYjtr{(`ebivXTU)dlZ~}|ia)_~rmZsZp(So`yYobz(jptiS^d}(XzfZslsu(rlZtRWnW)P{]glzQS)TnVm^|VW)x{cP[v^^)[z[SXzku(sRoru^w{(iXPXb}]P)m]fxPtyx(dVfg}apS)yeTeThlR)h_tqgjdQ)PzchndS}(t]^yYsnP)zxwpW]n}(UZs_qxVQ)j}rwXW~P)x`yUvWyP)]xjpT]xP)S^ZWvWyP)hqSdSe{P)Y^ZWvWyP)y_asqxcP)yfuTZc[Q)xfnReXtP)_w|naizP)ukYk{y{P)UzlZZ~zP)n^|q{y{P)~ut{XW~P)iUXlg[}P)gPub_yQQ)|v^_m}PQ)vY~m~|UQ)WPSR{RPQ)zU~u{y{P)PQhj^RUQ)mRt{t`|P)q]d|aizP)YQe|t`|P)[alp{y{P){YP^pTWR)Q`v]RoX~(kzf{RsjV)[zXrsWPY)`Sl]hSqr([TZYjc}z([jx{wtXw(UkeRcPVU)_vWk]YRv(Uwon_Z}}(|vmlgly}(ahogonwU)zbPueTmz(P]}ZVQU~(SYVTn~qV)etoj[]vS)WsYgTzVS)~av~bTh])Ql[_WgQs(lisgbbsv(l`lqPyWw(Wwhbs]]~(nWxc{apS)ikh_eauS)yv^Wx}]P)}{ceZopX)Y{PjWzku(TrXo||js(tTdRnihx(}^|qkfQU)unu^WsnP)Pvrul}PQ)nhTfSe{P)a~bcomyP)}gS}|qxP)b_jVvWyP)gsR}izvP)Yq^SqxVQ)Xnrk]nhQ)tXdrwcVQ)|qukRm~P)hUXlg[}P)wjlVRm~P)lTov{y{P)wx][Z~zP)qmTfSe{P)TZuwdlTQ)XgnReXtP)jmTxY~zP)fvT_`q}P)toPZ^RUQ)_bvscawP)u{tWus]Q)sbrTTe{P)rmTfSe{P)s]d|aizP)aS^q`q}P)]d[o{y{P)oehut~uP){sv]UoQR)rvxWsbez(dg}mmrwy(ktSz{_PT){Xani[qQ)RjRjrevP)pSW}r]u|(clzd]feQ)hPkcw^]Q)S]otQ]UP)U^ffiPg}(|pRgSWYS)muYp[hW}(troZ}Pau(Uw}XfQu{(z{PyXqg~(Xm_hnwez(wVenn]eT)vYx|ZkRR)s|w]ggXT)jux|w~mz(gaZuWeg{(dqccs`~|(xdpbsnoP)dX{PqrR|({wQVgSbR)gsT{ReoQ)vtXqgrgQ)tXz~pjY~(boisirsP)Wma[^RUQ)Uhar]^nP)t}|y]ntP)c^~whSzP)a~bcomyP)v[zWvWyP)vkR{|qxP)u[zWvWyP)uhl`RQ`Q)^ptq_RbP)ZsYZrhsQ)Puq|UpXQ)fPn`YW~P)y__whSzP)tc[o{y{P)dltfSe{P){_]q{y{P)YQe|t`|P)X~gizRPQ)e|e~t`|P)XbWlSe{P)`^TbzRPQ)wgV}l}PQ)wPgSbizP)v|[YZ~zP)P~kXZ~zP)[alp{y{P)QScl}dcR)yhpmd~_~(uy~~s}Tz(bvobfthy(uQp_S^`T)b~PZvhsQ){z^}kzvP)a^hdlrR|(TwmwnejQ)bq]pssu~(SWasdrPP)fc^kjdS}(yTlsP{oS)e[xpsbo|(Zruhp_vu(|impVUy{(s}|oYid~(`spnsrwy(]qg{RhvT)tsgc`fXR)T~TgZnfT)cynP]Zg|(qhoRXp]z(Rc]zPxj|(fhrhVRbP)P^nYyT~{({RWU~tiR)lRoZ`qqQ)bpssxqlQ)TjPQU}z}(XjkP}arP)[cfqpxVQ)njSUTmt}(`RgpZ~zP)gsWTu`|P)ZckZcawP)t[zWvWyP)V|inT]xP)t[zWvWyP)eve}[nhQ)muimjSWP)ziUzyf`Q)ss`ZpQZQ)]{wjzRPQ)p[~d~iuP)uiQ[zRPQ)ts}^Z~zP)Yalp{y{P){~T}t`|P)rx`[yZSQ)UvvRu`|P)XbWlSe{P)WXtWb|ZQ)hrn_Z~zP)kosQ|y{P)[Zt}aizP)P~kXZ~zP)Zalp{y{P)}kaZzRPQ)y}TT[jcx(PqTY~bS{(VPtijobz(mlSfiTnS)]}l`bqqQ)xaVWfXtP)VSzYX{g}(Qs}SqxVQ)_f[snSrz(oyjTePqP)`ZXm~fU~(rqUzkeQS)bzQuhojP)uZspeTPq(mj_v_SY|(Yblz^lm~(P`|_|sT{(cPbccd~S)fSnnWhxQ)q`i~_ixS)wwTsqeSP)uwSaXchP)a^whbam}(usPyn`|P)qvb}vxe|(]k~`}i]R)Zz}VainQ)[Qc}y^]Q)pRXPilm~(RU`Sx~uP)QdVVjzvP)T[~[{yoQ)v`p`rhPQ)yn]uT]xP)ftilhSzP)ijr{|qxP)u[zWvWyP)u[zWvWyP)hsR}izvP)~PrdoxmR)grXWWxt~(ywil~tRQ)Y_fTaq}P)VQgSbizP)xrccSe{P)zo|Ynu|P)qSVRbizP)rST{t`|P)h~^s`q}P)atnrshPQ)htiYbizP)y{mhvkYQ)TZcfnu|P)U_[dPuRQ)QodeSe{P)omTfSe{P)|_]q{y{P)a{PyYc[Q)Uqlkwme{(aqWdQRp{(pTTXykQ{(`_ojsyVS)i^z[kzjQ)afwRrevP)zWPYyc{}([QvwwcVQ)gtpkyk[}(_PkiaizP)xog[quf~(TV_VXZoR)ww}jouYP)RYWxUypW)hZTiwta|(ehi}v^u~(lbj}y{z{(]xmrmQeS)hZeyu`pQ)mdjxh_bS){lpPQb~~(fPiq`|gP)vo_fely}(X`ZwsZSQ)Tx`etm{|(]a{yXkRR)Z^gjjrgQ)T~ivXc[Q)ZPhWVQx~(^x[cjzvP)|W{YvWyP)b{v^b|ZQ)mWZyku|P)XlmvT]xP)~WySZ~zP)w[zWvWyP)hZkXvWyP)u[zWvWyP)Sekn{y{P)jxcflbTR)u^ZbxkfP)ussn]RUQ){~x[aq}P)bcgkSe{P)aP{WZ~zP){~T}t`|P)~TfQbizP)fb{o{y{P)v`ufg[}P)bTvfzRPQ)oywVbizP)^{|S^RUQ)[{a{{y{P)pfPW_yQQ)`alp{y{P)omTfSe{P)|_]q{y{P)xnVuvZvQ)[wm|~WX|(_x|WaR|z(cQvzR}Yz(a~yWPWYS)YtV_gPeQ)~s}Uv`|P){taupY`}(Xlm~bXhQ)npXqoQgP)o`mRxy{P)xk__VQU~(^TbUegqR)SoRXRj_~(XRiyPczW)rwjzTUV{(]qqhx|n~(Z[Shxpn{(_[_oxfjS)Xx`rthsQ)nwlz`|eS)UxZSU]b~(kWRike`~(Xtl_hdS}(aqx~VRUQ)dScwfUm|(e`ufQQSR)qQPS`^bQ)YyjwfzjQ)ny`pTuk~(pkYUTTuP)oWQsXW~P)z`w~Y~zP)w`PTUee~(VkRivWyP)f[Rwt`|P)jZkXvWyP)]xjpT]xP)fZkXvWyP)iw{~pxVQ)q{lnSQlP)P|]S}iiQ)tp]nsTdQ)bg|~m}PQ)WnxVu`|P)S~kXZ~zP)VzlZZ~zP)p|[YZ~zP)c{{YZ~zP){fmXRm~P)mXnt{y{P)mWUPbizP)SSea_yQQ)Wvm]Z~zP)hg_yT]xP)V`]q{y{P)e[T}aizP){_]q{y{P)am^nU`uQ)xl^hyeU|(xX^fkwez(cS}wx{py({PkPsqvS)a`}pfXhQ)Piu|h[}P)ipSxvpzz(~yTzVWrQ)Vba`njY~(^`^yqs]Q)qfvVUbt|(]wX{TcfS)`Uwko}i~(^ksS|zTX)ajgfrzhT)|nvPx|n~(jgU^Q[zz(k][gVk]T)T|mm}^PR)fReRwvpS)p|UPRuk~(TihotRPQ)pYb_pS~y(k_shjxcP)Rjzyuex|(x~ioqhgR)SUTWkrgQ)pbWoQ`uQ)gc^Zcnj}(_ccZvvrP)zXcxt`|P)eZlRyZSQ)ZgeRW{qP)xzxylVTQ)cf|shSzP)kZkXvWyP)Z]qb[vwP)t[zWvWyP)V`V{PuRQ)tXd`qxVQ)zvWiqxVQ)T^U[^ntP)v{~wUpXQ)|XfxsTpP)eXf[kVTQ)WlPcZ~zP)}}kXZ~zP)omTfSe{P)_m^[nu|P)]xov`q}P)}eVjSe{P){rZgkVTQ)sVjqSe{P)ScsVznoP)fjUhSe{P)R_s{aizP)m^|q{y{P)WQVebakQ)P}o^qYjP)ZyUkab}Z)mwrPSg[u(^mkwamwS)}_cu_nhQ)xvpTflTQ)Tj~oVmQ}(rhSstk|Q)jg_h`Zq~(o^zhbPXR)RubmYxQ~(rjnlWn~R)lwQuhojP)zdWdQ]SS)PPX|VecR)qf~`eel}(uoXb_Tyy(Rvcpcw_T)o~a[^Z{Q)eotYr`nT)yy^vwWyP)iPou}dyS)ostkdWj{(]]XafpjR)kqWgtzzy(Y[gVk}gR)`lb`SQ`Q)]fUmibTR)T`{hY]b~(aQXx|arP)P}Tj[vwP)ucWPm}PQ)fw}U^RUQ)m}lrS{qP)vwn||UYQ)|{rdomyP)PT|[vWyP)s{rdomyP)TQkrpevP)pfyactWQ)nPv[qevP)tmUUsTpP)xbm|UhUQ)_RxcaU_Q)wejbr]sP)vXcxt`|P)wx][Z~zP)c{{YZ~zP)sz]oshPQ)vz_u`q}P)yo|Ynu|P){{pz{y{P)uaWlSe{P)gPv[b|ZQ)s|{mshPQ)wXe~aizP){_]q{y{P)X}]S}iiQ)z|Z~txo~({miRjerV)`xg`zTSv(~zxkfp^S)oXciPjiQ)UdaPzZSQ)Vuh}idj~(ySk|s`pQ)c|V^Q}bP)tdfhzq`R)VnVfp}]P)St_gfz^R)jh|dgd^P)jQ~uad~S)bVebvpjR)RpXTe`w}(ZV_dffiz(do_kT{oS)T{yjiSnQ)`eTrYnfT)i~mt[chP)l`y]blwQ)Pj^xu]]~(og~Zs|lR)Qx]Y}hTz(lyai`URR)p`tdpQZQ)RW{}ZRxQ)fg}yrQgP)aXUbUTuP)YY[YvWyP)~Tdzt`|P)a_jVvWyP)wdXZv`f~(uTetwcVQ)lZkXvWyP)aqUjomyP)s{rdomyP)^^XQZ~zP)_ntyl}PQ)a`Qcnu|P)YS`efwaQ)uvWzt{lP)zUwsWWrQ)]wrcu{lP)tWw|mu|P)}t^^Z~zP)q|[YZ~zP){W{YvWyP)vY{m`q}P)TbUfg[}P)puR~{y{P)^gfiSe{P)vZeczRPQ)npf~XW~P)vx][Z~zP)ib{o{y{P)YQjfwvfQ)~qmTuxo~([Wr^]|oU)vxdRlyrT)jS^pdmTS)bz[f{ncQ)nc`spmyP)[stg]ntP)tfiq`U_Q)agRppmVP)wWfvnmyP)vZ]kuQs~(mql{`X[R)]c_T}yXP)w~S{Yy~S)UoWfwhgR){oxfoly}([[R^{sw{(XXuftkdS)rxV|YWrQ)WuzussgS)zhc}fd^P)o{mRxRsQ)Wix|mrPP)adseocaS)_xmhiyxz(f||TZv_R)~TktV{eQ)wQ}iljdQ)y{xRilm~(XyQqv~uP)u[zWvWyP)vRkVZ~zP)xZbc[vwP)wnscpevP)VUUu_U_Q)gY[YvWyP)bed~|qxP)hZkXvWyP)^Qe|t`|P)tpf~XW~P)he``nu|P)piVbVhUQ)XSyojrgQ)jQvxjzvP)PhYsxvrP)txZUnu|P)treiomyP)rc[o{y{P)nz^ivkYQ)nfxTYW~P){ThW}qxP)r]`^Rm~P)_cgkSe{P)RfTdg[}P)mRyeW`RQ)TzlZZ~zP)n^|q{y{P)zfuTzyoQ)w__hxhi~(WcvmT~SV)STsy`YTU)jntUwg`S)b`aRYhUQ)f^QdjSzP){XlSVhxQ)xrnS~afQ)ZieRv{x~(Zny}Re{P)l`ip_Qb}(iRQwkmmQ)STZs{n{~(zgtoXyrT)QgmZVYyR)UVly`kiS)x_x[zsk|(`[`i{isS)n]uaUx~Q)lgPR^f{R)oazcx~RP)kvx|fz^R)vxR^j[}P)jdWb~YTW)Y]YmT^ax(UVZ|al_S)yg}[hSnQ)z{QdwWmQ)SmVZiUm|([of`jrsP)S^ZWvWyP)kpjnhSzP)V]qb[vwP)lvmoaizP)QgvSawTR)Rk{qhSzP)^ckZcawP)jjr{|qxP)bUdhnu|P)XnvPYW~P)]sWTu`|P)uhmlkVTQ)WycflbTR)UhwehP}~(qTgf_^nP)tiSbg[}P)gjtRjzvP)|yjTnu|P)zYwkjrgQ)PRU~W`RQ)hRsokrsP)PSP]fdQQ)QhQeZ~zP)us{Wnu|P)WoqymY^Q)e[T}aizP)TW_u{y{P)Tcx]gSnQ)mn~vt]sP)}cl{[RlR)Whfvr`zS)[VUacc|T){jxeV]`R)Sm_jfXtP)qRl{{sgS)qRYeaU_Q){fjthwy~(f]UZTe{P)U`Ues]PP)zhPV~pi^)ZRxQy~RP)yQkr[qXS)VeTt|nVR)u~u{UeoQ)sx]mgT}s(Xtc^vReU)bUlja^UR)XpYb}PhV)]mXuaqZP)YTq~bl_S)q]~who[T)zUaqaZTW)vfZh~PQU)y}j}iz^R)~{aVPuuQ)[f]TZnhQ)`rRwdizP)~VlljrsP)[xjpT]xP)edzYcawP)eRt{t`|P)w[nYxcVQ)oZ`eavy|(biiVcawP)Uf|shSzP)vkR{|qxP)wosdSe{P)T[^s{y{P)jjtRjzvP)tbwcshPQ)P^~ZomyP){T_jfP}~(kVXmzq`R)dvRdbq}P)^sWTu`|P)us{Wnu|P)V}~mctWQ)olg[{RPQ)evimzRPQ)hkjm_yQQ)q]djZ~zP)p|[YZ~zP)n{ntoYjP)P[^s{y{P)]~`y{y{P)Qf[SV{eQ)tiXWQVfP)PsiZxRZS)TfdU]fcT)tuhQuQXT)Y_g[X{XR)`cdPy~uP)W~t_[sUR)_[|qUpXQ)TkVt{R]P)vcyromyP)WXV]kVTQ)YcWaPyU])cweYn}]P)|gzQaX~R)ljiy~^PR)RfzrupvQ)UWuhkv`Z)tiUkyqjT)Ruc_zZvQ)uoglez~U)mgvQrxcP)WkVuYv_R)UfcneX[R)YcY}|caS)sWtQx^}T)ixqX{RsQ)hxWibakQ)ygoqewaQ)fQPU_RxQ)TUZTw~uP)Zic||qxP)Zic||qxP)}^s{aizP)ehuhSe{P)ov^TjSWP)kWbc[vwP)rt^^Z~zP)u[zWvWyP)f{p^Se{P)m}t}t`|P)ureiomyP)uTkjshPQ)W^ZWvWyP)qypyizvP)_`y|rhsQ)_vv]h[}P)je``nu|P)^Qe|t`|P)llnpW`RQ)~zUmnu|P)sq~sshPQ)i~reRm~P)f_hmSe{P)Zalp{y{P)yiP~pevP)qY}s{y{P)YS`w{y{P)RjSbWsbQ)cgfXby^P)W`gXQeVS)ddPg]RST)WTYXuPwv(og}gWWdU)gpTrzvrP)s]RUZ~bR)cenf}qxP)aiakTeXP)Y_T}aizP)`^_[|a|R){hdvPl~}(dpUp`y^P)WlljfzQS)]iYz~^PR)gU~^|ZvQ)aXs{ylWV)sm~ognnw(iloXycyQ)`qe[XQz{(kicy^RbP)}]VzWkRR){[`kvsPR)Uink}ZSQ)PzcpyigT)p~mae|gP)QjwmvcyQ)P[uxuT|~({j}e`X~R)gzUbizvP)ijr{|qxP)u[zWvWyP)R}RdomyP)t{rdomyP)k`{[cawP)bpviTTRP)go_{a|ZQ)y]d|aizP)zvbaSe{P)_|e~t`|P)~TfQbizP)Uekn{y{P)hb{o{y{P)altfSe{P)yut{XW~P)zSQsReoQ)s_ZbxkfP)mzZ{^yQQ)kz_u`q}P)QkgZYk_Q)}[zbYk_Q)w~ReRm~P)Y^XnSe{P)~ndeSe{P)UzlZZ~zP)aTiQQuRQ)sY}s{y{P)QUidwvfQ)zTW~kSWP)axaVdwkS)~iV`QmpT)u^mg]Scv({X|QuZfX)~|aXetWQ)b_u|{^sR)VcgQc|ZQ)dlprQb~~([lkxePqP)vglVmxaS)UzspXjk}([]wzpmVP)sth|cohS)bt{igX[R)vZaf_c~Q){Tix]d|V)ni}`^h[w(xsX~m}sQ)X_Pdw]_{(}UyXh[ZP)w|dU|i]R){jqkeX[R)bRuUz`|P){eriufQU)RhcY_chP)s_[~V`uQ)YcrzRj_~(nXim`d[S)}xQqv~uP)u[zWvWyP)p[zWvWyP)t[zWvWyP)gZkXvWyP)VckZcawP)|P`{yvh}(ycbozyoQ)U[gig[}P)bZrwt`|P)~k}[nu|P)qSVRbizP)Uekn{y{P)sST{t`|P)jWUPbizP)hXln`q}P){VcyqTWR)isXWWxt~(d||oZZXQ)nysyXW~P)]Sa_izjQ)TestvkYQ)S[YTm}PQ)PXypSe{P)~ndeSe{P)d{{YZ~zP)l[j|oQZQ)c]mr{y{P)lzk}aakQ)oYSjftdP)TWiyyyVS)YmjWgo[T)abshoxiX)cdY|RmpT)vavuanQP)xW]VussR)agj^ilaP)TWg{VTuP)ku}h|y{P)SUt}UkiS)^k~l[}z}(gr}PbqZP)Uvjy~dVS)zpU^]kRR)gSRzR}xQ)Y~xfsywV)duevb]tt(Yp^jXhlR)fxojzT[{(eW|YjggP)sqluQQSR)PSZYx~]R)odxPcRUQ)x}r^vfQU)Tkl[ye`~(XpVuphgR)ziYw|RPQ){oqU_auS)wfStVTuP)s{rdomyP)vyyoT]xP)gZkXvWyP)qlkphSzP)||Tj[vwP)|wmpshPQ)jeuzY~zP)V[XmpevP)yfzm{y{P)iWUPbizP)q|[YZ~zP)r|[YZ~zP)hb{o{y{P)y~T}t`|P)nkU{l}PQ)Yu^ppQgP)[|]S}iiQ)ahfV|y{P)a^VUaq}P)ZQgSbizP)jvh}zyoQ)f_]{nu|P)wx][Z~zP)p|[YZ~zP)bltfSe{P)QnR`g[}P)XS`w{y{P)p_qc~tuQ)Q}iihlaP)YZgtpp^S)uSdoxvdT)atervciX)zjycX`sT)r|xye|gP)yv^PvcTT)Ytms}RPQ)~pu}qevP)hhQfvs]Q)iSxf~S}U)ghb~_ze~([~axlrPP)SRejyisS)yRnUlSbR)]kZWrYQR)l_qZzdwV)Znu^pc]Y)ZpqpY`iR)Ut~peR|z(cdPg_RbP)vc[grhgR)vf~ZlV_S)r`VdvxcP)Rx{w_PyU)yZrWQSPQ)paPiu~]R)jaoQqjdQ)klmkZqyV)vYd|yvrP)_oZohSzP)fXrd[vwP)gZkXvWyP)Zceeg[}P)TUdzt`|P)s^UQkrsP)kyamuZSQ)ykR{|qxP)Z^Renu|P)pc^uhSzP)P~kXZ~zP)Ws[sT]xP)gQUb_yQQ)RlQosTpP)y_[wi_WQ)^^^t_yQQ)VwWiqxVQ)]RWhzRPQ)hS[Xm}PQ)}[}WfdQQ)sUTjq]gQ)~iwe`q}P)qs}^Z~zP)Wj{qhSzP)grlXnu|P)p}{PzRPQ)YdvW|y{P)Sf^YclwQ)fiZ{X]UP)[fZ]iVRT)qif|V`gU)_Z[vUqfv(s`]titiR)tt}vqSp}(QacbaauS)ba^cb`w}(^vgp}^iP)qyZ_mrPP)hkT[VRvT)joUsUSR}(fvkxTQx~([eac|P^T)PnhhZhlR)h]oPbn[R)ka}m_gyW)pz]qfRhv(ohdRXxYT){drSdsfz(]iYyiSWP)mb_f~tiR)zTojyv|R)gPcsdRbP)arei~zyU)Vq~o_p]z(XYx|djbT)^WSseqg~(}bu|i{^T)ZSucQbrP)TtrbSe{P)XzyoT]xP)]xjpT]xP)~|RdomyP)htilhSzP)sPbb{yoQ)Z_qsTmt}(wZ]]PbrP)bXudzRPQ)W|gUbizP)Zalp{y{P)auThomyP)WwT{XW~P)Q^_d~iuP)k[PqXW~P)oWV]znoP)thUzyf`Q)sfoiaq}P)[V|g{RPQ)SZyTm}PQ)UWoZfdQQ)]gVkfdQQ)ro~`Z~zP)e[T}aizP)]psdSe{P)ep{`krsP)qY}s{y{P)cznaWWrQ)nsZteiWP)ym}hzqvS){wU}irXU)knuUYX]v(o}_zPUw~(SX_vQtR~(tpwabtbS)p}Stwex|(wwSSxkfP)ecufV]UP)lj}wPhST)r~`Tu_Y}(epbegP}~(~Yd`|l|S)gg[Sk[eR){Pmc]sUR)g~VrWijW)P`rhji^v(W~]pfepw(|lkxwutz(}Y`~u`YP)qrrXgSbR)cog}]ZoR)j]Q{PooP)~on_ytgU)ZomoXeg{(pnPXutZV)UWkcWmt}(`YikzdyS)WtVwkrsP)TtrbSe{P)Rkr{|qxP)ijr{|qxP)t[zWvWyP)[ic||qxP)__gaj_WQ)qaZb`^nP)UvhkzRPQ)lm[URm~P)ro~`Z~zP)|_]q{y{P)WZt}aizP)z_]q{y{P)_f|shSzP)V[[m`q}P)irmeW{qP)frYZrhsQ)xy{PsxcP)qToQou|P)Xh~^nu|P)zv_kvkYQ)bkUifdQQ)~aWlSe{P)e[T}aizP)q|[YZ~zP)Tb[[cawP)|Y}s{y{P)SjSbWsbQ)vnmy{Z`P)cTPT|iPS)gfygaixS)e`QXmq_y(VT}t_gs~(ql{Trxq{(lrulXWfR)r{Ry]Wh~(UZY^Sm[P)vpuVVTuP)kf`jrWTS)l|g]SgU~(YoUp`y^P)iReaYn~R)nm~Re|}Q)~dbabytQ)Zw|]]tlU)qwi_QSay(Y[z[jenz(QYSt~h_|(hX[VWhbP)q]XQtsPR)_hfZbURR)jQj}mzvP)R[c^VcYT)dovZtex|(nf^{||bP)ZXQ~|R]P)lZPotnyR)dmxhizvP)ijr{|qxP)r]zWvWyP)R}RdomyP)s{rdomyP)jjr{|qxP)Pl{URm~P)[oYuePqP)|mgiqT|~(nqSdSe{P)R[^s{y{P)^VuPbizP)lQ[WZ~zP)~t[Wnu|P)ck^wT]xP)|_Zk`q}P)qfuTjzvP)ksvn{^]Q)}vZVzRsQ)v`zuRm~P)l`~[Rm~P)hrq_yZSQ)gWQaRm~P)f_hmSe{P)q|[YZ~zP)d{{YZ~zP)]Y]SyZSQ)y[mr{y{P)PtyQrTdQ)Wcia}R]P)udXqVWYS)k`~~i_UT)U_i]e{Ry(`^h[Vqg~(gUzc[koy(PUhkdlkR)nS]gQ_R~(RZxwiSWP)^e|{ePqP)w|shvRZS)ySyPr_|}(abV]ZW[P)wkzxc[XS)gPgv}fSR)[qQcaRxQ)hmdoUn|U)lcoXqrTy(R_nyxajz(Q_uoYrR|(WRznQu_P)xr_VewTR)|uY`YsUR)ePQv{~uP)UrWqsvdT)Urdfn_f|(UVc_wv[~(jrq`[sz~(ha~cer}R)lV_WpevP)u[zWvWyP)Y^zWvWyP)u[zWvWyP)s{rdomyP)wkR{|qxP)Zgdcg[}P)RtqhPbrP)Yptum}u}(Xekn{y{P)Q{UPu`|P)^VuPbizP)lQ[WZ~zP)~t[Wnu|P)ck^wT]xP)}_Zk`q}P)YyUl[vwP){dh[vkYQ)hQZ`goQR)hhxqRm~P)xQWhzRPQ)o^RxW`RQ)mmPvshPQ)y[xnSe{P)r|[YZ~zP)r|[YZ~zP)ru{kW`RQ)t[mr{y{P)vu[twZvQ)XjnVoVaP)[e^o_|XT)Sey`Zn|U)hnknVjsS)VrrZ[k_Q)v}SU~iiQ)uVpwu{vR)mci|hSbR)viu|h[}P)|wV^ePXR)V}ddtWwS)ckzxfay|(XapYV]UP)gkgZtvpS)z_`p^~bR)ctt]bn[R)~`ibQUo[)Spxv[^`T)j^hgU]lQ)opYPkUew(z{~zvsiP)zjngk}gR)Q~vZuhgR)wv|qypjR)qQQhbo|W)wWavQeyS)Zi_rSm~P)yUadjzQS)YRunpm_U)Zi[qQbrP)QnzohSzP)r[zWvWyP)QnzohSzP)sreiomyP)tTetW{qP)dzUPu`|P)mUqXn}PQ)h]mr{y{P)|uUc{y{P)m^|q{y{P)xx][Z~zP)nftwPuRQ)e`UR}qxP)h[zt`U_Q)QjzoqxVQ)T_{R]ZXQ)mPv[qevP)]RruXW~P)yiQ[zRPQ)bf~yT]xP)ew}hsTpP)zRe`{y{P){x][Z~zP)Yalp{y{P)po~`Z~zP)tvVonu|P)WTT_{y{P)_Z~moejQ)rl}z{Z`P)mRTtXZVT)|}rc}XwU)tZuWgU]T)}iTVX{XR)nsUuthPQ)Q[[h^vkQ)jsz{pejQ)lsT{qevP)ZZ~n{q`R)cWc|ca_R)q{k~omo}(xYUTflaP)wsfvV~US)vjY{b^UR)lsVbkwTR)ig]QY[kZ)oRnYphqT)hwV|YWrQ)ezwUqkUW)U`RaYsnP)daat_URR)hPbZZsbQ)lw~nV}lR)j]~RWvgW)|fvvelwQ)RiQombaQ)Pa|aelwQ)snyzVhlR)tW{cVTuP)[ic||qxP)R}RdomyP)PnzohSzP)lmZ[~iuP)flk^bizP)szYoT]xP){iyXu`|P)gzceomyP)gq|jfSzP)Ru[Wnu|P)}t^^Z~zP){}lR^RUQ)v^UndXtP)QWWsWWrQ)mc_ymjpP)qdrpQm~P)d`Qcnu|P)Q`]q{y{P)yhlrhSzP)p}rwXW~P)w^v{PuRQ)epZyZ~zP){x][Z~zP)XQe|t`|P)U}}s`q}P)tuvRu`|P)Wekn{y{P)RxRyzT|~(~afYWwRU)vWhYlgky(TscTwWZy(_~dkyVdU)TgoSnrZR)pvXwxsiP)ekx^PYq|(rmrzZZXQ)~qvxrrSU)QtT~{k[}(pZP[eUm|(Rhp]u^gS)P{wwajlV)rn][g][v(RTz_Vfs|(jvi}qnX~(^w]ZdWlx([ewhyi}U)ZQ|PglkR)cyd]}tgU)ZvYgel`[){db{Rd]w(dy|xRka}(aTdTn`YP)RVnhTrpz(lRt|kbwR)s}[QwvYR)P^UulQZQ)~|qvr}u}(YZYPX{qP)|pynsxcP)`jsm]nhQ)WrmRqxVQ)S[iRZ~zP)viUhSe{P)YQe|t`|P)yVfezRPQ)T`]q{y{P)_b`QUYq|(~xYnR]lQ)zt^zc|gP)ibmV]ntP)nX{l|qxP)c^R[_yQQ)UqafvWyP)viSbg[}P)]eg~l}PQ)ck_qW`RQ)stgpnu|P)R|jhW`RQ)guWUX`RQ)unmmTxhP)TXxdj_WQ)~ysyXW~P)_{{YZ~zP)eceeg[}P)^alp{y{P)subprknU)unjqfu|P)[Yoez~k}(avlh~ik}(eqe]xq`R)|cpmVpXQ)kanQ[~zP)aoipPuk~(WogY^^bQ)]d]sc[g~(VpYafdj~(||Ulh[g~(Z^][}afQ)^XlfS]lQ)jkPrt_r{(k^iotv[~(Pz}nop`P)uz{cfam}(vlPQqpjR)tr{mVTiQ)l`s~S]`R)WQZ|TYiw(VthiQjk}(j^kzwZl~(sU[Ur{lP)u_kXcUT~(ry^TkjdQ)i]UxvkYQ){]sTfo^Q)kzm_fXQP)[}aqgzvP)mmvd[~zP)Sm{z_q}P)x~`y{y{P)^W_u{y{P)lnmZnu|P){~T}t`|P)XQe|t`|P)|~T}t`|P)cXrvqxcP)RnZyQYoP)[SaqoejQ)RksPspSQ)nZioSe{P)xpdxl}PQ)hhwnomyP)~mzohSzP)q}rwXW~P)jxfQu`|P)]}Pz{y{P)e}xmT]xP)SZ{m`q}P)ZvrXSQlP)[ggu]RUQ)TTov{y{P)dltfSe{P)]alp{y{P)]alp{y{P)~sRnVYoP)xYdrbb_T)hQuwi[uz(`cm^Sesz(Vrwt_VuT)Wu]k^c~Q)vra{}flP)icyrPQb}(t}Snss]Q)QYcmYYhS)RcSZakm|(rmyiXTw|(uwgbrcmR)~Vh[c_xT)seYbdhrx(kg[l[ip}(x}TWtRi~(mfxylXxy(buzX_a]U)njssv`dR)`muy}tsT)Xpnt_cdV)Tk}q`h~w(zbSt~gz}(TPqW^aTP)hcbXavc{(|eTmQecR)_{VT{^PR)hpkSmQZQ)raavXxQ~(pTXTPbrP)lxiQtTpP)ZlqhSeoQ)QehxoQZQ)f|p^Se{P)ei_^nu|P)UR}q`q}P)Uif|l}PQ)Paufg[}P)kxh`eXQP)xYwojmmQ)lq~a|flP)^v_sjrsP)XYrvbawP){QQUVhUQ)ZmdncawP)ckYk{y{P)tbuyPuRQ)_fPtW`RQ)zywsZ~zP)hz_Xg[}P)PgteyZSQ)yjsk|yXP)uQYQnu|P)fh|WRm~P)^{{YZ~zP)fceeg[}P)^alp{y{P)Wllip`dR)uuZSdyQQ)jkRgsf}~(q_^}krPP)s[UmqpSQ)`Pw{sTpP)QpcXj_WQ)tZvRn}i~(X}trPeoQ)xhRbSZaV)hRSP`ojP)]oitkrPP)arxsUhUQ)`eau{k[}(lnxSimwS)`R~cphi~(uZXuTTuP)gXvgdtdP)Uf_SUpXQ)ne}ZelTQ)^wRcfdQQ)je~i^yv}(Xjhl{We{(ml|pu`f~(^[lms{lP)^}phljpP)ZY]Zzy{P)m[}XX{qP)caRw{iiQ)}vzrm}]P)t]R]VvwP)mkTRZc[Q)ih`qhSWP)agi|TQlP)X|l[m}PQ)[W_u{y{P)zo|Ynu|P)Q_s{aizP)y~T}t`|P)iZhPT]lQ)o`d^|kt{(txW^UnrS)TQ^lvTdQ)p}gVthPQ)_]oxhSzP)dxdzXW~P)Rn|uT]xP)zra]g[}P)]anvhSzP)R^^WfdQQ)cbTldXtP)h|eb{y{P)oSZqpevP)gh{TomyP)lh^QeXtP)Z[^s{y{P)Q~kXZ~zP)}_]q{y{P)o`ede[qQ)hjW_aRbP)vlTvV^PP)enPmyv~~(Xf`U{y{P)]pzgznoP)pwaTj_WQ)Xiihu{x~(UkR^R]lQ)`mSRzUdS){ary]XtP)[Z^sRm[P)hcewmu|P)hXUvPVr~(}q[`V~US)~t{tXn^~(|VYwTTuP)]Wf[znoP)|kU{l}PQ)myqafdQQ)sPpx{y{P)iqq[w~RP)Wufegur}(kWZzflm~({sgwoevP)ebSVznoP)`bwWnmyP)W]tcmjpP)vZQ|o]gQ)eZji]ZeP)^badxqxP)[ibpdlTQ)d~lwynoP)w~RnqQgP)xutiRm~P)^^Vhg[}P){o|Ynu|P)q|[YZ~zP)l}t}t`|P)W~f]b|ZQ)[SXsv{U~(s`dac[eR)`}tZgPeQ)~wdU{RPQ)_sWTu`|P)xo|Ynu|P)wRm]vWyP)_pq^g[}P)jb}uhSzP)vz]oshPQ)Vgl_~iuP)Wl}nt`|P)Qqc~izvP)|ieyY~zP)Rfyar]sP)v}t}t`|P)r|[YZ~zP)o^|q{y{P)cRvn`X[R)~u}Qsby~(cTovw|gP)ydkf_fqP)`p`lsTpP)~Pba~UfP)jjeSZc[Q)xbPzthi~(yh`qYRxQ)PzV|]liU)Sv_[`_dP)rWhkdXQP)xTU~}iuP)s]SzlSp}(sq_U^luT)]}i_Qxt~(wU|Rg[}P)l`TudlTQ)bcdkdXtP)^zhkzRPQ)SSgyaUkP)|dhrkjY~(pbdoS{b{(l`q{bid~(`Udpb|gP)rjqfTpXQ)ng_vcPqP)nczw}^iP)WvVvPeoQ)zQRu_y^P)bp{hTvwP)_agWZc[Q)ebeYqxcP)Tjz[hwmP)_j~_QuRQ)bsWTu`|P)wPnr`q}P)P~kXZ~zP)jnmZnu|P)xjhT]nhQ)`wmQy`~|(lSu{~rlS)_drlz~iQ)diQfm}PQ)Q[`yhSzP)ai]WRm~P)jZm_cawP)k[PqXW~P)ZznavWyP)mpmnW`RQ)VYdU_fqP)dzjgt`|P)|^yq]ntP)n]hcaizP)]^y_VTuP)}Y}s{y{P)t]d|aizP)o^|q{y{P)n^Z}nj|~(Spew}rQX)cU~p~mv|(mX}khol|(fUPl|ocS)^kQ|h[qQ)^rfZnjpP)[fQ^shu}(~~e~t`|P){]bXYokt(`nQoWsz~(UoZwZsW~(Wbq}SsxR)n[tmwnVR)RSh}Yu{w(di}hZnQP)luPis~RP)n}ySogu{(uPPTvvpS)jtS`zZvQ)xx}P|UdS)QdPei[}P)mdi[]tdP)r[fcztk~(llxvbd^P)m`gau]i}(^l^fzfSR)VWyys`pQ)mTi~qhPQ)aa_fsQs~(_}TvjzvP)gd~SeXtP)Wqpy{f`Q)`ahw|iiQ)_RYQnu|P)ijtRjzvP)p]d|aizP)Zalp{y{P)u]d|aizP)sgZPc|gP)fflWYnrS)nm[heZs{(lTsW{arP)Pc{eY~zP)d^Shw~uP)arjRRm~P)a^Vhg[}P)fxfQu`|P){ut{XW~P)rwxlzRPQ){W~YfdQQ)VUdhnu|P)x{nbyncQ)wec{shPQ)TufYctWQ)SZt}aizP)z~T}t`|P)o^|q{y{P)Y~~dkov~(`tQVSvPV)wT]svqz|(kzms[cj|(ygUmaSUS)`vp`[~nQ)uhbh`fqP)wimTsTY~(Uvv[U]xP)dUzjaQ~u(lsW{}UfP)^bedSuk~(qcifegqR)~|d}x^sR)VpRebW`y(`ilaopl~(UPSUfzSP)sbQc`~Y|(T[^uucaS)}zSaTeoQ)YwxfWWYS)mwh^{ZvQ)r}{WYpiy(Yk}Xskr~(mhe}ibmP)|eVaX]n}([fSuSx~Q)qaPVuWmQ)muYYf[}P)VVUdSb~~(Te`cV]xP)xSW{sTpP)eqh}dXhQ)_h[^oQZQ)]xq`Se{P)ded~|qxP)q]d|aizP)|_]q{y{P)t]d|aizP)UpylelaP)Xnq^qhgR)Ul|~rYS~(eqkfSTuP)`Ud^{y{P)mPth[vwP)n^zk`q}P)l~^s`q}P)nTov{y{P)gxdzXW~P)`jwRYW~P)TZw}PuRQ)gRtinu|P)|wodyncQ)aj|tzRPQ)qfPW_yQQ)a{{YZ~zP){~T}t`|P)o^|q{y{P)s_kvqmVP)[qfoQkgV)lXuVyog|(}embqeU|(^h}`ydyS)~aWgqQ}Q)ommocUkP)gry]QYe}(ZgyW{noP)]sxl`xbw(bWVywZ`P)hZrvpbV~(VmnnmTnS)Z}[xpTWR)pb[{Q[dy(wkuxZZeP)VicPhj|~(XT^g^h|z(cozi_|XT)Vax}dtzQ)TeZhe[{S)b~fbobaQ)QP_ma~T_)UQVsURn~(TaPc~dXP)bo|dlo`}(vTy_SecR)uqRaZZ{Q)_aypaawP)rk{V|co~(SyWQfawP)Yelh_fqP)u|qc[c[Q)WYf]nmmQ)V~}Vg[}P)^bTldXtP)r{rdomyP)Zalp{y{P)x{rdomyP)}br]wkfP)S[yV}XmS)uresoS||(ubvbbojP)RQyYRe{P)PxrlljpP)j}nkPuRQ)s{wjzRPQ)ojpcZ~zP)i_dazRPQ)Ppxj_yQQ)pkZRxcVQ)pphrnu|P)~bi{rhsQ)pnrjYW~P)axpSj_WQ)shlrhSzP)z~T}t`|P)a]mr{y{P)^}QkxvfQ)hisZflTQ)te{nw`tz(bs|YeRfy(wW`aZtbS)hvQmglTQ)[btQjgZQ)s^nQX}rx(xTdeWv_R)[ulReyv}(n}_xpWaR)ZXgyR_w{(o]nVrcaS)XYdazRPQ)shfsvvYR)|[Yffa_R)Z|zjYUw~(PoZoitr{(i_xqPeyS)QpYhVp{Q){wgtdP{R)shwjv{`Q)Vxyy|omU)QvRm}zYv(o~VntyXP)wnT|Pzq}(~pX_d[eR)uaSXycVQ)|gX]sq`R)hyY^efs|(kTgyfjpP)exhWbizP)ez^VpQZQ)[W]yrTdQ)qyuPfwaQ)^fRzshPQ)w^|q{y{P)sPrbomyP)p|[YZ~zP)^kbT^ntP)[XQarTdQ)dwWiQbrP)Ue|[ojr|(q]^j]feQ)jjwobUkP)kQzqa|ZQ)Z|rQiSzP)YZrwt`|P)Pu^^Z~zP)ts}^Z~zP)a~iog[}P)Pas`zRPQ)Ulr`g[}P)ahjYu`|P)d{}`vWyP)wWwjg[}P)S_s{aizP)dXnt{y{P)jiavqhsQ)eUdQ~RPQ)yhbZdUT~(vba_tx{}(oW[mrnaT)]iSzpupQ)kvc]t]sP)Yv{nve|v(qfj|VsbQ)V[^z[kT~(afVaflTQ)Z~i{mSrz(Uabl_o~T)}g^nsxo~(Uk}v|PjS)aQnTYT]R)cc|S}arP)^qtQhUV{(Rv~nmxwT)x~kiWT]R)uvQmbaRS)Pa[n~Ur~(txXpdw_T)^lb]cdWY)WSxXewo|(RlqXigZQ)e`qm[f{R)gqZz}|xQ)V^dguafQ)hyghenS|(p|^gwvrP)wY{m`q}P)`o]uT]xP)vgV}l}PQ)x[Sjg[qQ)}jwRiojP)fk[qhSzP)W[`]omyP)v{rdomyP)]tlYQuRQ)UTzrSe{P)|z[upevP)`Udpb|gP)uhb{PYcQ)W``gwsu~(jkZnfSnQ)^vRlu`|P)TkegSe{P)zU|o`q}P)mza{{y{P)a{VgqxVQ)wPn`YW~P)c_WXZc[Q)bm`l|y{P)RmdQjzvP)lqWp[vwP)YtrbSe{P)vU~u{y{P)i_s||^]Q)xqv^P]jT)c`gcT}Yz(XXi|pYny(rxmiQfcT)x{a[vhsQ)_s^{~qxP)wRi~yZn{(plWmmmmQ)rWwcTV~}(SPr[Qu_P)UswhSV[}(hZwUw|vT)bYUyp]gQ)ioTcf|i|(~~QoneSP){YVfaSd~(iokptrTy(c~oUskzT)`cPpX{XR)mh^jj}qT)bvUsXhxQ)_mvfm]VX)}[tyy_w}(sdS`sn{~(luYgklc|(X]aaoxmR)wYxRg[qQ)otnoc[qQ)~|TYit|}(Wp`cR{qP)RzpgcawP)zhfjfdQQ)}usg{yoQ)XXmgPuRQ)PgnekrsP)n]d|aizP)nmTfSe{P)t]d|aizP)gk]}QYoP)^a{[Sx[Q)_SocrxcP)Ux~`wccP)mYPbohPQ)s{uvt{lP)jk|b[ZXQ)eek[u`|P)yo|Ynu|P)VR}q`q}P)q}rRljdQ){eirRm~P)QdYVYW~P)pz_u`q}P)t]|_u`|P)e|_YyZSQ)Sf|shSzP)pmTfSe{P)Q[^s{y{P)|o^]QuRQ)nm|b[ZXQ)UbRz}tiR)ekldcf[W)US_hqhPQ)ssUa`q}P)grZfxncQ){jVUWrn}(Ss{bqpvQ)elkjjzjQ)yjSxm]eT)wyQUqhsQ)b[inP}bP)f[i^vkYQ)WaS`ZkkP)umTfSe{P)jZY`kojP)cqRjuTY~(]{|S^RUQ)ghPaePqP)[}y_tWaR)v[hfr]gQ)wQTUus]Q)WTn|hwy~(t^~jrnoP)]eRkxc{}(wjeyiggP)S[lS{Z`P)XYe[xU|Q)o`i{cPXR)sz_~omyP)iXnt{y{P)}RggzRPQ)ygV}l}PQ)wmY~t{lP)pfjZqmyP)u~T}t`|P)mgXTYW~P)knmZnu|P)xx_t|qxP)tXjhshPQ)jnoaZ~zP)iu}_^feQ)t_PSR}z}(QUsoscmR)n|]gobmP)Wnmmt`|P)VR}q`q}P)apujomyP)jb~wnuYP)]|Yft`|P)kyv]~|UQ)b`cTqevP)nfzm{y{P)rkU{l}PQ)_UQ|hSzP)eXnt{y{P)yc[o{y{P)wj~_QuRQ)SVzUzf`Q)~[czz^PR)~tV{[p[V)bTcahjdQ)mQiYnY^Q)z~rZPYcQ)q_zis_|}(nuVyqpvQ)_c_im}sQ)^bbrwymT)b~_b~wrR)[SUWU]xP)Pt`fSx[Q)p}STRu_P)xRzTw~uP)]l^]ykfP)]y`mhtf|(mbXSpejQ)ShPaePqP)zdgnvnmS)m]ctcakQ)^pcY|^]Q){~}Wi[ZP)^nSZssz~(kTypfdS}(|ybXuh]P)i[lS{Z`P)o~`s]|}Q)kng^Sh`S)}WwapmyP)]gfiSe{P)spf~XW~P)kfv}l}PQ)|Vk}ljpP)U[Yib^nP)kndeSe{P)ksynzRPQ)knmZnu|P)Ymb^T]xP)vwx~Qm~P)y~VTbizP)i_fTQYcQ)nZQrkz`~(}[}W_l_S)kZ{[e|gP)wkrrmu|P)h`~[Rm~P)dpujomyP)etnzvWVP)scPV{y{P)fe_f[ZXQ)x{^iVTuP)ijyk{y{P)XXudzRPQ)w]SUqevP)TwVRu`|P)ugZm{y{P)V}jryZSQ)s]uZ[nhQ)RqpojjWR)bnrkiwWW)Qe~XwRPQ)bdakedQQ)YdzXaakQ)juW_ax^}(qhPv^^UR)[nwtpQ}Q)r[e_hbuU)RXeavRgR)Svua~qUP)pTvhWsbQ)iy}rlrPP)_qr`^fqP)~PTVaRbP)jhmX^ka}([RuuwcVQ)h_xmgojP)o[xSzqSS)v_sZ`ytQ)XaUpyncQ)_^|_eaTP)PwYSqwmP)ry~mU]z|(}xxuaqZP)R{[dlzSP)dpxtp~]R)cYfht~PS)^^bZwWyP)|U~u{y{P)|r_sshPQ)RZw}PuRQ)vWVysTpP)qkz^^vwP)p~T}t`|P)_rjozRPQ)h~^s`q}P)QRTzbawP)[`XeshPQ)S[`yhSzP)[]nYizjQ)laQanjY~([{e|hQeS)sy]y_ZeP)ooqpmu|P)ua_[Rm~P)m[VT}qxP)pjtZmj|~(bQ}gmu|P)opeUvkYQ)pufvkrsP)mjyk{y{P)o[}WfdQQ)UsPevWyP)TwVRu`|P)gfzm{y{P)~feRhzjQ)YdQVhXtP)kPe_bqZP)TP`joky{(|lf^xfjS)Y`rbhlTQ)}wRx|Z`P)PzdxiSvV)XkcytsiP)W``lrel}(eo`^su[|(]yxfnqRz(dYeWUdU])lZveglm~(tTVQZ^lS)a[idSbYR)rvVRV`uQ)igjyqj~{(o}a~xyyS)[yt^i[eR){X^tWpeP)VayRTee~(wm}i^q{S)XtnmSpTW)seTseta_)gv|f}i{X)elqg[q{S)}Uebr`dR)p]kQc|gP)RuQp~Tty(ePeySTuP)cUZUZ~zP)Xlz[~iuP)WQe|t`|P)c_{pXWrQ)roqZeP}~(|Yt}aizP)|YT|}iuP){zYoT]xP)Ptnj`yQQ)Q}RQiSzP)h^Shw~uP)dR{aaUkP)vTasucmR)s}VPxbqy(Yd_P]l_S)c][fw`|P)c^Shw~uP)Yxbtl}PQ)vQP^cX[R)~yo]XhUQ)lsSeu{lP)jwyots]Q)lXeYTe{P)l`{[cawP)yyWU~iuP)yfqwaizP)UhuU|y{P)k|SSp]gQ)os}vj[}P)afTbP_R~(|Vlnxdxz(`SwcXRST)rpWYfakQ)mqWslSWP)yx]c[vgW)kh~Zu`YP)hp`SRbh}(oUSaQoZ{(lv~}odxz(]|`rSqaX)jTveglm~(btU`h}ZS)Z]h`^c~Q){UaoWc[Q)}rqQcnS|(PztYijbT)`UpnuhgR)wwkvx~iQ)VzkTU]b~(j~v~yyyS)_mdV||tW)]YtgtyZ|(dSxjXsSU)iTcorsgS)f^Tk{|lR)SgdniSWP)eZVf^xS{(^ctau~uP)ovbaSe{P)PZzs]ntP)x~T}t`|P)TP^rl}sQ)mlXyl}]P)czceomyP)tjtepevP)Z|inT]xP)xRekQuRQ)`tk`}qxP)dqYY~iuP)UlRqj_dP)zZ}ur`dR)Zcofuu[|(]iyjhudR)bTvgv`|P)wq{sT]xP)}gzQfdQQ)cqQ`v~]R)isSgtpSQ)|{szznoP)k{Rd`U_Q)ZWUZTe{P)uZdiw~uP)ib[[cawP)wVjTZ~zP)twq|{y{P)|Sr~o]gQ)|dcnjd^P)Rskht{`Q)gt`fqlm~(lzeUaiUS)Rm}aeizP)c~k[k[ZP)pYeQbaPV)_Qd~V`_P)axS`d|]}(VzndPoZ{(~n]Q{}ay(Sp|iwSoY)v[`vhdj~(RrfkkxTT)s[ygx`dR)gP}`fdtQ)`XRsbqg~(u^VjatbS)Wzkh}ycR)uUQ|vTY~(Q{WQyv[~(ZdjPssgS)QZy`s{tU)xbqhyyZ|(taxixZfX)vlhTwyyS)PjgvphgR)bpoc|yXP){wqpUwSy(~kgst~uP)Zjyk{y{P)r~ZspevP)~^s{aizP)yctnyncQ)}yUWVhbP)PYe~aizP)[~qa]ntP)zzYoT]xP)osw`zZSQ)RZtkZ~zP)zq{sT]xP)YmepYkkP)_o`vgg}Q)y_Yftu[|(`s]q`zQS)adepUe{P)^qYY~iuP)Wxbtl}PQ)SbQ[nmaR)ZpxlmVTQ)uhs~oYjP)nRfdXk_Q)YWUZTe{P)yQTh[vwP)]gqwaizP)ixhjhSzP)rjeT|y{P)`}]pVhUQ)tjfrYkkP)]SxwWcfS)cexXyUzT)Wr~[Q_iP)nlWZ|^iP)|fY`p]gQ)t^Ris{U~(j^i^pxyQ)_SnmePXR)txkewymT)Wpimcf{R)v_UufkZu(V[YactWQ)deu_|^]Q)eeyX~UYQ)UZojx`pQ)|]ffXvRS)arQTgwmP)S[uPXsnP)VuVx~XVR)_sPq~iiQ)brRrsh]P)keuvs]i}(bRuq^sz~(oo`Yg_]o(Qlxr{^]Q)qZnYhd^P)uRRSpbTR)p|SVbinQ)kohVqmyP)T[^s{y{P)fYUdzRPQ)r|[YZ~zP)Xqmdt{lP)odp~zq`R)~~}s`q}P)WW]]YW~P)k~^s`q}P)XvTzuWyP)zSRuXW~P)e`~[Rm~P)yoydb|ZQ)[Xd_nbmP)Rdural_S)X{feldS}(`}iv~l~P)y~VTbizP)wXe~aizP)qkWwusiP)utc~Pm~P)nsyQRm~P)Yocur]sP)a{Uc{y{P)[h|WRm~P)nabnwcVQ)jTov{y{P){phh{y{P)dfavj_WQ)xdPrbawP)lkXacP{R)waW[nTbT)StP{p}]P)lgQlkVaP)osraQeoQ)Z}xU|qb~(vUszqTWR)ikQ}[ZoR)X|gehbuU)m`k|z{jS)WY]tqa]s(zYwn`U_Q)fyPT]vwP)nPlYm}PQ)ilcRnrgQ)tS][kYhS)loWfxccP)|a~v{^iP)zfk]Yv_R)yfRX`ytQ)aU[WaqZP)o{fkRuw}(csUqkwmP)SXokpy]y(}iwRyncQ)eu|flzSP)~a[kx`dR)ifclfdtQ)WhaoxWyP)uyuPu`|P)XXudzRPQ)p^|q{y{P)`pPPznoP)rcV}VsUR)_`o]Rm~P)lQWUthPQ)]nvPYW~P)eV]n|qxP)vgXg`q}P)sa_[Rm~P)x`rpZc[Q)f~{mSQlP)]|TllQeS)lWecRzq}(pdm`j}PQ)R[`yhSzP)UZt}aizP)gRvw}UfP)^U^pddQQ)TWZishPQ)|oPwfPqP){Rt_{y{P)[h|WRm~P)gyziW`RQ)oPpx{y{P)Zrwg{y{P)moe{~|UQ)}WuchSzP)mZigp]ZR)t[{fphZS)WPsqy~uP)|ik[ljpP)lpT]dPeQ)|f[vS]UP)RX_mxZvQ)uy^lxvYR)Wmm_n]eT)gPws~RZS)hTY}l^jt(|XYactWQ)hudTiSzP)]cc{shPQ){jP[cU_Q)eggcatnR)wpSdSe{P)phPaePqP)QZr]{UpR)PrPq~iiQ)gzaqiggP)Qp`sdtp~(UitV}noP)]{lkwWRV)knh_us]Q)tts]XhbP)yv]VkoQR)hsUdb|}Q)mY^bqmyP)T[^s{y{P)}ut{XW~P)p^|q{y{P)lkbgdXtP)wX`^lbTR)rP_s`q}P)tfmuzRPQ)l~^s`q}P)vryPomyP)U~iRnu|P)UR}q`q}P){QQr~|UQ)hmjd_fqP)ZYPrucmR)~Vowmz`~(S|SdwRPQ)knoaZ~zP)bltfSe{P)prh_{flP)q[}`yRPQ)_S[kshPQ)WZ|TlrsP)txfd{y{P)qTmp`q}P)XidvPuRQ)YsWTu`|P)isWg{y{P)^xuYus]Q)Pl|l}UYQ)cdhfx~uP)~afzPuRQ){RhTZhW}({|Z~lrgQ)sPrYz~RP)RWc[uWmQ)enl`llaP)c|}QljWR)lSY^fXtP)hUq|Rx~Q)}WSleizP)^W_bcawP)z^R[_yQQ)|wov`q}P)Zh|WRm~P)SwjgnmmQ)fp_mgaV|(qtS_qQ}Q)jwxv]~WP)YcVj]ZXQ)|YbwpmyP)tf^vkjdQ)]UUYqevP)cZd|ZvkQ)`csqyur}(TTX~}tuQ)pWYjoQqR)evsfcX[R)wSatPrxP)pte|XW~P)v{{YZ~zP)yx][Z~zP)wo|Ynu|P)wPnr`q}P)jWizrTWR)]Qw_znoP)X^Qb[vwP)W[gig[}P)gpltT]xP)apq^g[}P)k^~whSzP)n}t}t`|P)a|e~t`|P)ji]WRm~P)^PWew`r}(nadac[eR)q^~[kzvP)zdvW|y{P)aptSSm[P)[nvPyncQ)d|Tt}qxP)syuc{y{P)c{{YZ~zP)m}t}t`|P)sZvgT]xP)yQPx{y{P)^jUUmbaQ)ohijUpXQ)YQT`wWyP)[_{R]ZXQ)kn]a^~p}(ayirnzvP)xyiya~p}(s_p{[RxQ)[anmzQP~(cmakUT]R)PyUejojP)PVQiYv_R)iWlrsevP)hWWrdXtP)frPQ}UYQ)j]^t_yQQ)cqXj_yQQ)lwjgnmmQ)|R{Sd^p|(ybqldiUS)Vjp]tmVP)]X`yqxVQ)VdmY}y{P)ZiPuZvkQ)[e[Su{lP)hmkgReoQ)ivndzWe{(]fnedzQS)kiPyoQqR)PmwQQecR)rRwl_vwP)[h|WRm~P)X]T}aizP)mWUPbizP)Tq]Ynu|P)~ut{XW~P)rkXYqxmR)l[ixiSWP)^^reePqP)gxov`q}P){|Tj[vwP){ra]g[}P)hWWV}qxP)Xq]Ynu|P)hb}uhSzP)_qZSRm~P)orpcv{U~(ksW^UnrS)X_nZTYoP)v`Ss|y{P)spljQb~~(ZY^`Sx[Q)z~sr}qxP)^|eb{y{P)VZt}aizP)Wq]Ynu|P)gony^fqP)US`w{y{P)qXwWQYcQ)qceoyncQ)adQ[sxcP)logZ`^nP)rZcZ_n^~(Z`u~^c~Q)UwSTsbV~(ze_[clwQ)[W[ys[g~(vgQXfwwR)_ucpm_dP)prjwR]`R)sf|wl_WQ)QWnacawP)YlR{|qxP)Qy_t|qxP)^noVhSzP)~Sulw~uP)ktxSRV[}([pww[kuR)`QU[iPqP)c}ms{f`Q)Yei}gPqP)b~fxhzjQ)]WSob|gP)`b[ectWQ)p`T|Yzb{(ztTqWZoR)`Svk]R`S)bS|Ye[eR)}vPt`vwP)q[}WfdQQ)V|{YZ~zP)_vm]Z~zP)`S^q`q}P)skU{l}PQ)hlXbePXR)dYm_rxcP)q]UQkrsP)|VqaRm~P)TxlvpevP)m[PqXW~P)Sap|T]xP)zo|Ynu|P)ZanvhSzP)zdr^zRPQ)hUb`Rb[~(vPu{~rlS)wgSuRbrP)vxhbTe{P)ZUe|Zkw~(cSba`U_Q)zvw|jzvP)zXc[{y{P)UZt}aizP)eceeg[}P)|zgT~iuP)jPpx{y{P)SihfPYcQ)gU{ReiWP)hqpf^qXS)WV~idlRT)|w~Rfnv|(oyQtuQwx(gtd{ucmR)ZpWsnQqR)S|x}hSbR)u]j}zn{~(vfXeYsz~(fvpn~[SS)RxP]upx}(e^om[~WP)bPynRh`S)dYrX[sUR)kbpxnVwQ)qmW]qkzT)cvW{Quw}(Q[ovrTpP)WorwTe}|(upd~SeXP)nxd^yfSR)ZQwYYsUR)sv`hjd^P){Zjgl]qS)P~]dktdP)b}P~cizP)_dfT{W{|(}Pa{n~]R)ecPUizvP)^gdcg[}P)^^|q{y{P)~}kXZ~zP)q|[YZ~zP)W_qut`|P)gkqmTxt~(~em~zf`Q)dPiPwkYQ)Vju{l}PQ)lQYng[}P)fxfQu`|P)iRt{t`|P)SR}q`q}P)kPvnw~uP)}kPuaizP)ToYwe[eR)gp[heZs{(PqZ[mejQ)asydXW~P)gxcflbTR)cnXUrxcP)}Tg^kVTQ)gqSQ|y{P)~_]q{y{P)_psdSe{P)|YePthPQ)aekn{y{P)lc^X`U_Q)_d`~[sz~(`{_vgrqS)jgQmw~gT)~`_}``w}(oRnvrYbz(cf_TiVkR)TcoXZcrR)|onSX`iR)pm^pioS~(aj]zxZ`P)[hlUqkdS)Ybn~wWo}(t_h}]vTP)o|grfrqS)]gkQX]`R)lVk^ysPR)T~m{_dfU)^QiZTxt~(aSehoQgP)urxwiol|(Qlkulj|~(fozePecR)ecUuQbYR)Ul^UXeXP)x_Uv|wYT)fZ]~p~T_)|vSh^chP)ut_sX]n}(pS`w`rZR){ccn`awP)jQ[WZ~zP)f_]q{y{P)jQ[WZ~zP)q|[YZ~zP)ptgf{y{P)WVXWqeSP)P~VzZc[Q)l_}XxcVQ)yc}YRm~P)[kawshPQ)njpcZ~zP)R`Zk`q}P)j[}WfdQQ)WbXxljpP){ndwY~zP)~qqVgSbR)iuesoS||(hqmQ]^bQ)^oPPkVTQ)bf|X~aYR)|ugfkzSP)XTy[wcVQ)W^X[|y{P)~_]q{y{P)nqSdSe{P)zwdhRm~P)Yijl{y{P)lYRd{^]Q)Pb[zpuYP)h`bRu~PS)UVxiUTsS)ykvnbW^|(d[]lo}wz(bbeRrWTS)Ue_|v~]R)^rgabX~R)i|}XUxt~(tmpk}UfP)bajjQpoR)fq{u~fU~(n`mzX`_P)er]mRTPS){n_Re|}Q)at`_}RsQ)`n`lrcwT)]lQny~w|(zh[up]PP)lkocYWQ}(pqzmRm[P)js}SRx~Q)}q[QycyQ)X^faqbmP)^crS|XmS)jcnV`piy([uqSSjRP)sbPip}u}(Q_vdzXVR)pk{]S]xP)hb{o{y{P)c_]q{y{P)[psdSe{P)d{{YZ~zP)XTzUZ~zP)jzouSeXP)lvpycXhQ)_pa]pQZQ)SwT{XW~P)`jwRYW~P)mTov{y{P)yY{m`q}P)SR}q`q}P)ywul[vwP)[jyk{y{P)^hwxrhsQ)sm|~rYS~(kZ_V{afQ)apdnyRPQ)RUcfXkRR)i]{QYsnP)riXzxZSQ)|ndR|y{P)p^|q{y{P)PodeSe{P)mup]yZSQ)Qd[o{y{P)Z}Ud~afQ)h|}~tTpP)huTs_^UR)k~|sir}R)k`kPmPP|(YcyrR~zP)uSPR_bTR)tYa}_ibR)]aue~Zb|(Uj]kt{`Q)[agWidj~(rzcYt~]R)aS_ey`f~(pP]uP}bP)_|vgr`dR)lc{ajSnQ)yrwagPeQ)jST`S{oS)|dgU|vQ|(gwiRleU|(d^`v{Ru}(jUs[RYoP)S|_mljdQ)mPe~dlwQ)|w_ew{lP)Ta[ZzUpR)eV`xQjk}(`lwThk`Y)Rmkfy{n|(sWU|yi]R)SYzukzvP)jPub_yQQ)k}t}t`|P)WzlZZ~zP)r|[YZ~zP)knmZnu|P)xhi|[ZXQ)kz_u`q}P)tgzThoQR)zq|mW`RQ)~Va{hSzP)q}rwXW~P)Uq_`Z~zP)ZpujomyP)Qvrul}PQ)a|gUbizP)QmdQjzvP)yRaqoejQ)lfU[YTk}(v`[[cawP)V~di[vwP)b}nkPuRQ)UuYnzRPQ)qc[o{y{P)VzlZZ~zP){_]q{y{P)l]lxxvrP)s]mr{y{P)qg^PSp{Q)[]f~cRn~(Qp^iwfQU)~zUQ||QW)g`itQZWx({bWt[|u{(pkikiqhW)otwxdo[T)bSkTQlUu(`ihqqQs~(r{ujzk[}(vopjnkWT)hkPzX}p{(b_xWj[g~(rePtm`bU)dSwltmTS)brTg^`iR)`[Z~Va}X)U}^QSzix(QW{rosT{(WaweYv{y(e{rzP}n~(disXkbwR)azQq]vRS)x`si}`YP)ka^iP~SV)ysWrQd]w(plmspWiu(_VefniQw(Qq`lbYhS)U_WWW{qP)eRuuwcVQ)hPWhzRPQ)~_]q{y{P)og]shSzP)frlXnu|P)vkTRjzvP)k_kZ]nhQ)my`{t{SR)_~]gvkYQ){WwWaq}P)[eg~l}PQ)tQWhzRPQ){eXpomyP)iYS^_yQQ){_a}T]xP)oZdVb|ZQ)pu^zc|gP)fsPPqxcP)eVodS]xP)}wmpshPQ)qb_RRYoP)plxr{^]Q)VS`eu`|P)r^|q{y{P)}ndeSe{P)boVPYW~P)~fzm{y{P)yx`natzQ)eoemrby~([eSddw_T)|k_SvZ[V)_lz|}Q_z(vzjXWcj|(]XmWzjsU)edagnpQT)_]vPUSXt(~l^yP}bP)[ocr_km|(zW|}msgS)ufrjdnS|(]xV~tpl~(YUsyjxwT)SawQ_kuR)cbYgbn[R)[UwaZXdW)YyvlzWqz(RYUyWZg|(niTXnYU{(q]oW|fx~(bbpWRecR)RqnQu{vR)nosujaTP)fT~hgQ{T)TXQb_h~w(vaV`}bez(ShYmrlsu(VURuf]}R)YkZoQbrP)dy}ivkYQ)PbwPm}PQ)c|e~t`|P)|Xe~aizP)ne^YRm~P)w~VTbizP)voU}ReoQ)fRT`ho^Q)_fuqSx[Q)Z~`gu`|P)sbuyPuRQ)hfxTYW~P)TzpgcawP)oPqUVhUQ)a]sUqevP)f_cTb|ZQ)er~a|flP)UpsYaizP)}eT_grsP)`|[YZ~zP)`WhtmbmP)y[XZZc[Q)~`l^u`|P)d]mr{y{P)}ndeSe{P)qwvf_yQQ)wgZm{y{P)SUz`mbaQ)te``}^iP)XWyfZvkQ)zPiezgST)kterusiP)PzsR|^iP)i^a{`tzQ)ktp{PRvT)UbXSq{vR)xqu]WhxQ)dlsbZtjX)Rk^zWct~([ms|fXj}(WZ|q{y{P)WenxnQ}Q)sfbj~qlQ)jQkWV]xP)Vm|uT]xP)vqbiPbrP)fRehoQgP)bS`Zs{`Q)XUURa^bQ)_~fnUhUQ)wZpbt`dR)bqnqR_iP)mVSUU{Z~(|iWYj_dP){Tnlgtp~(h_XcSX~R)Q|_ZSe{P)VWa`kzvP)_eg~l}PQ)]{~YyZSQ)cd}YRm~P)qx_bvWyP)Xi`bdtWQ)Pqf~XW~P)w|WjzRPQ)e`~[Rm~P)jvkVnu|P)ya]UfdQQ)PyXlzRPQ)zkPcZ~zP)cpbrouYP)QbyiaX[R)SYyUxsiP)}ZRZ{y{P)]wT{XW~P)]T~bcawP)X]}^iwc}(yTRbV`RQ)lwsf`U_Q)bkis[vwP)^Pay{y{P)U[^s{y{P)Wi_^nu|P)viUhSe{P)jb{o{y{P)XwPpljdQ)}PgnUhUQ)yo}pZvkQ)^yct`ohS)aRmp`q}P)S_Udq]sP)mnTwwfSR)icz]br}R)nv`]W~US)|quWVTsS)Qvab|rr[)sSltXRz}(uQaulzx|(yxec~afQ)nk{VtTpP)pi~_QuRQ)txmUY`RQ)xcviP}bP)TUUYb|ZQ)UtYXctdP)rQWh[RxQ)w]pRV]`R)S}vgwkfP)mpPZ^RUQ)l|Qfilm~(w`TWYRz}(~p_UwkfP)}UVUxhi~(qa^VtkdS)W^~fkrsP)lpecSjuP)||WjzRPQ)zngerpSQ)atnrshPQ)_ghoomyP)|eUzctWQ)Qb_[Rm~P)gdyjrpSQ)cahQm}PQ)`wZqT]xP)aegbshPQ)epotshPQ)uXd`qxVQ)uc^cqQgP)irccddtQ)gjY~^ZeP)vt}gQm~P)gpotshPQ)jf~yT]xP)ZhSVQb~~(js~jz^]Q)rkwfcXhQ)mVziSQlP)T|Uc{y{P)UR}q`q}P)k^|q{y{P)syuPu`|P)yc[o{y{P)Y[}kXsbQ)pfg}yf`Q)wxmqVhUQ)`S}[YyhR)a{gjwvYR)y|R[{f`Q)xa|UV{eQ)zUvXhbTR)v_nwewTR)gy[sq]qS)lody[tjX)VmTUgrR|(eW[P_~rz(lv}sPYcQ)tbqQQ}bP)wk^Z[vwP)Td[ynu|P)XX{v`U_Q)shngk}gR)oxhkzRPQ)a_hwV`uQ)QwvtfPXR)vS_~k_dP)ihoqt`|P)ziy]P_iP)shetcol|(q_tPWhUQ){PRYkggP)YzngSXaR)acUSVee~(qVtenzvP)P|nt`q}P)SWfezRPQ)l~^s`q}P)p^~whSzP)glnzjrgQ)cQnr`q}P)wRnVyZSQ)j`~[Rm~P)kxjpT]xP){uve{y{P)]wT{XW~P)xaZlrpSQ)xbwP|flP)T{y^bX[R)~omRyWVP)u{UlrhPQ)RyXlzRPQ)bW_u{y{P)yQYvjzSP)ZSUzZ^bQ)WRrPljdQ)oYSpt{lP)chZPSe{P)xo|Ynu|P)je^YRm~P)gceeg[}P)cjyk{y{P)ktRuf[qQ)[Sqa{yoQ)nR[Q{vrP)yTqjRQ`Q)^SQVwhi~(VwS|W`RQ)Rn^ZlupQ)rnYmbakQ)T|n}ZotR)dPeii_UT)vySXo_dP)yxsdmYQR)wxg_wWVP)Tw}ypevP)a[bc[vwP)SYghT]xP)~ZaskVTQ)uytti}ZS)X~a^fX^~(uRilT]xP)Qokehdv}(zjYmTeoQ)wSj}dUkP)ktZSrTdQ)lblizZSQ)uZ_n{q`R)UwgZokr~(^VzXbf}~(s}_vUZwW)e^Z`[U_Q)PjY|]TuP)gXon~|UQ)P~t}t`|P)qTov{y{P)k~^s`q}P)|xXlzRPQ)iS{vizjQ)z_XRm}PQ)qQWhzRPQ)Tk_qW`RQ)V^UndXtP)}|UvedQQ)`vksg[}P)kwVRu`|P)PkfaVhUQ)pRrcRm~P)sqTSSm[P)VW}rjbTR)dvXY^vwP)ktllW`RQ)gephdqP}(xgPskjpP)|lVk]ntP)crl}zy{P)SzlZZ~zP)i_fgg[}P)mjyk{y{P)kb{o{y{P)Rbab~tuQ)PVrg]kkP)marVm}gR)VhrWhVRT)YP|x]pg|(X[lzYf}~(oZmkrUWT)kx|SohZS)Z^Vc`gcV)[|t{oQ}Q)ayVRYm^|(QeaohbTR)^l{|x{b}(fZQ`_nQP)muVnvRZS){qtZyk|Q)Q]calzjQ)yPZh~wYT)bmsj]km|(URsY^Ua}(n~sakjf}(W}|[jggP)TsSS{ncQ)uuza^fXR)nfebPS]P)aWUiQhlR)u^kgZW^|(_[X|]b^{(ZrsgswPv(mg`YfjWR)[Vf`hXtP)Vpw^us]Q)ZQa^fdQQ)ji_^nu|P)ZzlZZ~zP)RPQ_fdQQ)mdstvkYQ)Ulzfb|ZQ)nrdy~|UQ)iVn}{^]Q)[g_g}qxP)QwYekVTQ)kqSQ|y{P)u[QkkrsP)phnxts]Q)QrPnVTuP)R{PyizvP)ucYVyncQ)rdc{SQlP)}[{ls{lP)vaPrqxcP)Zg{z_q}P)o[_m~|UQ)awzUnu|P)VkegSe{P)l^|q{y{P)g]mr{y{P)ib{o{y{P)o_}uRx~Q)v~wvSeoQ)dbbrkojP)jPmYopvQ)Uw~`f|]}(Th^aoYS~(vdcRTWfR)vRTpadhR)Qpd}q^ZT)y{Ry{UzT)ydv[ecj|(oxyhT{eQ)]kwpZ`k~(oiZm[chP)Xnr`WsbQ)Wcc{shPQ)QfTdg[}P)RvPSTT]R)Q^Sf}fb}(^b[tgSWP)ZZ{}Vhn~({`bgPjiQ)rXr`kd^P)ytu|VWrQ)lW`rv{lP)}~tr`|ZQ)[opQ~PU~(jXqoTrn}(`ewXnmwS)f^Qw~doQ)tgTSSwrP)TXy^mbaQ)PqotshPQ)zphUu`|P)r}t}t`|P)wgTeyZSQ)[ib^^RUQ)dRrcRm~P)cdyjrpSQ)Z`WuSx[Q)khkf_fqP)d{z`wcVQ)zt`QpmyP)uyPSyvrP)eUVfkjdQ)zjt]]vwP)QnyuePqP)|QQh]RUQ)tkdZyvrP)WYhtmbmP)og}vQu_P)|RtQXZXQ)g`jsomyP)Qaj`mu|P)^f|shSzP)Xm^[nu|P)ovdgomyP)o^|q{y{P)pxmpThxQ)yfk|X]UP)mqbuVk]T)yhSd`yfU)Ud`U}]i}(v|{Twh_|(aSXb~lfR)Yq[SynmS)[VwhXcfS)e[y^]chP)ltRtRu_P)WohpuiZU)q}~kfXv|(YvkxTQx~(n]aaaw_T)^X[mn_nR)]epiy`dR)^iu`ywzW)m]Qaet|}([u^]w~uP)Rsvy~ngz(}SsXciWP)_vUloxmR)kzcufP{R)SqzXQo{~(r]a{_SSV)]bwyf]VX)PUoTv]PP)]yRbjreT)PVT__eQS)qh[TX{qP)`^TbzRPQ)gmTfSe{P)r]d|aizP)v`ufg[}P)vq~VzRPQ)]wySwkYQ)xs_}fdQQ)V`bwW`RQ)]`qvW`RQ)gza{{y{P)zo|Ynu|P){VfezRPQ)fXon~|UQ)Sb]Uu{lP)hlplQm~P){ragyncQ)~RocrxcP)PYlePuRQ)qwsf`U_Q)XbdbmjpP)qTr|}RR}(q`TkqpSQ)]YYpSe{P)pmTfSe{P)XUdzt`|P)PhQeZ~zP)Qmij{y{P)bu[W~tuQ){f^h_~WP)uZzb|UpR)rdwY{~PS)XkTx`^lS)_aSnQrxP)YjluiwmP)wQptYqVV)mheuh_WQ)qjhRfXQP)XhytelTQ)qP_fy_{Y)dzr_PTiQ)|]]f~^u~(}o}]|P^T)m|xQ|cmR)WRlzd|}Q)dsqf}|xQ)fgymopQT)fZ]QpudR)}yoZX]b~(Yidtyv~~(}vvy[f{R)y^dakVuT)rP`{iwo|(eZ~_P{cT)Qgytaw_T)S~daxnVR)]kaTyQZQ)eduwqaqw(sgysxvrP)xiSbg[}P)aySfomyP)q]d|aizP)]Viej_WQ)`rymXk_Q)uzuPu`|P)~edbT]xP)xlkphSzP)xUV^gdQQ)gza{{y{P)UkegSe{P)pqRjPbrP)a^hZmbaQ)vtutwsu~(oVjoeo^Q)pgdmYW~P)vz[upevP)murul}PQ)QV{PpQZQ)Xyfn_^bQ)eu~XPjuP)aQ`e]RUQ)avmySe{P)bU][vWyP)VkjPfdQQ)fYYSZ~zP)TyQ|{y{P)qt|nz^PR)W~`agXtP)`rpg`qeR)|jT~pQeS)qR]fXpcS)jtR~eXtP)~lTyVsUR)cutxwfQU)z}`W}yVS)qdU`rxyQ)jhXXwWaR)q`SgqvUX)uZxzty{P)h~hhkzSP)fWfef_bS)q]xcSbYR)`bnh`RxQ)mj{`TvPV)qxewXZVT)}yo]oY^Q)_nXYuQR{(qXR~QbrP)fp{cg[eR)yRbUj_UT)abyuPzXP)Zhkj{tZV){lboRpmU)bstWWxhP)[Zky]s`T)uQZa^ynZ)~jjyojpP)ujlVRm~P)YySfomyP)VzlZZ~zP)Zjq]^RUQ)k^PrkVTQ)~zZVQuRQ)WUQioQZQ)X~p_fdQQ)i|rR{RPQ)][VT}qxP)]Zrwt`|P)q]fS}qxP)^UPp~|UQ)|e^YbUkP)}quaPYcQ)imgxePeQ)bwWiQbrP)_ZaVrpSQ)q_`TrpSQ)Rsk_krsP)f|`xxccP)mgU}vy{P)~rccSe{P)xhlrhSzP){v^qshPQ)ebS`zRPQ)Uijl{y{P)lZqwfXhQ)u~cgd_zQ)hR]R[hW}(k`jcoel}(vo``^X~R)~lt}pY^Q)qZxRV]xP){rwaXct~(}ZPwWvkQ)}XfUnmsY)}cyXYm^|(|{{|T]n}(`ch|hrsP)g[[fWZcS)hzZcsVc|(}VelUWh~(VgrYd[ZP)rrfudqP}(c~mapp^S)dboXycyQ)aTizlbwR)kxymzckU)}~c^`W^|(ZUghXZq~(k^trxR]P)]nevspU}(q_yowncQ)m{PU`^bQ)]XzVkbaQ){hbql_p~(mvuPaXtP)qqSQ|y{P)bxw`b|ZQ)ohzn_yQQ)P_|q{y{P)mrhi_yQQ)_eg~l}PQ)TY_YfdQQ)Vs_sshPQ)_zjgTxhP)l~dqoevP)vcYVyncQ)ZS`oh[}P)PumxpevP)|`p|ts]Q)oyPpr]sP)uyns|qxP)QwYekVTQ)pvimzRPQ)_T~~[vwP)t~Qa]ntP)i}S^rpSQ)sasSw{b}(Ub{eY~zP)TwVRu`|P)l^|q{y{P)hrlXnu|P)mb{o{y{P)tQvft`pQ)z_SUqevP)_mfbbTk}(Zoy_`fg}(rdZ`QQlP)stk||yXP)V{^hTTiQ)bzkiZkw~(~XjesZjR)tl]XrTbT){PwZu_dP)yYeRgd^P)y]^jl}PQ)PysyXW~P)ZWRwnmmQ)iieue[ZP)YTXz`tdP){Zofh[ZP)Sq[`krsP){YyTm}PQ)g]iSm}PQ)wmqtk_zQ)[fi}Qlr~([mgycojP)VXPQwZSQ)PXmqX{}~(am|g^UkP)_ldpw`YP)Z_xRne^R)|sv]UpeP)}y}]xSuP)ps~W^RUQ)wju{l}PQ)cUqjbizP)mQcvXW~P)qhorW`RQ)rq~sshPQ)qyuPu`|P)ra_[Rm~P)mu}qshPQ)QQibQb~~(rW}rjbTR)XSuZmrsP)S|]RzRPQ)q`xfVhUQ)eyQ|{y{P)se]`~iuP)z|UvedQQ)S`a}T]xP)stgp_^bQ)ar~VZkkP)c|ldQm~P)cRTzqxcP)T{Xvzy{P)]qWp[vwP)f_fgg[}P)g[T}aizP)o^|q{y{P)^l~svk|Q)lvkUVkuR)~vo^pr]~(xm|{xn{~(fPaRaizP)vSSzv`YP)]XVfkjdQ)|UVuoxcP)oZ|bTZoR)}WagQxzW)Wc|]fcj|(m]h~aaa~(mYZpjz`~(sTtshzjQ)[cu]lSp}(Tv}}Vkw~(S~UkVsnP)n{]y]ntP)wu_W^RUQ)glXjho^Q)vbrTTe{P)arb_|RZS)d_[kZQU~(dR]zr`YP)[~i[t{lP)X~tyV`k~(|[cibd^P)]n|x{Z`P)vvppZfXR)tXPUomVP)~h_ZWwrP)SarpZc[Q)|cnZRm~P)kPyng[}P)my~u`q}P)^`R]qxVQ)ehxhrpSQ)[tnrshPQ){dptW`RQ)rkU{l}PQ)wp`~ynoP)PRQh]RUQ)jPsfelTQ)uctmvWyP)[m[rkjdQ)helUX{qP)pU}_PbrP)b{z`wcVQ)cxsSiSzP)[b]r_yQQ)mdxxctdP)Wuj[xZSQ)}]qtqxcP)Zik}wy{P)^ltfSe{P)w`ufg[}P)nqSdSe{P){c[o{y{P)og{wpTUU)~m]xUQlP)[W}|uk|Q)z~j}`URR)aPZUSu_P)yig~cXtP)rTmSg[}P)`[rSkrgQ)zb`{T]xP)zfxrtTpP)fr^pj_WQ)^_zXyncQ)q|`y[chP)_as}TV|Q)P^bXdotR)xscTqmmQ)[[hw~UYQ)ksilRx~Q)|o`baqZP)}Wim^fqP)k]lnfd^P)h}{RY`RQ)leQQ[Z{Q)h~mWfPeQ)[v`o{RPQ)uWyys`pQ)sokzQYoP)pTlv]ntP)QPPR]vwP)^fZYSx[Q)mUxlg[}P)xRsokrsP)||YSnu|P)Vq]Ynu|P)n}t}t`|P)lnmZnu|P)n}t}t`|P)mnmZnu|P)n}t}t`|P)TUeW_fqP)XxdzXW~P)qlmvT]xP)trccSe{P)}_]q{y{P){~T}t`|P)b]mr{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)|_]q{y{P)a]mr{y{P)gRt{t`|P)zo|Ynu|P)]_mVfdQQ)i^|q{y{P)m}t}t`|P)a]mr{y{P)a]mr{y{P)ffzeXsbQ)fiP`pVwQ)irWpfSbR)fbdQg[eR)e]uyXTRP)suoWq]sP)znbqmu|P)_QnXig}Q)|qX}W{qP)Z]~gQuuQ)uyf^gPeQ)Stni^ytQ)P|_mRu_P)[S|Q}iiQ)wST^quWS)mb|e`RxQ)YUuxio^Q)pe``xRgR)x^}jRY{~({^rdRQlP)~`wW^nQP)[u_nrTzR)r`^Y~|lR)kmvfzZvQ)^rd_etWQ)u`[[|U|Q)ZVQshojP)w[Q}q]sP)QnymQbrP)mboScXhQ)u]v`Sm~P)mywihSzP)^npZ^RUQ)YjpuaizP)xndeSe{P)eceeg[}P)o}t}t`|P)`m^[nu|P)a|e~t`|P)vreiomyP)esbVj_WQ)g^Q~T]xP)ajr{|qxP)wiUhSe{P)eceeg[}P)yiUhSe{P)Wq]Ynu|P)ihuhSe{P)|_]q{y{P)r]d|aizP)UbUfg[}P)k}t}t`|P)tY}s{y{P)k|^`vWyP)SwbaSe{P){~T}t`|P)n}t}t`|P)a]mr{y{P)hSVRbizP)anerjuWS)sSPmeURR)wYrSePXR)alSd{Z`P)U{ggUTuP)w`uxmu|P)TfpcT]lQ){gp~pevP)Q}}k|i]R)}sSoX`RQ)ryXlkjdQ)deho~UfP)XZs^_yQQ)`lSxcP{R)nTj`{ZvQ)ZczeqQZQ)lXYStsPR)ZbhmYW[P){wayV{qP)][]ofd^P)dkT[j_WQ)yP]gUx[Q)cwjzpejQ)wVS_ZW~P)_S`QmupQ)zzspXsnP)Wlz[~iuP)zPbWx~uP)j{Yots]Q)r_fTaq}P)ts{Wnu|P)tQZ^W{qP)n|i[}qxP)[Qe|t`|P)mnmZnu|P)mnmZnu|P)mnmZnu|P)mnmZnu|P)XbUfg[}P)p[{d`^nP)ez`Rj_WQ)yoQgvWyP)[trbSe{P)ts{Wnu|P)T[^s{y{P){~T}t`|P)n}t}t`|P)p^|q{y{P)e{{YZ~zP){_]q{y{P)YQe|t`|P)vRm]vWyP)e^|q{y{P)yuocvWyP)n^|q{y{P)n}t}t`|P)a]mr{y{P)v[{QYsnP)q~c[ppvQ)auknljWR)md`rhz^R)^cQwY`_P)[fmjuWyP)y`nYomyP)swg`_qeR)s_qvgwmP)ehTwPuRQ)gTemV]xP)Vk]bUhxQ)zadXmVaP)bVovlbaQ)iXmgUQU~(fcx^fubU)PWtuVpXQ)~fQwz^PR)wxoc|yXP)sYovrTpP)_Sd]xccP)xPYwgo^Q)oluZZ`RQ)pqmfeotR)rwR[etWQ)y[h~p]gQ)WrSw{flP)lZvgT]xP)rPpTb^nP)upaRnmmQ)rn]nSm~P)jhuhSe{P)tY}s{y{P)vYygshPQ)x]zj|qxP)rs{Wnu|P)m}t}t`|P)]^Vhg[}P)nnmZnu|P)ovdgomyP){bssdlTQ)[RQUfPqP)~VfwQm~P)vbP`[vwP)Wly~edQQ)nw~bvWyP)]vkVnu|P)vY}s{y{P)Xq]Ynu|P)o^|q{y{P)qs{Wnu|P)ryuPu`|P)_gfiSe{P)j]mr{y{P)xkSuPuRQ)r_]q{y{P)`|e~t`|P)p^|q{y{P)j~Q}UTuP)cU_tizvP)Wdl[[`T}(]^`WopQT)xsYgid^P)ZrWfizvP)QWYopevP)b[m_dwTR)fkr`vsiP)hr[rbtWQ)eP^TV]UP)PYSyewaQ)_~XnvsiP)u{][Z~zP)TS_}xvrP)VeQukjpP)gfegw]gQ)RTPxVWfR)UtWpbiWP)kwjoq]sP)spl|W{}~(Pv^o}iuP)if_oQb~~(znaQlmaR)boevc^nP)sa[oVWfR)X_V_gwmP)ju[jt`|P)qjzgd|gP){[owukYQ)b}m|Rm~P)~U|o`q}P)w]d|aizP)ftkrT]xP)t~m`YW~P)iTq`omyP)m}t}t`|P)Yq]Ynu|P)o}t}t`|P)`d}YRm~P)dg_yT]xP)vSRuXW~P)cpotshPQ)WYQtkVTQ)T[aVRYoP)un`XzRPQ)kXnt{y{P)p^|q{y{P)Wq]Ynu|P)eju{l}PQ)wY}s{y{P)~t^^Z~zP)ihsbg[}P)r^|q{y{P)TmdQjzvP)YsccSe{P)|~T}t`|P)b]mr{y{P)lpg[r]sP)y{^_TpXQ)}UQ{k_p~(RVblvyXP)~agfgtdP)]VXbt`|P)fmV~uWyP)kWlcZvwP)]ZyzljpP)]vnidlTQ)fv|npQgP)dwZxfzjQ)sY[wRm~P)WbRowcVQ)hQrX~qUP)raZia|gP)Stq|Z`yz(X[Z}`inQ)~{XlQu_P)xwayV{qP)|iU^pQgP)sey|xZSQ)o|iR}^iP)^eRonmyP)ccl{VQU~(gU}TxqSS)rfWmlVaP)}c`_[vwP)x`Zb`^nP)pqhh]ytQ)PgXTYW~P)y`ufg[}P)b|e~t`|P)a|e~t`|P)}dmthSzP)o|WjZkkP)o~T}t`|P)VbUfg[}P){o|Ynu|P)]Vsyt`|P)wx][Z~zP)vST{t`|P)^o]uT]xP)aYTjw~uP)heY|xZSQ)vdptW`RQ)_gfiSe{P)eceeg[}P)c|e~t`|P)iQ^^vWyP)g[T}aizP)mXln`q}P)tb{o{y{P)fRt{t`|P)cltfSe{P)rYxZjzvP){~T}t`|P)~_]q{y{P)VsVZr]sP)~rwyRe{P)l[ixYkkP)tTTU[~WP)SWurSTRP)selprTpP)tx]naizP)oRvt]y^P)[sqhPbrP)hPutedQQ)shU^pQgP)^ultk}PQ)hl]_^s|{(rYz|]RUQ)}pymwkfP)lUp[ynoP)qflT]ntP)uPjoyl~P)s]nkRY{~(qX`wrTpP)jcio`yj~(yTapl}PQ)x_}WlVaP)oSrsizSP)~nXmQQU~(qPt[YWh~(wSmf|^iP)SuXW~iuP)|h|}QYoP)berSXW~P)ZysyXW~P)XbUfg[}P)z`ufg[}P)p^|q{y{P)vPrbomyP)ioZoXk_Q)wnmZnu|P)jRt{t`|P)mnmZnu|P)evkVnu|P)S[^s{y{P)dceeg[}P)qSVRbizP)p~^s`q}P)s|_YyZSQ)ggeoPbrP)T}P^Se{P)uST{t`|P)b]mr{y{P)xx][Z~zP)qaczaizP)PodeSe{P)yhjl{y{P)tST{t`|P)p^|q{y{P)brqqPuRQ)}_]q{y{P)Yekn{y{P)gu~}]ntP)[}htqpSQ)Yj`s^RbP)frjm[vTP)irThZy[S)WReh[~p}(zZkk|qxP)Pse_]ZeP)w^V]bawP)XgQ[zRPQ)TSYeW`RQ)vf[yth]P)Qqc|T{eQ){wbXVhUQ)kkqfsp`P)^[uc_^nP)leUxdPqP)Zsxatpl~(Whkph]}R)bUim^fqP)i|]^a|}Q)PXlRyZSQ)h}coXsnP)WwgoRQlP)w}{uWW~P)uqPZs]PP){vo}Qx[Q)PYcS_fqP)t~hX[ZXQ)Rbf_Y`_P)Wajj`q}P)a|e~t`|P)mnmZnu|P)mnmZnu|P)a|e~t`|P)mnmZnu|P){kzfb|ZQ)fw{bW{qP)yndeSe{P)`]mr{y{P)ZQe|t`|P)n}t}t`|P)m}t}t`|P)b]mr{y{P)Xq]Ynu|P)wiUhSe{P)Zq[`krsP)Xz`Rj_WQ)^|i[}qxP)fltfSe{P)m`{[cawP)}S|[vWyP)[trbSe{P)}_]q{y{P)n}t}t`|P)p^|q{y{P)mxjpT]xP)}_]q{y{P)rt_jsTpP)]ymfQm~P)pvzzZchP)ejoTRm[P)n_f~}qn}(Zp]jUTRP)b`TkqpSQ)|ourr]PP)gslV`izP)Ssb{V{qP){ynVT]xP)Pv{jjSd~(h`t[XRUQ)^qqUj_WQ)Xorj`y^P)^~SxlbmP)XUYQePqP)`RiYd|s~(|PvYhdv}(gWl[vkfP)|ncussPR)zbgbshPQ)bVdT{flP)xf{RYW[P)gq[rbtWQ)}rym}^u~(PqTQU`RQ)dSvxaUkP)WW~VTpeP)TaPpbUT~(PQlbQm~P)a|e~t`|P)h_fgg[}P)zo|Ynu|P)gltfSe{P)iw|[Z~zP)jgacw~uP)miUU|y{P)l_fgg[}P)UgZm{y{P)gceeg[}P)uY}s{y{P)qTmp`q}P)ef|shSzP)}fkRfdQQ)SQiY}qxP)VyRYVhUQ)YRQUfPqP)hlij{y{P)xRkVZ~zP){lezl}PQ)pe]`~iuP)`wVRu`|P)syuPu`|P)zo|Ynu|P)cltfSe{P)_ZioSe{P)Pmij{y{P)]hxzXsnP)weQcUhUQ)]^bcbiWP)jW|dpQs~(uTimxqSS)zuiVdnQP)P``P_|ZQ)lSxtjzSP)ToXSnxyQ)yoU|uWyP)`XjhdPeQ)UrfYb^z~(Rc~mVWrQ)lep~a|ZQ)Tf]V_nQP)saZia|gP)|YlPzflP)b[ZsRb[~(QWmiYvRS)nzTYwu[|(rpflST]R)ewbXVhUQ)kTV[hojP)aP[{dlaP)mP^RbtWQ)qvqVrQs~([Rit{|lR)wipPYp}}(f~YS~tuQ)}oP]RjRP)jpojQm~P)viUhSe{P)gnmZnu|P)WbUfg[}P)`m^[nu|P)uY}s{y{P)R``gXsnP)dU[~]RUQ)P^hlpevP)VZt}aizP)Tu[Wnu|P)ihuhSe{P)rdtdg[}P)b]mr{y{P)rdtdg[}P)gXnt{y{P)R|lnshPQ)v^Q~T]xP)Prxa~|UQ)W_qut`|P)jb{o{y{P)ojn]nu|P)_TzUZ~zP)d]mr{y{P)n}t}t`|P)b]mr{y{P)oQUb_yQQ)i^|q{y{P)ffwZVTuP)UcX[dlTQ)mvwhelaP)dXlYjzSP)wvz_opjR)or~wws]Q)s|nbmYtR)izvy}UfP)QzodjVwQ)RorsPuRQ)SqRWj_WQ)b^nc_RbP)t}dTp]gQ)fjjd~|UQ)~wY[zZ`P)l]Uc_^nP)xV^T^fqP)ZUQietp~(xTbl~tiR)TURrlrZR)VfhtnxyQ)vg|kkVTQ)Vm{{QYoP)UXXXt{lP)Ya|^yRPQ)VwZhdaTP)vj`}ZZ{Q)|T{ZrevP)|bTYnmmQ)zejcetdP)Wgdcg[}P)n}t}t`|P)go|Ynu|P)zo|Ynu|P)mnmZnu|P)lnmZnu|P)WzlZZ~zP){o|Ynu|P)vl]l}UYQ)UkegSe{P)}_]q{y{P)o^|q{y{P){~T}t`|P)b]mr{y{P){~T}t`|P)b]mr{y{P)Xq]Ynu|P)tlmvT]xP)~xY[krsP)QRt{t`|P)o^|q{y{P)eltfSe{P)e{{YZ~zP)]alp{y{P){~T}t`|P)n}t}t`|P)TT|[vWyP)y^|q{y{P)amUrljpP){Vxu^yQQ)~puV]vTP)dQ[UzZl~(hRlrXchP)ni~T_yQQ)`rfuXsnP)_f`hb|gP)c~_lVhbP)uyvRljpP)[rjZU]UP)g_tib|s~(ewPpY~zP)WzR[rpSQ)_}hXzZ`P)por_zflP)|cyzyflP)|pezw{b}(e}qalVaP)dpQy|qxP)zecxvhR}(sX{RSe{P)RtaSgwmP)[}][QYoP)~mjW^^nP)XSmXwWo}(yddWQb~~(xb~exZSQ)epbShSWP)|ZvmXWh~(or_iQm~P)zo|Ynu|P)onmZnu|P)n}t}t`|P)VbUfg[}P)_rr}izvP)VpsdSe{P)VSkiaizP)nmTfSe{P)]kn]nu|P)a|e~t`|P)o^|q{y{P){hlrhSzP)XW]o`q}P)pg^PRYoP)ywtrxZSQ)tiYt[vwP)wSRuXW~P)agfiSe{P)eYWjg[}P)uVhkg[}P)lPub_yQQ)pWwjg[}P)qyuPu`|P)b]mr{y{P)pvdgomyP)~lij{y{P)q{pz{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)o^|q{y{P)V`Y{oQZQ)^ikSxcVQ)hhxhrpSQ)mZlorpSQ)WdSa^RUQ)~TiQQuRQ)bf{TxcVQ)wcauW`RQ)^_r]qxVQ)xPlYm}PQ)|swh_yQQ)_jx{[ZXQ)qXl[YW~P)xngerpSQ)^eiUYW~P)TSggzRPQ)~swh_yQQ)_uWh_yQQ)md{p_yQQ)ihxhrpSQ)pWTaqxVQ){hmYelTQ)pwzrg[}P)VcnZRm~P)koVPYW~P)g`~[Rm~P)zU~u{y{P)nc}clpgs'V}X}UWQP)Y`daoyfs(]SX[l`_n([YRZxYVT)_rcPpe^R)imRklVTQ)]_^epnnw(uzyxjUkP)zrerawZX)_YPps_r`)vtv|vwaQ)`Z^gUaX[)eyjTsf|d*ddnueSs[(|W|rgQlp(urewvrp|(T~lgwzYv(RXiUQ]jT)kaavj_WQ)jhblQ{yU)}yl}Y^[X)_kaV[wiV)omU[wXnw(gUZaqV|S)v}d}Yik{(Ta~rftxT)kdU[nmmQ)zRXUyU|Q){o}Vfva~(zsQYTz{P)du[i[pen(Sxr|S]d{(ohqXhwV~(g~dcmVTQ)m`yh|qxP)xu{at{lP)Uq^fW{qP)x^tkQYoP)TfVgpiT_)p]dv{Sf{(Vdeck{^T)ihWk`R`S)jpk]zk|Q)jmg[zkr~(d`ff{|xQ)_ZeQa^bQ)wc`i^ZeP)jgu^aizP)ZYsqXc~Q)t|`sa^UR)}{siWTuP){ioUQ{aW)jaZYiq]|(hxom`^nP)]zVf_yQQ)hYPzhSzP)YmTS|y{P)ph[V~V`R(XdplYV[P)lky`rddv(l]]ueTgr(vTvW[_bS)szUvhg}Q)n]maX`RQ)|cyccxly(casyXYoP)SRg[tghV)psl{RcZ])}giaax[Q)Sx|W]wsX)z}iPfbjT*`srhTVSe(_mrxj_Zt(|bohfTf}(XP^_lihx({]l{uvpS)hTVg^RUQ)n}fsh}qT)xmf[tghV)sX|fTnYU)e}QYjcly(onkfbhZS)p]kiqUm|(lovZ[W|S)_[oZV{eQ)Zw`wjupQ)fzufwQs~(grjdRz{P)g~RSwVcr)PQ]Xt`h{(xbZhspx}(mo`uyZ`P)zk}~[nQP)jxZS~iRP)zwr|Sxt~(`issaiWP)rPfmut{Y)VodY~eU|(i{UsUn~R)[iYQW]lQ)w^YuQbfQ)q[YyXT_~(kPUrvncQ)xodou`|P)ZP{|VTRP)nTSQVhbP)mgeQ{UYQ)`jd[flTQ)aVzhvsu~(S`|c|PQU)Uz_}Qz}|(TrPZdtdP)y_nuUTuP)qq|ct{lP)ZkYk{y{P)wVYUmvgt*XWzWpgVW)}]jn|wt~(Zjpwssu~(rhmawqSS)zwkvig}Q)aq`wXhbP)zYvPj}PQ)R{ecgXQP)vSWUzkqZ)[[snzuf~(g~[tm}]P)gro`xfSR)mk|]u~ar'cRP[ZotR)[Pa_WQvR)dvVuSpeP)Sd_nsm{|(`sTVPmYS)n_hgU]lQ)Rg_saaRS)wS~cctxy)~efSgRfy(kUlThQ}Q)duoWhggP)U}~bcUT~(`zuyP}xQ)cW{btk|Q)a{Pq[~WP)U{g_ZsnP)pRXySz{P)deQZogWl(}wg{~dyS)z_wxukpR)r[zZRYVR)dpqbU]`R){kfPoYQR)hVsXvssR)pWVUdtzQ)uW^hn_|}(]VvYjuzS)|jjRcZ}}(Sjf`kYQR)pqcPVpXQ)U^ZYV{XR)WiyvZk_Q)^PTihSnQ)Wzuo^RxQ)vf}oZc~Q)YTogaytQ)UygWzRgR)bw`sZkuR)qkfR}fSR)uThmqPkw(|spycXhQ)bxjhaU_Q)TuW`krgQ)c{{d|y{P)yp`p]nzj)}lYkgfyY)|ddoocne(U~`|^{lZ(e`q}{]yZ)zncht`bU)Wksir}]P)enitup{o(gm{{_Xo}(U~ejVTRq)Ze~[YS^l)iP_xQ_nP)jtsxaazg)bgXThvPj)hodmhjel'kcnwxtZe(zzsd|wsx(kalr~Zug(q`gkWa{[)s|xdayhR)gzZpg`[_)oakypYSw*o[gz_PqP)PX[xVZhq(wwku|pQV)shRqjW]t(owU[ubZZ)hRSsrZQT)T|jwczjQ)mQTxYqb|(z[johz{P)e[Tyymdi)_RSW|S{v(xP]nlVo{(ocmViSd~(ez_e`ip}(Z_VPfdv}(kniwgo`}(Uwww`UT~(llZQ}{gb)mPsY]qWz(|SlRfbaQ)Vm^Sd|ZQ)bS}RTQSR)bl`iXY}{(ycmoPsUR)bie_xkYQ)_YWUp}u}(rb][QQx~(ou{TkejQ)xch`^c~Q)Qm]W^ka}(ae]}PfR[)tcvinSnQ)vPVnt{x~(PRltgojP)wPfbRm[P)avVe{y{P)qPyo`^QZ)cqVlUn~l(fjhYYV}k)wjVfn{qu)YZm|[gwv(^~yboYx{(mjQizafQ)f`{W]fn_){TVgia|R)f~itSlf_(mX^^_yUg(UPc_YvrP)kyph~Xjl(ieztt^fU(yW[^SgPj*sXonVS_n)yTyhS_QX)zo[fZRXh)fPxtyQyu(hTcRrhi~(fW^lfWds(vqhs_Wox'XRztddl{(}m[W]fn_)fv|`i{zy(tQcUae]^)U^zWu^cw(SX`jU}W}(WVXml[ZP)Yfkq``zS)jXaiay{P)fSPuyhVf(b]|}|X_d(WQm|_^^W)kvirxcTT)[qhjdilT)ylhRvsZT){qSf{ReU)SQ}QwWwS)q{YlZlWr(lvgjlP[W)iqv}eka}(|`UnSkuR)_melwccP)tvzlu^qU)kmtmZQlP)|voYWsbQ)X_|u[y~S)l]`YV]SS)|haXuupQ)RuwT|iiQ)esgc}tgU)d}Tg}eWy(yxgUzZb|(z|bligqR)hn_kYWrQ)kbPYW{XR)bTVy|y{P)_S^nagVW)yaUVsqU|*RrXTYfe^(^j{swpwR(QkbdoYz])m~|zfwiV)Upgv``k~(bolzvquz(m~b~x^p|(ZW{jonoi*QUPVVube)YYvVoQSR)[qRT`sk_)aRxms]PP)Tj{qtmmr&twarV^yW(vj{jTlbv(q|uuldPg(sPg{_j~^)s{guo}ZS)pZ}P~x^b)ThQz_|TZ)czbQUQU_)Q{tzrWPu(`_Pmgdz[)Vathn]Ri(fPr[[mxY)hdgRrfQU)P|btQ}bP)|nXzWii~(QgWR{z{P)awuqScxZ)pvPUsjr|(m}nckedx(Snychwc}(zlp_dojP)_S_gT]b~(eURr]n^~(XPYWrpl~(VedautXY)c[XU{xVQ)QatyyQW`)}oef^_]Q)RwPb}TdQ)nviev{lP)yhp_f[ZP)PTt|wvfQ)f{|frmc~(~x{|h_dP)aqupzqUP)cgTTSecR)h|m`hX^~(gmivUsxR)_`PhmSnQ)pV}UbwV~(S{sof[}P)SPw^hojP)nzUc{y{P)v^[Rp|qT)^gZSqkRS'xQ|Qbepa*exRYWnlu*mhgtqT[f(d]Zg}i}s(]|~wxYVT)kbRYc]nb)ylikoV]X)Wbqt`cSe'Ub[h^pzW(Svzz}|zP)]VQ}nhZ^(vV|Uk|}[([vRYkZVZ,`osx~`_c*]mTbdomc)v[o[VSzW*|aToX~{c(o{~bbSrz([UiyuTi^(QQRsgZ`z'a~uur{Vf(PofrhhZg)dikpgpho(nYzqoaRz)liVtRdvl(ks_dXUvv(wlZcbtnR)ltkvaQjU)xZeWPx{P)iYXtYuee(fooUY|Pm(Q``sb]Wa)rldeoulW)ufy`aksU)[Sp`k_`V)`vPvsprW)~saz~UnU)Q~Tzr~bp(plXQUif{(yzsohwqy(XTWaRfyU)VWQ]lTpP)wTV|rRXV)VnZ^eZ{Q)pkYXu`|P)Tx}vWfyU)smdmRjsS)k{_]~sgS)yVYvQm[P)fT|tagyW)w|RkmfRy(V~erZ^p|(mXoYttgU){gq`xk|Q)m~k]igqR)hnVn}y{P)UYsc|`tz(X`xVinid(^pdn~xrl(hkyc]~~h(hcc_wTfb)a|`qt]yX)bvWkw[]|(]PTk^ojP)QyS{ZRky(e_zndwVw'zqZVklY~(cfSxxru|(YtxgtYi[)QyTm`tnR)}i{ZSfls)rRronnZ{(`o~hdUjy(v_j_PPRf(~lsrQakc)XtbxcRjU)SShiZg}c)]VcwQjyy(`S~kul}i){qm|XeQS)cslPkz{R)edmoQVal([chxrgaY)ww^UmiXX)W`V}Xja{(to`yzgP~(vxiuX{{P)fbl_|~yy([jR_nQ}Q){xmjdPn|(V}biThbP)oX]pcXhQ)QzxPelTQ)UZs}YkRR)ftdy~|UQ)sjwUiaoz(bW|`Vn]l)^eUcUz}i(bbaldiT|(]aikuccP)`u~kWkRR)`uUX[kkP)taPtqTWR)fqblzcVQ)wPT`xnVR)nYWlUQlP)oq`TmmwS){X}{g|}Q)nzxr~iPS)kpVe{{lP)v~gad}u}(Pn[ikVTQ)fpfvePeQ)qmTS|y{P)aPmXvwt~(eRYe{ge^(}`rQsyqz*mQPtaTqc+oSac[wP_(^Zkgqpvo(g^ocu]vU)zfPrqril(VgcSoTvZ)sPRZ~quu'{rujpZ_h(TdUoT}xq(izRafYYb(TlZQaP[s(x^qSaym[*wuQptzUn)yQcp^ZZm)m]iYqlTl*{]_j]{`[(Uud[Rcxx(b{soRnr{'xjyel]wh(vmlWxcl`)aSqPe^^b(}}mil{Ta(~xvdalrl*yo`Qx`ml(lbVpTTSt(rfQt^TPU)Tk_|iVlx(S~X^qw{P)olbd}`fm(zswYal]t(aWU{lY|u(lunPwPi])_P~aRtZT)PwvUzZ[V)hwTdTxWW){y{v`yfU)oVf_gjZs(}ialik~}(XejPsbqy(SuXToulu({ovxooVT)^rgzxhi~(V{q}^aPV)|VW~}noP)dYdlf}eU)ZWe||Z^S)[Qulz]ZR)]io_}^iP)xueeWqmW)]^cQekcz(sUZuShz}(kYlrkjf}(pxP{dinQ)p_}wQmfR)sjrX~y{P)waeSrhlT)YnVYRl[t'Zs}k]~Zg)eeZ]y|ko)hSQT[bgu(f``iq]_{(|~VVm{SR)hgt{ok_e)us{vxhxS)jsmnu|n[(X`bySRYi(fQvylbpU)y^Rk{Ukn(cX~dQylh(rrP|cfhS+bzb|^Ynz)}rPfl}^V)SclgfPje)ahf_lUgt(Rd_Pppx}(pfv[T[~t(Qzby{Vf_(fqTffkge(avovUPTl)u[sWma~|(ep`jy|yY)gc_Ztfrv(tbYnwmX|(URnnp|ZQ)ulrf_cRW)ncmSSy{P){cTTtxks(a~f^U~^v(XZwWpQ{r(VrSjPxfS)cuQjXhvT)pa[m`^`T)zta|k_lU)ysamaq{S)XY]XpPuy(s^fSkj~{(tc[Wc[ZP)}yju`gTZ)ta|pz~RP){{TnmseV)`VSdltdP)kSkjdPeQ)mSgkZRST)fbyR^vRS)wc|Vjl_S)TngnrTdQ)wxo|XZmU)g}Zci^d}(`^_qTT_~(VaffoVey(ht|zrpvQ)YdTyxvYR)~xh~|y{P)dt~Um_|}(kl_Qjcnv(muxrUSfS*hsqvzlRs)QwzWbjZ^(nZppsP^r(y{]ke`X[)_gzVQx{T(xsRbqbVc)x]hPyt~i(hz_bdncv)Vhsbim|W)zUTrckwY(xwXls{`Q)ymhiQqu])feUUsyWY)|wTjgwPh)jpbmSi|T*zyokg|U[(]rkldhes(ex]rQR{a(wVp|xcX}(WZ^iPav[)pjkyzaSf(cie|wfVb(gfp}gn_~)yyhVfzpf(lUP_wPll(lQUfXm``)[xYjhjfb){Umrtx{P)xSQWf^^u(qTplppWz(udhnyfz{(xUg}^ac{(u_iz_{^R)a^[[fPVU)cxdYd|cV)wS`ZfluT)Thf~`Qfw(nfSfYPqP)qrdXuQu{(}Xj}ty{P)_[PoRqWi(aySdhb_h)QgtnzXtP)nVjS_q}P)^ayYgVuT)gUsXXx~Q)m|klPniu(SQ{[~gUQ)odSvtPrX)zvgoy}wz(btx[eov~(Q~idXkkP)onuyuzvP)Un~uljWR)WSvy|y{P)Zhmvbsu~(_ylq^rwR(li~mRRqc+zyZwz~{Z,Vx]Y~jbZ(U_ThdUTm(]P_h_`nT)rw|o[a|p(zlpQnykY)zhg_qgdd'he~w}U]Q(hrw}hZRi(ouQWoc_a(nYZ^Qg}m(jfs}b|{o*edgpX]Vw)x]`fYe[r){i|onv~{*cjPQUSYW(qb}dVfuy(|Yls^sQo'qbrv`SU`(u[R^f^dd)p|]ztak[(VqWezr{[(|RfTbyQP+s{_|rn`l(}gi^npTu(ehaZcrUR)brPo]`po(qUUWTw{P)Z`irwYlk(h^m^|XTs(wq^_Wkgt(WcjrfxXl(m{~YtuxV){^kt`ydX)YXip]ZRZ)g|aZZs^W)copbfPhr(mdWX{jT~(Xdu{Ye]y(}n_Wxs}r([t[~`lj^)cdrpS]ww(}YePsaxX)Tpbw[pXQ)dopst^XW)nUy_eUPU)ZfsmckZW)XZ_TVmrQ)VUhXjxPZ)R|Uxxj[{(_bSxReq}(W`ripxX}(ZRjRh[eR)fXbgdl_S)^nsqPz{P)n]^YmggP)Zez}Zez[)oP{^gyTa(ltyVsn{[(cmS]onho(x|YkZ`}t(zxZX}V|S)|arxg~R`)PUjeVPVU)y[gq}qQV)ql{~nZjd)wSkluwuq(R[UYTgVb(Zt|uXy~S)voljrvko(uh~ac`jx(XsZaRf[u(yfu^WXST*hbywzrsn(QVXdziw|(SZvYVph`(Vgusda]U)tVy}_]tV)^]ePc`Sk)l]whbus[*wSkluwuq(lZZzl[tV)hadUqdl{(QRUebwRU)pj[cxeuf(|_WjTz{P)pkZe_fqP)f_XeSQlP)fi_`^RxQ)Sum`l_xT)SYxZlw{^)nqmmW{eQ)bmjuRQlP)jQ]nVhUQ)s_YPfy^P)nogcs{lP)}cp_~iRP)a]VeUhbP)|{{dQQlP)S]s]zQyu(Qa}ifYS~(hSRX`q}P)Wcp_~iRP)zPjo^fqP)Xeg|mYjP)j_[]V`uQ)]d[[xkr~(rhhzXW[P)[ahmSe{P)V|]fsTpP)iU~wzZtT)cYdhePqP)p}V{|y{P)sftkk`r}(jgSick}b(RSrWb}Tw*d[gye]iX+o^j[}ocu'Sfozzi}b(]azcmt^[)xzc_kxvh(RTp`vfgd)hPyzszkp'XdgYdx{P)yTXiZvvh(qoxY[}Vn'kewirfau(Zhc|lUhT*cd}gSr|k)_RzxSsdm)oekmaSbt+ZuXxpedq'}Rs{Qair(Tqpj[daX'uXhzTWjj(cZj|aVdi)fZYwXzqj(TSxzg|{P)QSuXkghs*gwjzfkeh(vqwz]Xjj(Vfr]ddi])}]oZYxqj(|VT`bw{P)_lp|mlmm(wX|V[y|t(ReipmQaw(i~UQTv]s(~zdbQfxa)jwjTWpRZ)|g_wkzz[)YqRrcUqX)hrnsYp~r(Z~c[kn{~(hiswrrTy(Tzt^WcUx(V_zSslQ}(Xjp]uy{P)xj`utknU)y}epUmrQ)]SVlURtW)YZ{TprXU)fVy|~YjP)wdZpXcfS)Tvwutaj])q`VoQnqz(`meQwk~}(Po{wYcQ~(Peda{zVU)cgTjePoS)Qi[vQz{P)U_d]~qSS)Yas{^Zz])^TxcTuP_({j^ZpfbZ(Ri[wfx{T,~oQY_^v}*Xee_Zzm](t~oybt|P)xg~d_np|'jeywg[Sv)aWyTmrzW(hVkYbgZo(abnlmRYc)Ugeh[|XT)l_S|_fxk(h|hfizys(y^Ygf{ct(Rec{Upk['^T~ymd_Z,Qsd`QfVv)mwgoamZa*aV`QVpRZ)nhUrsevl(mh|kxq_{({f~oamho(|rkcpSTu'i|[fpQWf(RW^QYgiV*cfq}h[gw'TQPgcZnj(q`xkj{{P)rR{lf}w])QZ[btprW)yTUZayfU)seZzlgoU)thfghz|X)Tjcdytwl(Qekd_}Pm(gsno]|Xr(ekUjfdzY)P`vdtgZQ)fw}vWfyU)ehUmvTxU)VWVp|pSQ)RQUTuRXV)|gW_UrUP)Tw`zfUcz([}sohwqy(Xr{zRpRx(`iuvWSWP)msekrVV}({}~aeoU{(cts^w{QU)lTw}jjWR)k~``_fXR)x}[poQqR)sWpnU[n{(_qw}|y{P)ZYbpRjiQ)[ydS^]yX)Sak[krUn(|{liwmqi(SnbQ]wYT)T}[gSnid({tixxa[~(caaXdru|(zpUcmj}S)vkouTUie)UphZnZoR)}mTdrojP)]a{z[QPa)UqQuXqoT)lYsmpWYq(ZUwkfv`x(R{`qWQ_z(Yef~rdkb(iPyksSy[)lTi_ssR~(iidWcsge)afPpPjXX)nZYr{^hw(_}]yZgP~(T|TaUx{}(PlnZzRUo(Uzaaa]zg(}nwfYjyy(WXRiSR{y)qykzSfQS)uPYlqz{P)gS[svWVP)|YlqnYv~(zdnvnuYP)egrpwvrP)viZvrhPQ)ksY{tjlh)xkpP]sz~(l|{gomaR)h|Rl[kw~(fVlVXWh~(_zgw|arP)~{mSP_R~(zR[V_q}P)_t~`pYv~(wVjoeo^Q)Syh|oQff(UUtQsyyg){z|`tqZP)xysbq_dP)yp[RWwzs(SdyZbr}R)ay~qtjf}(zg~`VntP)je|iUpeP)_[PqXW~P)oiWmwh]P)hjpm|y{P)R_}PusPR)gXicQkPU)[^UkuZms(sjp`^Yft(bcVQkUXd*__tueZyd)WepVbl[V(j~VQ`|UQ)milgrTkx'c_]`Ywc`)a[gdTyUg(UrXu{^Zr(tzaq~_uS)z}knwvfQ){cZrPljy(fcPYTyl{({wvUm^T{(Y`Q}vP^_(zbXsq{ze*dpQvTRhy)ypWc~vqk)yxRhxvpS)QUPug_cw(dlvjtd}|(|^oR^zzy(rbaZnUqe(s`tPqdl{(shnkSjYX*zrzP[srr'vVht{^Zr(}s_fmz{P)apfevRcX)h}un{ReU)`g~QouzS)kpV~njnS)PpSeiS`U)rthv|yTV)[d}qyY_d(ykWsimTq(pcpchzrV)jwh}hinQ)m^|u[y~S)ug`saqoT)SV~_wQgP)Y}tRv^qU)gwe]TzXP)_mWiVcYT)Zxv}eka}(zucnSVxu(YtTnxz}~(VivQu{`Q)Y_bPPm[P)mdu~ew_T)nqioSmrQ)VdyXxcyQ)luYpj_zQ)pWSjlihx(jSx[|y{P)TQZsig}Q)z^fuYwiV)eYykaqvo(Yd_]aUTm(SX~s^Zv}*umZc}rU|*mtp`qlwQ)PWmUdPSR)W`yTf|iz(mVWYVXtb)azUyaQgl(vpxjTquz(yYR~i`ZZ)PYPxXv_R){neduopv(hWc|Zg_z(leTiVjhz(x{nlhtQS(Zs]nhts~*hzVphXfT){]p_tqPs)`^oa{fQU)vj`adXPw(Y]Xlchi~(onXip_}t(gVopZgtb(_zqxzvsr(`rnkP|TZ)_suVaPUk(~ZyR|UPu(pP{}pz{P)SyhpvvdT)lvs^lVkR)s]Ya~U|Q)a]~^znVR)iV[fSTsS)zZf~sk~`)VmW}dZVT)|Zu^shR}(`ZhjZkiS)VUg}txcP)vo{|UWfR)wkXuVx[Q)][rTvhPQ)sz{PTx[Q)p_PgU]UP)~]Y{PQSR)_XUj}rqq(YZdnXSzP)VynssqUP)VuWsdtWQ)Pgqrtppx(ZR|egSnQ)SkvjQx[Q)Rmn^QuRQ)yjuiV{eQ)o_U_c|qR)U{eb{y{P)gp_UhSzP)[gdwb^z~(]va^t~PS)jP{flbkS)pZRZl}qT)ui{]t^ry(nWTPZngs'skcvZvkQ)^m]gizYv(qP_blri}(ef[tmuf~(qeunXvwP)nUoZg_|}(Wil__RbP)[mvPT{{R)pWRVftzQ)r~yX_vkQ)dQ}TkuWS)ntS`P]^U)uzZvVr[X)oaUahap~(hqdbQY{~(~Rzo{|xQ)}cYcqQZQ)Ue_ilggP)vtytjYQR)^oeacRfy(wSYPx~~V(mXygvYWx(ndslRsz~(hZslwy{P)YnS^i_bS)_i^~ussR)[mvxq]ZR)z~qomjWR)yhoY|ycR)|nYvQuRQ)]UwxReyS)Vqqc~xde(uxr^eP{R)z`g[hdtQ)xyuo^RxQ)zbtgS]SS)Vbr|[k_Q)YvoeV{XR)aVYz~UYQ)_prYyRgR)TnjRcZ}}(pUWgd]aZ)Rmf~iVwQ)`h^ymudR)}gx~V]lQ)pa__}UpR)f_rVlgZQ)~kaRW{eQ)`lRsYk_Q)ydd~lrPP)tPvW|y{P)c}Xxs{SR)~Shzk`bU)lulsqhvr(dZT~sVWt(RZjfUd_`*elurljyY)oqtPSy^h(s{kPn]nP)ujVhboRq'Wfy[ikra)aUzwXqke(gnlVXp{o(Xubx_akS)}jyeS]lQ)PyurxYzx(i_xxS^Y{(^yxms[pz(}xyRpR}^(jmQTrxPb*hql~neUP*Qd~kktQl)r{{VyZQT)Plabwcnv(`R^ucpb|(riPnnRwz(eeXswSjd(minj]tWQ)Vh~jrUSw*mW{|]x|k'vResvYhq(whyWpz{P)YxTTwnwU)qwxRbUiS)rriSgdhR)|ThwRYVR)yx_UnbkS)a~mR}yVS)TWrjnp|Y)|_toXW`y([p[p]yrT){mvrbntP)sbr_XvRS)WfVSW]`R)ktSpSVr~(QzZ}okzT)lVs}ypl~([_Y|dgeS)jo^bcchP)[{zYYw~m(WshsTPg}([nZZx~_~(~VWwWn^~(hSbsYZoR)Uy]RkjdQ)lSmTSQ`Q)^lrWsTdQ)n|vwyq^U)~qWg{y{P)spn^WhbP)u|XPZ`k~(SWaeT^vU)tjUZQanT)Q_fQmxm](^u}mTkwQ)XWQS_]rc*jQQls|gP){`cq^zry)f^cvSr|y(w{T~Z`r`)d[ytlVZY)XmXong`Q)emkfkVTQ)|clilYtR)rpgewhgR)pol~haRS)XzzedZx`)rXxPkw[[(S[yQXq^b(cxjox~ns(xsp[YW[P)sShdWtxT)VUYas}gR)^YmZ]W|S)WaTiaPP_)__}jewiV)i^XqYjmx(d[Tgfpmz)j_SSflZY)eh{pmy{P)]_j_yv~~(apsQW{qP)Ynmmt`|P)Ppp[pQZQ)rnia{flP)uSRuxncQ)QhP[X]d{(hkVWoubs(lu_ipmVP)~eizVsbQ)vc`i^ZeP)UggXTTiQ)X`sj}|xQ)`TRPzkr~(ZikR^URR)lPwgvTY~(T^eck{^T)ywXXjd[S)qRlTWoyR)Spldg[eR)`zct`y~S)YWybantP)PmTg~qxP)TclTfdQQ)VhXTYW~P)n}X~W`_P)|f~j|y{P)aqSQmbaQ)mU{lgg}Q)grQac~Y|(hg^dwtT}(UbUPbbUl)Z{twYX[P)V_z}_P[}'zpeTvw[Q)lbk[^]ja(Zg_i{tgU){yjfdbnt(kYR_Sxly(W^P[{vmP)f`fow~uP)jX^huhi~(obW[mQs~(oQQsyi_~(`Tcsvwit(kok}VeWm)gYZi{^jh)asZ^wQ_Z)h^}{V{eQ)SrpVxm{|(VdkYkQs~(pQQZR]n}(^~SgdU}u(_apslVo{(u}z~uehV)RXr{y~x`(RZiQZcly(hiUdWz{P)wmZrTTPS)mvXot{SR)hUn~hSnQ)W~}XfPeQ)dlu~nYQR)|yPh~UYQ)eniUQeaU)XdcmV{R[)TcVc]RlR)yX}cTm~P)|k}fqpvQ)rz`qbinQ)zd`sPVfP)]PtropjR)pSQWTu_P)UmqqZRlR)jtsprVy}(RYZv`tp~(Swk}va~~(YxjyZchP)zVzTkVm~(ZlzQvcyQ)[Xd`qxVQ)htsx~|UQ)]YZjVhUQ)oj`cg[qQ)RzWg{y{P){vbeQl~}(ySs~]ZW])^Qqvg[av({wgdpyr](p_e{`p`X(_}m[durl(|^|xSlS])~ivkwRql(nPpoze`c)d`efg~zP)}YYy]bi^*U^zidaV|(c`[z[n{u'PTlnlZrW)Pj`Qtxjk(uTYrntox(TWxVolYS)yV`qn[oo*U}^Zd~aV(T`ptniZs(UcvYn_eQ(Yaag|vxX)Sfpez[p])Wee_UPdZ)TWe_gtnw)bh|`~j}W)|Rrwh^qs(l|y|[[}l(_PnrTk[b)sVcYkkSx(Xrzany{P)orQywTQy(QtbpjrR|(qtU_gov~(c|YeXW|S)VZq_h{W^)dplwcaRS)oeVek_nR)]PcqpQqR)VUngUdgy(oagzZlaP)Y}orVeZ|(^gdytyoQ)jztvzQ~Y)g{c{nw}Z)XPziniY|(]YWpcwmP)cT|Qe[qQ)pjtSup`P)dxmWkqyt(YjoPjpSQ)VhYzSnrS)h[t{eR|z(]gXa]qZP)uraxs{lP)gSykukWT)v}{Zm}PQ)^]dt|y{P)UdXhc}PQ)Tq[lzquz(p}ybPsil(tarSPa|p(Rycyyt|P)oZo{QQSR)s_blb|gP)xQtVxix]*|v}PRW~P)~ocepdpd(VaR}meab(ifTSdnik)[}]{oU{x(e^U_}bgw(vv_mbw[c)[iw~dmbX)faYdsY_w(lm^_VRqp(fcxxljpP)x}t}t`|P)ZYP]lfb`)iwWwgVRr(uijf]TYa)zRv{flvP*mirX`}R`)zwwzahXa(pbpU^koy(Zhcs|^iP)fvnvRvp~(uqRy~geg)Yj_kTy{P)_pes|vUv(x]^uQQYx(b`wjairz(dUWVy|W}(cnkqlmRV)iSic}qjT)WtuVu]oV)jP{_}^ZT)ro~b`hfy(Veec`lV}(ywrYlVo{(b[~TTgjq(ote^via{(n[^]o[p])c`PqWi_|(uztjs~]R)a|{j[nfT)xjgapmwS)R]ZivsoX)u^tfRbYR)vQoYpx_V)Wcuwqam}(a[ggnYv~(j~V~U]z|(}W~]~aYR)fn_ZrxmR)]yh~|y{P)]SddzsPR)gZ||{qk])]`Ywwzuf(a]wo[gyd(ci{}{V|`(|ZTxQy_c(Y}vqvSeW)vezrWXbx(]kvhaeTV)|}omQPsp)hnUi^{U|(kYvnq[^q(crT_S]Zb)lpch`_`V)^}p~WQ]j([y[syvit(Qxmlju}v(Swco{js`(S{`XZvz`(m^]Wcox{(]}RqZymf)_turgPu[)`c{{zrvq(SgoRxmxy(fmbr_iqV)]}rkeuhh(lU`p_mcV*xnbr~Tr|(uhoe_}w])TunYi[^Q)yjkQX{{P)ijfWzqtV)qiisoY[T)~gelWh`S)eze|wsgS)a^l{S}ST)xbdUtT[{(WyP^to|u(zksWnmqz(vdPo]RvT)|p_wpjpP)QZzXtcaS)mSZTay~S)f]uryh]P)VVPusywV)WaXx|sPR)ZsRYxkYQ)zbsoh^Qv(dwVvwUt{(ha_xb`YP)x}XT|hay(tPbxgt_b)rrrlcYcQ)dR~qXnhQ)e^cU}qlQ)wspUrxyQ)iyVQ}vt|(gexYPz{P)ayiXve^R)^zlnyX``)ZXfVUh`^(a[}ipw}U(uruztWk{)exQwfTdv)V}zjfmTg)i_~`oz]{(apU}Vuyj)wSZidyyv)Ss`P_rRz(`^[Vdps{(_`xPgjSl)}cfXcYYW)Td^whZpe(|XopxURr(^kefswRu(owop_fpp'^SkuccSS*|{fZveZm({dvwPw]|)wV~WR}p^)PqV[U`]o(_iYbwWS|(Xz_x|scy(VmVqdVmY(}tYVW_ru(R{yxqVoh(cdoWjnlR*ZgWyjee~(i{t[e{{P)PUh|j_dP)d{gviz`~(l`RwZkw~(ynirVsnP)ew_szqlQ)_aTwSx~Q)nYkax^yZ)dZ}^V]vS)Poaelgs~(XRgsSx^}(qRlgZq}P)ji]rYxj|(_~SejjpP)zeu[jSd~(xmnv]q}P)djzpbV}Y)hs^m}_bS)T~bdfotR)udavR{Z~(m_eqik]r(pjmy[rgQ)[klgqPP|(ogo[mvrP)obYqcaTP)pbjaPuRQ)i_Pgu`zS)X_ss|y{P)bjp}dXQP)f}Qlf^p|(wpshiUvZ)tphdh{kY)]lWWkmp|'qafojyiz(wmXxnwry)f]utsW~P)iw_n~{ZV*Vductz~s(`|n_Syag)ac]_btr^)uZkjPsb~(WW[QbUkP)aklcp~}U){ww}QwdT)sw~mn|{T)pzgS|[mk)e^xccuW{'p{UzSwvX(xmr~xwek(ozfng[s}(|Pk]VjSX)Y~Ut[bpS)qlxXnPVU)VWvnSyfg)wRd_oVkR)SRuhZP[{'psx~pYtY*drl]]ir])t`pbay{P)camb[vkQ)luavePXR)hsV]RQSR)wd{bv`dR)qwyh|yoQ)iZZjv~iQ)fby[o_r{(snyfT]W|(nl~|fPeQ)oepdaibR)fgh{pu|P)_lubgrqS)^_hqb|qR)ofVvsmVP)qyz|bwwR)mPbWQ_u~(vjQRTvuS)p}~t}Qwx(j{y[mcrT)uSV~RemT)hQmigaPV)dwXliX[R)xPugwpSQ)vVvTw~iQ)xofc{f`Q)cb`fkgP~(lQaa}y{P)`yagbR`S)WkwxjWtb)|[]jySrU(Yuvh}R^S(kecc|^ul*Ywbtiooi*}mfQu~mx(_]}Tbvqy(zf[qcexi(dS`kjegS*oyQfP[c^(SyegTepd(sn]ru}xg)jgg|QRQW)WfSsisXb(~UysU|Uo(xfdvcyQq(cWenken`'ye{ohVwj*]fTYSnca)s[^Zvmk[*udegl_Y`)ezVixPig(c|T`tUZw(W[|qwQwz(TQi}uebt'zhj^n}q[*wd|tczWo)xhtkbr{}'Wx~}{{jo(gTj}P|{P)W}gxYZyT)tl|~zRsQ)xbv~qQZQ)]_{ectWQ)txW[]vRS)l|`ipha[)VrTp[WYS)ny]]mbo|(sPiSdl_S)Wg}Pg|]}(x]Xjwa|R)e~eypgP~(dzVm^ka}(nj}nXtlU)fssVtr]~(mabg{c}z(RUvbXanh)}~zobXwS)ljbn_Ucz(bwghcfRy(So~xe|vT)]ueZtVy}(w_uPPZXQ)`Pp[c|gP)l[]hus]Q)[TlwSpoR)zz[d|y{P)|]pfs{Yv(pbp[xv_V)~plarq]k(wSXYYW]c(TpptQW]X)q[jvhgXT)qs]UeUkP)}k`lPQVs(tU|tg]b~(zYWribPh)Rr^pmxag)m{WaZnyP)_q^[acVc)TbkQmtgz)u|VinuWy'lY}korTj(g_ypgw`z(yta{lmhm(agUxsyRY)hhfyvsPR)cY^ccb}Z)`}WV}wmU*Xl|qdVkR)jmuS|[Vt(]eeVo~UU)wWnPiiVw(jzSXrjSX)hfud]iUS)r[v{T~nQ)`sr^ZdX}(iXWYaz{P)xY`qa}Wl(mj_{e_r{(Rq[TUxt~(iUVvafXR)cnp]|^PR)e]TumbaQ)`XtnfPXR)fjljt{`Q)kqURdw^j(n~nbzqR|(wpQRTvuS)v{sp{yaU)bjgf|kpR)i[i{smVP)zod[egqR)gjSoeX[R)tgh{pu|P)wwZ`qpvQ)^js]V`]S)g{zrPVWT)[lqwfa_R)WUgSUnx[)eWsSQ|U~(zwcfRm~P)o[{eljdQ)QUZj`^bQ)|RVy|y{P)^_UwblqZ)rsu`emoi*zpbiypuu'gja_{gdd'Tvlw]YSv)ae~xgXtb)WQmvlr|y(QdpdTepd(cVTmP|~s(^Wa_]UkR,xS|nfkfs)d_r|xxqy(yQagUzbS*`sVcslbX)cktW{rVy&f{[^V[ea(y{e[ifUo(t|}RRXfi'exQ]l`Py)rbT~wbgY)iwrxdjq{)Sde[t{Wo)vwXmfvVu'}]y}zyjo(VXm~}oQV)efudkycZ(y[lYVv`j)kY[Px^Y`)zr[pcUcz(_vxyuWZw(ham]_|{P){~QU^dU])kzixrmo}(Zq[d]XQP)eSYaPQx~(xaX`xZx}(zYmmZcQ~(|eRf}qUP)eprS[va~(PY{PTR[Y)avjchjt[)_YSRpdZi(SR|oT_r{(XTdPP{XR)aRnpmP]{(brr]lkdS)vpa~dtbS)z_qyPd{}(yam{adtQ){Vas]UuR)jpgtYs^W)S^ylvzSP)~`syXzjc)cmy_l{eQ)]}|XvnoP)R[QaxvrP)`WshQuRQ)lw]f|y{P)Xetnhvc{(urUbWzin)QnRSrine)X|Y|cPTj)XnYlmRYg(`ZVRYR^t(XtfYhtZV)o_`WVjk`)~s_ipqaZ)eUi]QiSa({b^dZzU|(mgpVwkgX)wujlZXzc(~}tnTijW)^{|XiTYY(yWr{vRlr(kfdfluqW)s~[fReT{)Svstjuee(uobW[XUy(wkxTzwgf(rfkPZpVT)pWdrRncV*nYjrTmkP)TnvsljqV){rsYTR]b)pZeYoqvq(v{VW}tSu(oot_Rs^W)XRyVyUPW)rPocbx{P)u[mcvjWp(zc|_ho|u(}iuvXcQ~(RiW~sV_S)rueXiz~U)Pp_fbixS)XqbUpY[T)WnbwTxfS)~}uWU^er(busrWz`~(Pgsoh^Qv(i~gXVWq])rUz}jQSR){ybkwywV)Rj{dSo{~(lcnYfwmP)WZzXtcaS)n_dwhdtQ)buch|ZvQ)xqX^]Zq~(|{iQwigT)SQnZ|Qwx(z{gt~[b~(wpsZzqlQ)frh}^fXR)l^UpSeoQ)n`Ss|y{P)oW|wc[[X)TweStUdv)~QnafbQU(xSbxk~Wz'V{dlYVSp)X]hWsY``)RaUiRQuy(y]rdPps{(hv__k]yt(gRjyht[_)Tr}|iVvV)n{yzx{]{(d`p_Rt}h)}i]QPUaj(VotRZ|Pm(~dVWPdZk([smgQ}lr([bqPRi}{'e_{nneZr)Ubfl`T{X)rglulV~s)atTrSUoh(ZoTWulV[)yn][ode~(Qo~~f}eW)XjmZQ|UY(TZc^_glb)_cgQa|p^)kU~VQysx(dZgrXYS|(Wka[Z|{P)s^|lrkfP)ickW~f~u(qP`pYpP{(x{b_h_p~(oPS[Sp{Q)]{ceomyP)`ea^`yhR)y]p_Rm~P)nsQbvZQT)dfpg_ght(T}kvyeg}(nSb{h[uz(t[q{{^iP)qo}z^qeR)Zpit}^iP)p^mcxRZS)bj^|mSzP)ji~`UsxR)gv`TqbmP)muWqPxdV)bzV~~`dR)ohaegwRU)}~Ttx_dP)~bggzne}(YXRQus]Q)ZPkbYWrQ)u}kc|y{P)zqtjQvf~(u`tTWsbe)i_tZ~[_h([`}yvX]Q(p|}`nqzW(j`tnTPgl(wrw}k_r`)Zg{Xogab(RcuP[yag)fmRqrkfs)aj{xqihW+yau^~aho)z`w}~ocv)ahT^{fPa)`sWwlUcU(YgxTyzln(S|o|Z|d|(ejfYumQb)vcXlVVoV(uSVvyeXp(vPg|di[h(eXRaZQhh)qSchh_my(}}_gVxUx(RPqbgYjd)yau^~aho)w]vpo^my(_^ZfPuai(Q[yn}fyi)[~fQf{rX)P`zQvz{P)[bT^Q_w{(XTiaRQU~(eezm{y{P)Ttgw~isS)j|[YZ~zP)tux}}UfP)TkTwUQU~(zTyxvkfP){S]lSwjz(~ydeydXP)_aTqely}(jopxketS)jV`t^o|W)}flRwqkx({yWwey_X)jrnyVglP)c`Tqely}(W]]lycX}(lPWffXXa)nZ_ajY{~(QUVwtUr~(f]fP^uox(zcQifQgP)[XuZkVTQ)_meVlVwQ)z~udtT|~(VkqV~y{P)ftz[p|eS)eoZ|og|p)hdtS[qyk'huousl]^'gzS}{cWe*Xwegmi|p)wnz{fyfq(eR]TapUl(esSxZlof(j^zPuV}r*qy[_l{{P)fsqcQrUl(w]ak^rfR*[US_{Rp`)~fmS[hRt'rb||b]}a(pUrvZZdj(rf[~PxPy&bei~dbmi*W{bv`wYd)R`v_Pwtf*}zSbm[un)P^h{]y~[(cx^_`sUr(pXioxw{P)nVxvq~{m'R]lWu}xt)spWrPZun)eyxi}rPn(QzlyUvUr(kPqwS}{P)iVve}^u~(]wdzbay|(sP|~l_|}(eVbzd[ZP)f`vrpxVQ)[heRW{qP)aY^zfd~S)vYov{y{P)c^bjZhW}(|tl_`irz(Th{xcu|P)`htv`Tmz(WkfdYnQP)ly~azy{P)Vyx~qTdQ)e}yZpheU)sU}je~zP)W~xh{PQU)W|anszl}(}cippZW])pbf}^PtS)lWQshh[w(|zd|jwhP)Pjo^h[g~(sfxzxZSQ)]tQYX`iR)P|g||y{P)zxwjfW~P)Wq{SU}Ue)XPW}v`SR(lZQny|eP(n|t{uUTo(T`a}ziqt(bQnh_`lW)X_wf_drT)}YWQ`yWY)mht|Y_lx)tz_PTci^*lWfaaxWe)i{iip}mb*wympak^])VydakSdY(zx_tmfgn({vyzt`fo(sz[u^jeu(fi{eg`Ro(rymeVfuy(`k}Wu``v(b_gmqjzd)btkQ|_qs(Uv_XdXuX)^d{`itnw)`|cjun`Y)fe_ss[p])Yqsme}~w(P~hlTYq])Xc`Zsuev(u{VZ]{{P)h{eTaUiS)nn_Uk_nR)YYTor]}R)gkkscqoT)h[kxeeoQ)}vysrpx}(hqXYmrR|({dkjdly}(j^wTd^bQ)i{{W[ZeP)vT|Qe[qQ)mecd{RgR)hz}l]Tk}(Va}VVw}Z)W_odeUXZ)gkYcSa|P){{orVeZ|(brQXcXj}(VTtleg_z(nYvi]bmP)Ya`{pmqz(piY~Pz}|(dPxPVZXQ)lbqwj_WQ)_`coj[eR)gZ^qlVm~(j]e^~y{P)aTUXn}]P)Thr`QQSR)Vi{me~xq(qxkd[]Ri(Pb]zWgZo(]`WyPquz(UW_UyUZY)m|ouWnik)]n{x}sr^)flzemwqy(xqka|_ho)]b^^Tkx]*mgyXg~{{)bUVRfwaQ)n~`eflm~([_ms_yQQ)ijPmtjm|(s{Xbf[]W(iduu[gln(kfr}xokv(m~mU}wTf)wert|^iP)`kn{dYYW)g`tghheg)tyW{kuuq(nsQVRehR)ykxaapop(Qczf_WRr(xhovmz`_)_sRXgkvP*upylmy{P)eSdlwTjw(~bRcUhYz(usXuQm^|(f`mQYRn~(mSafboS~(ugXbnbuU)uXfY|soX)^litzZhU)c|mXQa^y(tl|_RkT~(Qp|xlVc|(rPzbQrrw(WQ]thpjR)Ulu{UiXt(_mziPg{T)dyh|`vRS)ztVZ]nYU)qpgcuTnS)aRr]mam}(gRkUSiUS)[ofYrniY)e]Uq~X`{(hPsq{a~~(PXvmhoS~(l~ZqbXtP)aY_}_n~R)qlXYPz{P)~h]qz~PS)jQSaaSRb)Vxtyerj|'aQybPhVp'}m`bubpa*odQ_m_ds)bUpzezfs(^mPixs~_)]qzTXs]k(ghun{qV{)caypU^_h(kZR]iQ`e)mSsf{RfS*]SeWvazU)st|lU[wd([powzwmp(aWVXWqZp(`Sn^TVf^&|^}jp`he*^pSr|_|`)^|jamXV|*wdY]bqu])w~Yswbml(vUxool]X){xjYSwTa(pt`g]cfj'|Slswfl`)eUrj|fQi)W_{md^`p(P|~hqhko)|d]xr{{P)lrtzeVX])qre}UxWW)pVTtv`bU)e_oehPaW){^uuZi[[)PrvqgzYv(sqgZal]t(_Rha_itw(_UZW|hVY)^WPVtzvP)SYdlf}eU)kh[sxh}S)u[vPvYhS)WihV{hi~(ysc^nWTS)w_}wnoS~(~djPsbqy(zhhXoT[{(l}pnPU_Q)ePuTg^Y{(x_`|akgt(qjrvrgST)WuXtxfSR)gdt]`ytQ)pf|dnQeS)pgrWshR}(kwdWUz{P)vUe{_^z~(nxgX|]_{(}iqScns[)VUrrq|wZ)|qXwzurQ'b`yabi[t'{xZhlgvh)S_dkncpU)e~ss|Vjq)qaYePqvo(_jfulqoh)dkqj^l_e)gy{wfZ[R)xffsd|s~(r[gcZwsX)h}PUxjxU)t{XpqXYU)uzragbnj)WTnVio]}&gckvfwlh(ooomPRdk({|e^omX|(XSSra^VZ)^mRgTdRW)d~Qm^eyS)cZ[ZkWii)tacWZVbl)kRXq}Xf_(py~Xmo{t)qmvZPRTl)QumzXy{P)cShp|v`x(`S~r]f]{(U[oTUTw|(duVffg]}(`bPhukt{(su{nu]aZ)`fn]VvjZ)riZb{vUX)fxeqhdUz(cbcTZiWP)^icxmru|(hnk]{yg{(ke_s`o^Q)jdayYQdz({baea_zQ)hmrpibuU)iVn]finQ)~WwawcwT)ofUt`~zP)Xpxoqs]Q)~fWwgaa~(b_xfvXq|(vtwnS]UP)oVvQ{fx~(W^|RdXQP)pXVby]}R)d[ev|y{P)ym}gVgSR)SffWxrk_)T_lPfYYb(cXf`Vb_a(rTo_hSYc)nVTzgbZZ)ca[l~f`Q)xScpqS{x(Ys{dwrb~(a[s}X{bS*r[qdPpcv)TZRiyP|{)wrux^wgh+WR~vQdb[)xuUXxqQa(iPa`Ztip(ka{tQcRu(jmv[U]cv&mqVcjqSe)a_yhVp{Q)cw|fykhT*zo[dUu]e)acuvu{pf(fndvgXco(^Z[zjeVb(s[U|z~jU)np]|gbv[)UhSdzapS)^_[S`nuT)uc[|~duk)ZTp[r{{P)]RP}Rh[Y)Zprdc|cV)mSYZWTgT)x|sSbfoS)efusYhVk)k`~yPYZ{(W_p_tpWz(YvahPY}{(_`|rpqQV)klcqlo^Q)k`yYgVuT)^pedpbuU)dVek`Qx~(`mco]c_h)dkb_j]ij([bleSWyP)_rdXuQu{(WZeZe[P}(o^ZQn{W{(YPoX[z`~(P{uPw{py(yT{}YkkP)|PRo`dtQ)hUw~fwTR)uP~|SnzX)_asTkz`~(~Unt{y{P){^weYc^}(nuikWVTm([^dyW[ra*exujrihs*_jzufZ]['QeVd~owR(dwhwTdjc)|eeQi^Ri(pYuR|kln)`hYn[T^S(SbkyyklP*Sbj[fc|p(}jSvl]v^(eQoq[]W|(Yrq[TUQo)pz}pg~Pc)ZerzrsSe)]RoY~Vi[,VlwhcocV'Up}UyWSk(sRWTgfdl&_cfiTpTu(iYQYpSie)}wmURbpo(Tg^aTX|t)hqWb_R|W+V{ucmcem(rk~uWUU`(Z{|f_|{h)_|RdY`k[(jbgrzw{P)RslmYuuo(XRbhijvv(U~QQlu^y(fP|[tvUv(cU_Pr]mw(Teqmw`Q])vuvj{kt^)_UXwUQYZ)py}~qtqs(fzkjStdP)e|XpSgpy(ij{jfV{z(sU_`|Sa{(RYlR}hQY)Zumlz^^u(k][TmPvR)RXThn`lW)bexu{knU)d_p{j{s|(VQstxrvU)[qTZUqi^)d}hiXcqy(SeUk~a[~(wXRsV`k~(W_vR{ye~(mwh_{R}S)wiU|Uz{P)}{mPrdgq)xhsg^kdQ)quaXkhoW)m~xzPveZ)jbSjvjY~(jdxS|yXP){PYP[vwP)`RYlUqcU)Vsbny|UQ)}ehp~i~{(_fXvd[|w(Vdi|[PqP)S[]YhUcz(~Qma{pv[(dbg[Ra|d)akQhPWZY)UinrPlpR)utSdlhXV)WqbgPV~}(WfVipevP)`~mRsQ]}(_RaeVT~{(QTrrSrz|(k^Qv}VdU)tTcVcT_~(mbkumZ^S)c[Qdk}u}(bTQshojP)|vYXR}bP)[ua[YytQ)XSTpwy{P)TUT{kYco(Rvhi_fcT)hW{SctnR)rmdRvWmQ)RYcUWhxQ)c_uTm}sQ)~lhjt{SR)i_UpSeoQ)VhRtcv{y(bXqfgetS){_UqT}n~(fPkT{qxP)s~Xk_^nP)ljjZYv_R)z{ZkuTpP)kr]P_yQQ)cictyRsQ)`UttdXhQ)i_Zv}y{P)qtUWPuRQ)]Thus{SR)h{wqys_}(btyaXVxu(fkyu_^bQ)y~{nVhUQ)ctmSTx[Q)[xq|{y{P)~wWUbPbr'}w~^c[PP)lbdkXP[s(xf~srf}m(`P{a}{XT)|uksZv_R)YlrklVTQ)UrasQcgw(ak}QkUkP)mSvgXnbX){rkTgfPa)sWn]wwaQ)a_^_Xdb[)jVjqYlXf*w`VzluR[(lUudyd^p(ajtswjm|(]iU|m^Qv(ZuxRxymT)fQYSdtWQ)YxYtq~}U)}hugXnbX)`dWrmvnV)rPYjX|fw([Srdvx~S)urz`czg{(ZpRw^c|T)}U^ggSnQ)_{}]rk|Q)X]ykze`~(lht`Tz{P)sUjh[QWq)XpYRedby(xar|RYq|(QxW^xco~(_y|sxnX~(jbfZ[va~(jhq``qs}(vn_xedj~(T`Y}Tt[])}~^i|rkz(kodsncaS)V^lr|ZSQ)y}yXlrgQ)dVQhQ__}(zfmhnTdQ){Yd`QbrP)ivaRjSd~(onpWRQx~(qh_Pq`|P)fyi[gPqP)ubiQZWt}(odPw]PyU)ezuvS}z}([jrhjzSP)T{fmRQlP)TbTtW`_P)[WS]{y{P)UTQ_RkX])zWrjplhz(^gi_VVPi)dc}YwfPr)bka}Pa{w(foyUspb|(h{vkqs]Q)[pXz^^_`)l|U]xQlR)j]annhVh(vT]|tSrg(le]fed{P){rT^`arl(`_^`zvgP({dtYlya_*|Zfco}mj)xrvWR}VW)|RR|V{^f)zgPljiQw(_YP|z^u~(tUQRlqyt(idzUrmUt'SrsdZYe}(tWuQpV^_)_w{Yo|W{(cdRazgmZ)w`dcx|~w(d{^PTjk}([Th~[TRP)Rl|RRd~S)z]}jfy{P)kR~~[Tqc(ZRWcwmP[)vq^^nmRV)pXhfxcaS)_Sggd|XT)ydj_jztS)iW^ilVuT)o_hiwkdS)vQ]_ZXTq(hk}hcRoW)}XziPXVP)yR[kkYQR)mdfdnuYP)[he|w|jU)ehmUvuYP)QUnVa|ZQ)QVV`wnmS)Wrd}vssR)owawwxVQ)tyPetkYQ)yg`RThvT)Serkdh~w(eViw`^|{(r]Pf|q`R)RfpmvWmQ)ZhRa|^PR)Zook|y{P)rju{uSmx(pbnxRWfT)_w~Xlf{p(p`g^yXSk(cPwZupVV)olrll}ZS)YkggafqP)ySieipkv(ghzx`Qx~(XVefinca)WQkyk^pa)|_PwXa|P)qWpZs[d^)|lnQX`Vp)UWom}|]X(gv[iW|xo(n^Vqtjy{(yw`flWpr(fPWvq~qV)qXtxu`pQ)uyVRxaUX)XZdusaiw)z}qtlpjR)PqlTgh[w(rxnp^ZQT)P]weYZny(afZb_~SV)tTjwUWfR)Xz_qXnhQ)|XWQw_|}(QlyfZz{P)i{}qle^d)Vjii^~ay(lncwhol|(or{zbaa~(tZaPedv}(qqewgoS~(W]nxWsd}(msneUT_~(Xicj{VlZ)xUTdZSk{(qR~RQ{eQ)n[hli[ZP)pSgsyncQ)xalnzW{|(UvirtncQ)X{kkyvrP)QyQ^SYX~(c]ichgs~(TWtoQTuP)ySjqlrsP)iukfhwc}(}bo}ydTV)i]ay`UiS)y~RgkrPP)WXSRiggP)P}Qr`qZP)jbpV{y{P)fRvYlntR)`Xnj{omr&hY[b{zm[*p^wke}{o*`^kvsgxk(bT]ihopv(zSadbYtR)]tj[Qw[c)Yy}Py}}U)kmxvqpVy&zvWagTcU(|Xbq[km~(cwn[qqQa(XXa][uR[(SqWoexuo,asYvZV_d*wg]eUqva)RiRpjep~)c|]nXqzi(^_w|tZb|(pwcyVscd(iVlmTweu']Y`kuZxn(g`Pnv]Si)foh~_xko(mXva[tws)]T`ZqXco(pp`Y{}ay([YXP_vwP)tf_b~r}T)lzr~dx{P)WwtUmUi`(Wk~aU^pk(ulSTozx_)ctfaVhQW)|lkes}eU)VxwXTeTV)shS{aqmW)ririSmdU)]e[qPYjl(|Uaju`sV)T`{{rp{o(qgag_sgS)`^WcVqZP)Yi|wpZ[V)PZed^]lQ)d|Z|pxVQ)W]RsborU)zte{w`zS)XUqvmX~R)kfQ~bXtP)jecSztqW)gQQojcxx(hR}Yr`[|(Yqqy^SlT)kxlq_RxQ)RStPTxrR)YzSh}y{P)tSfTUbrP)iWcUjds])[_z]qQky(d]RhT_cw(T~iRUqXS)g|o]ig}Q)`^^uQbrP)PkW^|k~}(z[jPjlaP)lc|mxyP])}Uzph_lU)|P}lxpSQ)^w|xXfcT)zT~wt^}T)[kS~{UTm(Qp[vRlqx(z{nh^wV~(sS^iypzz(Rys{RpcS)yib`SQ`Q)WZgP}tPT)iXyiob]W)URSmmwwR)rijvwY`}(ZveUdYtR)fcv[tzU|([PeScUuR)ZifUzyoQ)~s_pt`|P)jU{ZtQgP)estdTz{P)sp~ScXfT)qcy_SmYS)e_nxZva~(QZc[Rm[P)_}vRctdP)x[spkVaP)ZuU`SeXP)WwsnctdP)Wp]neSUS)mc_Tp}]P)wcWmWcrR)_wrwZsnP)QqUuthPQ)o{xYzZ`P)`qUrS]xP)yx][Z~zP)koScP}bP)rsltzflP)jnWw]fqP)oaabnu|P)gj_yZ~WP)XoujPmrQ)s^_ot{`Q)^UyeuwhP)euVQcawP)W}~cPbrP)mphh{y{P)X{kkU[^U){So`xRUR'desxU`he*jaYpuUfz*|z_yYQ|c(wVoT[Zyr(tcogo[jT)uaSp~]]c)vinQqxRY)fW`wRmQg'uPmPsToV(WYti|XXQ)trQs}|U[(qyghlUkZ(X{Vphfm],bv}ybY~e*iUYiSmud)Sdbe^s}[*lWTWYsea(]xp~xtVz(cgxfXevZ(nicXkU~x'rVoT[wYc(ekZcqqvg)rl`U{tsn(rentm[V})T^Ylqgdk(}vlhWRyu(Qyk{sWTS)Skcd_eyU)~xuUww{P)ggdkSSVf(YSjdfYSm(e~b}[nli(~qeumVgX)bxt}XYkV)ZZ^eWhQW)d}a|bUqX)cnuuzZ[V)jVpfleVq(xXr{ipdy(z_wjXZs{(wgYTbj`W)gm]`T~zP)}vwQm`xV)PQQknPXR)^{Xm^RUQ)hr}chYfV)bTfQmgXT)sVijnlRT)a|fmRQlP)}gmVcryX)mdS`w[_y(pW]PoTr|(w`iSnvWU)VXkSnjWR)Q^lWkr}R)|znP~y{P)|gxenPvR)rQxs~ayW(~`w^hxUn)uQycoYVw)USxp]|ys(wm{zhg_z(UtYRkhgR)j`^fnlbX)}op]`vdT)lckWr]ea(R_PXh{ln(UtPgsxQQ)[{Rwiuip(c]hs_f^p(ZsSnyP_d*vUyfqd`n)XdTWQPRY)zPeRVZfj)pVj[]}vr(ewhxvne}(pipsbecp(S|SbqZWi(c}]]vwks(oQVdZv`Z)hR~buajx(swudfchd)|YlcPWUw(h`bWiyl{(oa`jUhxQ)pUlyvuRS)SpTXQy{P)}m]|Vewt(mZ{ljuvw(ebcot``v({|~{pQXT)TwrX{caS)Vs{g{fjS)gzm]Zk]T)PUYW{RZS)T_ymsgky(^{pShVV}([fSxr{U~(lcvYtvpS)|m^|Pe{P)pjgoPxfS)urnZTbfQ)]fRzshPQ)lsXPiV_S)oQu]V]`R)nWZ]Sj]R)v^_vUTuP)T`VX}XaT)ggl_fyS}(k`Qgddj~(oZdooSQw(SqZUQbfQ)czl]yZvQ)ldRq|y{P)yla}]_p~(WiZQzSx^(ua{ekWV|*gTp^c`ee+T}k`nWi^(Tjsyhzjo(rfiRmzyU)sUeh_{sk(n~T^^a}Z)fPfxmV^u'Zxgejh[h(nwg[v]gq(XW}grR{a(]jh[qWds(rqk~l_P[*drZdj^|m)QWXr^~pm)]eUPoX[m*UhkbYevZ({jV`ocsx(QVvdwXyz'wYXypW}h(|Y_Qvkca)f_]uYmWa(eUkcerh`(pew~RWTn*eSqjafbl(gmR^zfys(|dggTrSU)xf{{gz_x(Rrjyow{P)fvb_yxcn(qhhcalPu(tVmwatjv(qx]WQv^^)fSd`|Q{T)YthdpmuV)pYYZnbPX)lp]nPj}U)ps^u{X|s(vk`kUaa~(jahy`~~y(vfq~dXWv(WrygkadT)zqrQdf}~(chhTtc_V)ioPpWe{P)akoZrvzU)pPRWhXrS)Ptj_mtnR)z|oRflTQ)`XhUURhX)]tR}nt~z(tgbt`|P~(mxQZXWt}(vipxnVwQ)wZ}Zb|qR)syyi~y{P)UscqPyj~(Ykolx^nZ(m]nwqjqU+RU[[Uj]p+qdQpZQ^Z(oQ~~U{}m(wjiQbUbV)|ZWvhqui(~uUdnZ|[)dYQeiXuo'uartny|e({ocYizSp(`]UZ[y~^(yrp`ucYr(mvXT`Pfa*pRqvYdop)hZWeaYcp)QjfZc|at*ukThgR_W(z{xgRZRx(et{kqW{u'VlQUwqrf(lmZgX|zb)hwZ[u[X^(SiVQYYf](Wwzyii^u*Xc`Xm}fj(bR|Q]~qr(XmpQ~^gU)rwo~dzkw(fXouew{P)iWuhUzql(Ycl|QT}s(yVXTPmnu(ZU]`RUh_)`aPd[r^U)wTjYX{aW)lu]PbUqX)tteYwseV)XRpW^qtr(nQq^eTY~(mvdrxpdy(m~XrhoYu(X^qdcZtT)jmS]sby~(w_fV~dwV){yxSXe{P)_VWQiQcV)ydalcy~S)klziVgvR)bVcoWhUQ)quR`TR[Y)tP^yqPiz(hxauU`w}(}qbv[nj}(zcae`Z{Q)ejbtrTzR)[apv~y{P)UzrVRpeP){|fPhmbv([g[f}VZm)xntj}a[r)Pwqsi}ct(YZ]Pkjhz(cZSUXaRS)iP~oiZ_w(hy[V|{{T)`Yj[ahUo(g~Ysn|d|(UPlpsjm|([PnQ[dRu(Sijs`km|(~tTRPova)zUdin~QY)fq~hQ[RZ)jPxYleai)iPdewVis(YiS[phR}(qqlqic~o(Q~]fYcly(wzfReazU)[oSa`[ru(znwVsg[u(}Q_Z_{Vi)Tuhdc_tx(XhYg]YZ{(`SlWfyVS)X]SsudXP)prxzZy{P)[opn{Zzz(Yg|z{qz|(Upq}Xka}(Si_mYZs{(i{Yba~bR)]stPqeQS)bse]gwkS)T~yboYtR)dqsPW}d|(~lXPcwmP)ibp_njY~(autct`r}(pqws~dXP)qh_^`tnR)YvPah[eR)VmUsX`RQ)PxxQRxrR)V^ey~U|Q)}mqsantP)a}V^b|ZQ)x[Rzq`zS)VfZZ^Wh~(RaPh~|bP)efhZj_dP)Rz{[q|ZQ)wnn{|qlQ)^dRq|y{P)aWlpz}p}(qSxz[uQS(W{xRqncs+xy^P_[i[,kZkxdu}x'rcyqqcPg(WdeZ_xnZ)f|eVi[]W(fxX[tUad)sdXiYdn`'qRyR~Two(tXc{k~pp(zXSuR]{{'Xg^x~|qp(dPbPwQ}l*cx^druZw)mX`Zq~w{)rTuneYoa+[agTPQzt'~uS|wVpr(`cwQbkmd'_i~ytftb(PvuSXUuh)RnlQmq~~'kU{iPou|'_iWdPYq`+eb[yo{}^(ZbXR[|]j(yveTwgV[){mSS^^f|(vrpgsv{P)wPyuifuh(ggosmpQr(y}fSr`Ut(mnaPkWol(|byavWnW)]jlvSmlZ)~j~rpYU^)gbWlrQaY)mn~Qr}xo(nglYZ}i~(Yi`XgR~w(j]RqZRtu(P`mglUh|(x]kQcTvX)S]wwzkxW)PtVr[{eQ)RcaWipYY)uP_xU}jU)|rc_geXP)syvztWaR)bqio`Yl_)Yul]Xiay(~_U`PYe}(tVvs|ik}(mc^TnmaR)rc}VyZQT)Pmo[Qz{P)nQdV^vkQ)WYeR~YaV)z`p`UsZp(br_x~Rul(gt|nalmc)ct|gvWgZ)YzPhgsp|(`eUwQY[T)Zn_xnx`z(a^^gTyv`)lmVpd}d|(Se~hfjjY)`rYujuPh)vmfXrWTS)]zUVWPYv(Unp|~mlz(w]]Z_hwz(~Yps}yPU({[]Qwjud)|[lrsY~T)VguhZ{pm)`vZkwknU)qe{PR`tx(oTjnf`pQ)lSWSdf[u(Zc]~zXQn(sfXTabzU)Wfko^b]W)`bwzl]W|([[Pb}iV[)bgpkjz{P)gc{ZQeaU)SxzjgwkS)r{sXZkuR)_sjcRu]S)]g~Rd[VV)uuQPus_}(`]va|qz|(aP[R`qs}([aQWYtUT)RXS~txVQ)uwxQRxrR)iyQxvssR)gW`kx`pQ)pWwmctnR)oomvs]PP)gas__^nP)hbp_njY~(TZyvnQs~(t`y[c[}P)eZTrzn{~(UznSW]z|(lTrszaYR)fSiZQYcQ)Rn^SzncQ)`Pl[ZPR[)zwi~t`YP)jeiSzy{P)w]yngm{|(sgVuVePg(aU]SblTl*gaPcyx~{*ud`ensk['^Vl{VsQS(zSk^fYx`)mmqxfTqp(ZpocVZmk)fuZl}Vfi't~{X^lQb)^zk~wZ]W(VfwVY]cv&Rgqir^Qv(jUneeep~)_ippV]fj)bdd[ahai)fQTa_umY-yQZ{gVYV'|^_y`~_m(PW|sQb^[&l{WoS{]j(gsPiZuyr)gjve~`f|(Ti]s|[ST*kiX[d~[v*_VZUgkSi(XkVwchtb(RwxT`W^c)mh^tko~~'ayvPRw{P)]`vlW_kk(qT`bVkss(fUq_mQaw(yQ^niQVu(o}[wo^~g(|o{eR}|])|smjXTw_)l}`spb}Z)Zlnx]z[q(Thpzhn{~(`Zi]`Tow(scsvzXiw(t}}YRtf|(vcqTVpRx(WxgkZXYU)bWijmz^R)WSj[bryX)rieQogcV)ThPUqntP)}l^YaliU)`qnpx[z_)P[hxaSTz({nZvn}u}(}vf_Qmt}({w^pnevP)ru|~zf^T)Uua]Tz{P)eriSW{{R)uva}{TXZ)~^T~a[wd(eh{Wknwb(Sv~`VZVZ,wbtQfY[_+tiVRmTs[(]v~]XW[R)pXlPQuWy'RURzsQpo)hnzd|UcU(vs}oh{ln(ni|iPnu])_toa~PvR)[lX}rn~p(ytZqbZfv(r|hPT~Xv(^nob|rzd'cicV`hm],]uVVrykx)Uiba[aP[*ji^k[vgW)usofVZco(bST_ePz{(bk`liuko(cfq[bXcy'y`bdY_xn(kpl[byc[*rioacVhd'Sk{kneuh(pVS^_{{P)yqTTfjh])|l_ibqmW)olUs[~`U)rtg|rm_U)czZxoxiX)xnTZf_Sb(XfZV]_pk(n^o{{lfp(QjrsmuvY)YiSpTwfQ)e[RsborU)jpyUc^vU)}gww_]xP)hyb^sZ[V)WSfqVVr~(kPv|bS`U)Zc{{rp{o(qQkiT^hw(WpVmmPx~(gx[hkz^R)qrYs~iVy(`^xcqphU)p}uzynVR)hsWjW{XR)ReXVrpjR)^gjpyme{(a~x^|y{P)[~jij_WQ)PRbVgg}Q)|q_Wbvy|(hTiYewo|(s_}kcUfb)[b}fRes])f{S^SU~{(XS}TlpSQ)ThS}]ePz(z{sxVk]T)z}R]hf]{(YQtguk~}(qvcrsS]R)o{QowcVQ)uzcQ{v[~(^pxvq{x~(lRsrUkw~(edhbYrrw(kxWuivrb)f`deha]U)k|^wXkZW)[Pir{yoQ)fXgumoS~(m[kxlQgP)`lzzUkT~(rcmVquQz(bfUdm|P~(fi_T^b]W)S_Xgrzpw(~b|dkY`}(dgwwSz{P)zjpejrZR)qfUXu`pQ)bQnjljdQ){lrtljdQ)xywkW`uQ)mhqd{sk|([sPQ{Wo}(nhairTY~(SY_[Up{Q)y~xfSm~P)o{uQxvfQ)UvrZr]gQ)memlTe{P)aVvg}iiQ)eP^TPjuP)pk{rkjdQ)wXrvpbV~(RWyY~a~~(ndhcnevP)qxT|kVTQ)`qq]Z~WP)p}Wt^feQ)ZwP]yZSQ)vsQ_yZSQ)mnpZ^RUQ)fup|dtdP)iWnt{y{P)piVzSmYS)^Qae}i~^)Urj]|{`[(]QvpRRYW(txnfVb_Z,abmS]vs~*iSoTqy[[(ztgc^ipP)stkqVwW{'_R_bs`Py)ruRg`WoV(xkWmtfln(ef^wenSe)ys_xtymT)`t}qdqzi(hatj_|vr(`muYlUis(c|TUbWYV'x|fg|fia,{yaURR^w)f`SeUdSe*u_d[Ys~Z)uxwdiidk(mxbpu^~z(s[ackqsn(^`^bTdnq'W[nfr|Yc(onh~PlyW*|v_a}qxx'[PpPZQRj(~^e^p{{P)jnSye}__)mhZecUqX)rjjSTmWV)PrTQ`cdV)]Q]Zqp|Y)Ynu_ZUkn(wyawmZSm(g[poTk]r(WouQRYP[)wo_fd{eQ)sq}chYfV)XXUk^~vV)qQ`]zY^Q)qpWZo`xV)WQy|Xu_P)ukhhXb`x(_bwjXZs{(]laPnYWx(x}`Ym^iP)Vc^Q[Qn|(]Pb_}X}{(su|smgoU)QXUfZv_R)~nnW|ycR)t^ljq]}R)V|UViRp{(oube}y{P)ZZzzdP}~({xStug_z(qxhfjzZa)g`|iq}Pc)vktTfjjn'paQgW`yW(X~nRaq]a)P]h^yyQQ)a|Xqy~sg)oVel]}Uo(ZrlyZw[c)fWqQUmbX)dioYR|pw(xs[ylz`~(glW`picZ)spXR`YkV)wdoaPW]V)n_ijorZw)cr^|Xpyk'uju_k|xo(~rlizh{c(_miU_yl{(^[^}RmsY)n}kdkvRS)w}hVhe_X)a|nZplxk)axtnpy]^)yw}}T]Wi(goYsx`sh)PnfqRw`Z)Pb[SXy{P)TosvnVXz(wsW|mYl|(Rg_Waip}(S|ma|ik}(]jhqkrR|(XZ_`vhcX)Tlkxu}QY)dbyvjSvV)vl{__yl{(mvklXfqP)Rxpd`nj}(fPqWlbc}(osmsWntP)owmvv{b}(^WbVzUYQ)rdQT_|XT)RUvkUxrR)dfv|Yk]T)^]otdRUQ)QVgprWaR)hfb}k_nR)[n{lThz}(n|mpyZ`P)QboRfd^P)pSxjw~RP)zXsTzYtR)Zvl}zy{P)SuaUvk|Q)_Se{}SgT)W]YZ`dRu(nwUbXVgv(hWWherlZ*sv|lT]aV)VsQk]YbQ(xxo|V`|P)votgeb`s']|k]yST_)b_hf[Srg(nkpg|fjq(t~|_xkfR)SjVXnY^Q)ppUpg^fz(mv~^n~T|([Refnyg{(bgsXky_c(S]jgQza]*_]ee[^f})`nUWgTvh)kZ_RyZ^S)uozWh}~w(d~WjUay|(sgYSk{W{(wlzlgcxg(UgiW}Xe}(|wQ_`Ss]*[u~kZpko'x`SVtmkr(etVyjz{P)Y__x`XdW)xZQtlVuT)pzpvpQeS)m`_bxWTS)uhsbpmkT)i]]e]cfS)}wXbvnP[)sTqWzXco(bzmThz~U)ldja^{eQ)jUV`wnmS)oWYegd~S)Yro]SzXP)^YxTx|jU)zltbenQP)kra`z|ST)waziPXVP)Qi}wgyYt(oiPgehi~(^trYfPqP){eupkYjP)Z}ZYgSxS)iVTcpmmQ)YiUVYWrQ)jtmz`qqQ)efYQzeWy(ticP|y{P)Wu][T]lQ)dhheh}ZS)dZw[jcxx(XYk{Qfuy(XbasucVv)}dWcmYfT)|skvTt^b(Un[Tb`|P)jzlVbxvX(so`RfbgY)Z^tm{fXp(Q^mYVpkv(h}Wl`o{Q)jfxactWQ)wzoX~Zb|(eZi|sne}(UxcUkhR}(vzjbcP`m(qps[`P^w)cXyw^`[n)ue[{Z~u`)s^ZxXWfR)PlTe}utz(fxT`b_|}(YlUVxiw|(TZewVj]p(lTjoST_~(mgx}]_iw)wRgb`ebV(iP^kYh[w([jxo`z{P)|[]wT{VU)QT}qpQeS)ZtkPspjR)k_bUV]`R)_lyUsp^S)`QxSflkR)ValVYvgW)]U~y~wWu(PSlV{^ZT)uafmys]Q)}qwVukpR)`dSo_f{R)wuTkYpeP)kQPz|l|S)jirupVaP)rgehaX~R)rnzawxcP)zdm_df_x(VfRzarPP)qlaR^ntP)k^YTqTpP)dRkbs{vR)}r}r`^bQ)bj]~^feQ)UvtsePeQ)|xeXbS^X)~upz{y{P)di[zhgZQ)wr}gzyoQ)Q]kwYx^}(bwjYkx{}(bv[vkVfd){QQZ~ZeP)V]l|yRg](yqllYtWQ)Pet[|Wej(w|_nskWT)ZwRtW[|w(imXWhSf{(ds|PtzqP)ubul[vwP)[UUbtT|~(~^cXaaTP)Y]yXy^u~(h_wrVSyw(xWqgvVYe)SRRiWU|a)yVl[YPkW)aUsXaU_Q)q]iVs}u}(vfkgfzSP)SScWTT_~(_a_j~^yx(||cn}qz|(iylV`oyT)QgTif}|i(oroynme{(UmQ^Tz{P)qxi^WsxR)Rmint{SR)aP^{{yoQ){mcv~iiQ)sc__Tx~Q)oznu{f`Q){PYa]fcT)RP{kjmYq(ZthlQmfR)TzZX`RUQ)[ictyRsQ)tmTUlVwQ)|uaUuTpP)R_maYv_R)wvP^UQlP)n^hwvvYR)acUqT}n~(n}sm^qZP)tk]o~oeP)TtThomyP)Yr]ckVaP)uy^{vcyQ)drdgxcVQ)jkdwctWQ)}Xd`qxVQ)WmUWcakQ)Qykp{y{P)VnrajrgQ)nthVYv_R)n{rzSd}z(tpUZx[W|(tW`Ujwyt)ZVegS_PP)]ZS|t^{l'hZRiTwaQ)wd_dx}aV(RQ`^WRQW)R~~ky^xp(_hkklbgw(TkZy`whP)x[VrdXtP)Pa^|wsR~([QhVfz`~(ecy_{lt}(teouw|qp({^ViPp^v)ngntXbVp)^QXehoe^)WiadhSnQ)amtYyb{{(yptXje`~(dcymfzx|(Tbpc_~lr(ntQUQ}Yz(S^YPkkbX){aQfVweU(tdb^s{fw(bkSP[z{P)]ZSdmmkT)gYj[iSUS)nlcw[v_R)eQV_|fSR)zc]wPb|R)kZVjoupQ)sxf]`agW)yUncghVd(sxP~tWwS)sid{P_]Q)hthb_qeR)VZx{qxmR)}uxQYpeP)U~^XwfjS)m{V`xh]P)WcsltcaS)YSfpYbh}(`nrugVm~(bSTh`rPP)~[l]cawP)hVPo`Uw~(}e~pXcrR)yXRfZk_Q)YvRY`^bQ)bSbX{f`Q)RVewynVR)`h[o{y{P)vdgifaRS)xw|aix^b)V]Ywunr{'p^lterQo'yaQVhiZa*bc`~mrPs)n]z~uRos(nteRUeb`)eTZVjzek(mRUrjjq{)WwwzPk[h(jr{c{wTf)_{hmZkhT*rqSRn~}U)v^W`escd(tSff]dcp(x]~qua~o(vaUldc^[&ZmytVcSe*Ve]QP~u`)d|b]rrl}*p[gTl_~])mzvjbhbl(y|gtpwiX)yolmwmh`(hUloo}gi'[h`qunca)lgooxkzh)zgo`_Wpp(qUsn~Xqp)^_t|s{{P)[_P}p~a^)V]XqobPX)f^uhre~U)wh}[jwPX)tkV}RWS])Uz}Z_Uqv(jiqyalPu(vTnbPQYx(u_|y^pRZ)xet{Z}UQ)zjoZrvzU)iit|YpyT)VPTnPPtS)]fT_ff}~(dW}Qw|`S)lp`]vmc~(eahy`~~y(slignpn{(YnPkdhsQ)xk]UPdq{(v[QxPdRu(ppvVt_sT)xjpZwvYR)YejwTx~Q)dSl^]foS)lSm|hg]}(cmv]Uz{P)Zf}[fzl}(X^utP|}m(npqW^iPZ*ntbhdU|h*uU]y`epj'Pp|kQ]nZ(QhiQYkc_)~e}fs}Sp(RzqZhech)ZVV[ueTQ(`ugXhwzk)m^lTYrui(_^o^b~iw'ZkmnkUcz(Xd^xkyUp)eqr_Zr}b)aPxzWldc)R_SgcU~R,fZty~`ff'_khdbWmo(_Vps|^jy&WtP^k}qr(Rz_YQtbg)WrhX]|kw(lvatqpct)UW]QSvPo*llZzbt|n(^xpu[srf(gnw`]Spb)^gqY_ZX^(kVS^{w{P){^_|YQ^r(VVzueoWx(WkcSfobz(]QRUkYWx(m|RY|sqs(dYPfY{R[)yaS}upz])Xi|tjodY)vprzr^{u(Wx]{yzqP)hfrc`sfz(maxVadl{(vRmz{Sw|(QmPqRc~Q)QnuRk|]}(pcg^w|lR)wteq~SeW)mxs}RVnU)pqg_nnQP)Y|X]pckU)xpl{Uyx])e[hqjps{(Q{PR|Ri~(htcsa|s~(XwqejS||(kWtTiSxS)rgiRYz{P)hmihgShv(s^hyaisU)gvlvQZlk(xm~W`^oc(ra{PyaPX)}Wfr]RST)plQWqbmP)VhZxT{[s(PU^mWaf~(PS]cU`}f)vqRsS`]g){nbi`a|P)sqpmfqxb)ubkQmtgz)Vc~it{jy'T_dugaXj(w_unQbez(amwq~P}m(g{cPyXuX)~yjQxk|Q)^PS^oZpZ)[ZSqmhUV*]|TgnWTS)oepiaSXt(dwvaviUU)j[Qvwxbw(PPtY{s{W)lgPzyiPS)SfvbZqqQ)Sh]f`V[}(dsUc`z{P)obVil~Yk(~yq`tZzz(mcUYtTY~(fmzkxWmQ)^xhtzf`Q)UbeQ}qxP)|[xSYsbQ)~VuPbizP)cUxfUski([]hj~dl{(VoysxXmS)VRSv~igT)Xbfrq}gR)SaWZwpl~(p{TradhR)Qh[jjg}Q)ltrdqYjP)Qx~XWsbQ)z}WckbwR)WRrs[kiS)RplgnrgQ)bzeq|SV[)]rWeRl~}(~QgqdXtP)Qf|jb|ZQ)YZjVP}UQ)oqni|y{P)kadqytxy)ZhRmezTZ)Z`RpR^wh(lSfrWTU`(Zf{sYoRZ)}eUvzfQU)l[n__W[P)[`ReWWRr(jcqt|[s}(k|U_r|Wo)PfPTu~gh)s`Y|j_iP)k`sqet]e)QahbslbX)PSQ[Pzeu'QYdQqYWi(fsnXkbly(ri{`v{]j(oibp}r~Z)vPvwZWfR){Pho^_~])xgkm]SYu*QqT{n]]~(~v[saVns(jetvh`]U)nRryxbbu(sUrcypYY)yWegbSxS)Px{b[U_Q)zoPsV^u|(vf`sfz{P)mac{TYpj)Xr]QdjQy(xQtX^nv|([ZunjzSP)uzWeyRi~(ggSTRmh~({}je[va~(zce~Tpq~(}a~avxrf)yr_UWyq{({`^R|l~P)jyZam}sQ)_c]oioQR){cpVYe}|(wn]URsUR)_~enmjdQ)QcqP^~d~(qwnTUhbP)yubUuZvQ)~tjkUecR)WTVyrmc~(u`YjpfYZ)XqWesjpP)oXd`nuYP)ves|jrsP)fa_QoYjP)aZ^s{y{P)_}fs]R~[)aPsTzid|(ipQnuYPq)^TRTalb{)heizYTZq(lxPl}iVy(Qswpi{vR)t|cUnzP_)`ViufSZU)Rsbrq^cy(xraeUfni(in[h{XQR)eXSZ|~ri(XdgnTfbV(S^VwXx`T*rTYqz]_m)j{xpZrwY)ocxQvobp)}ThRstzo(xqjg_ay|(]Vkw}}im(mm^xqji}'PVYthoyr(f|q[}pu])pbX^jYxy(TTvetQgd)frqqVivt(~Z_tbTmz(siZPpYQR)PtwVrmfT)vhRq{x{P)vecdgXSk(doegXcne(TR}~PpkX)n|_ki[oT)SkveQVzT)]xoX^nfT)hPQa_RjU)SjdWzZQT)XtziT|~u(vVZre[S^(j~oqZrVX)qnSsorXU)dhne^vwP)ccTqwUnU)V_S]iizP)hg}d[ZXQ)UzxyQpVT)gefngP{R)Snvb^{XR)afP|k}PQ)TqxxkQoU)S{fbQiay(XtoncXv|(_e`{~XmS)x]dYspvQ)W_weljWR)pwXP}y{P)oXk|XfXR)[wc{xfzS*STreg^mP(bxsoPbes'qpc{ZSXl)h~m`rme^)VYblVZU{(oTiXXua|(Xydoq^yv(TSykZluT)^rojXSP_)on{boSu}(lzfgRRqf)shVnWYq|(UjT}z|Uy'fZwkr`cZ([^]kZytq(Yfkay]VQ(psfr^ZWn)RWh_PPfW)_bv^cU[q)VgyWqTr|(`ZVtd`Zu)oaavZ|py(YZwhnUS])Ubk{zg]X(udUQl~da)Ts_ReUj[)XhYRfWvz(yge^fiR}(bl{cP|{P)Sic|mY^Q)Y}XT_~f{(s[famopv(fSR|cXj}(hi^X^inQ)YP]kT]UP)`joadtWQ)g|xb_y^P)q_~wxRsQ)hRu[aqqQ)`zhd~Scv(QZSZgTr|(^gdW~~uP)Q~gkZv_R)mzhitT|~(V^oqXcrR)R|{pmSWP)TVdhfg}Q)r}|plrPP)ni[Rzq^U)Y^enmlTQ)hlTZ}UWT)esW]tSzP)YQlQP}d|(ldqdhgZQ)Sq}q|^]Q)rwq|{y{P)jgWkkRfy(wdixb~T_)ofYoUfl`)rc__q`dd)Xemmoevl(^RXTsWPw(vzvtPtxT)`qwYtTYa)_Qt}yiSX)WcP_cvVu'pwY]d_my(Yxv|TYYW)quPod{pf(mqaQnvnV)xTzcj]xn(y[XyRxks(ynd^ebzU)pZ`zfvyr)ib|sjhdk(psb}gutz(]_sT[gbl([lUzv]]~(VUer}bU`*bl[y[wdR)kQ]wk]tV)kp`yoeR[)ov|n^gct(Xk`XjTow(S]r{}tgU)Sr]rgwdV)tq]Zvx{P)dyYtYzZk(xPev]fmt(RietgPs|(~bbVT_sR)y{V^{^qU){eg_znmS)xTmfVpVT)YeSfX`]S)gVUZ[|ln(|Wzqbe|v([rcemn{~(qvirSQ_Z)mZqUUnmQ)^_YguR{V)gxmutVm~(Rs`~aawP)io^T~lYS)tV^cWp{Q)[p|^eU_Q)jQQfmuYP)^~WkY^`T)~usjrdnx(iqWh`t|}(WhnokjpP)pvzjmbTR)Pb^dnupQ)`lPm|y{P)Rag^rvX^)eo~Quzmo*]qd~Wjxb(uti|c_kY(Qiz_grua)y~_}`ydX)kjr}Tl[}(mwuVolXz(nz|nr]pz(mVlx|vUs*xT_igxX^){tldPej~(vdTpfPxa)wtV]enol(W~sjZWhf'jswi]vqh(vP^gzoYw(sx{etowb(hk{wotRc)Sxm_xhqT)vnk]`eQe)lvkdq|Qu(QnXXmwPt(|WbaWosy(xqwT`]^W)Xivvsqzi(Sw_h}TQ[)rSoQn^XW)cjWylo`}(gbZ`zXj}(Tg{xU{{P)`noaXtQZ)rjZ|jlZw(krhrWfs|(sXcQfdj~(STfbYvwP)pPu`omVP)dPsnXsnP)]_pTfd^P)Syfyr|f[)}Q`QWjeW)faWpacse(xs}pre`~(Zk}V{cVQ)_hPuyvrP)g^qjoevP)jTrnhg}Q)ti_rrmVP)e]huWk_Q)b[a`xvrP)meX~QQjS)|[h{rbmP)|jUQoetS)zzTsxxVQ)fhxk]iWP)ooT]shPQ){]T~shPQ)qQPx{y{P)dPYe~]_{(]wWhyuvm)yg~bzVwe)_hcPs``j)Tbl^dQpf(YT^xqWRt(m]ffys`V)|lRZwe`a)]si}kZkZ)w[^cuom`(U~dT]b{{(R~{l|qyX){VjZYi^c(b`r`WlsW){at|UUwY(WcfoT{Qs(Xdr}xRtW)k{YrfSv{)q|wx{|yd(qwqWeb}x(zxSZtqTf(uVrXy{^T)ndj_{r]V*s[d~n}`Q)xRfXh[~V)[f_dYt_b)miVan^gq(xhlmgzwt(fZsaPTeW)Umm_Wn_W)hnVj`x{P)jVfjkiUq(bdfrXstv(^uS}}tk~(YUXbqSxS)xxuyZvsV)h}gg_fcT)d_oqa^SU)kRrVSm|S)yisscbWs(_eSok^u~(ptmbhydv(ds^}q`c^)|upiyqZR)[iSlU~jW)sZp[`TRP)mglhuWyP)V{^kWvuS)ktpjafXR)jvWnte^R)RRhhnuYP)[VyTS~`U)Q]Whlyby(UccuTWh~(``i^}tuQ)k{v`Z~bR)Xgmwj_zQ)|pjS}y{P)XSdjeQ}Q)Xcvw]WPu(Uqtkx]^b(}li[W`k[(^`Pl~q_{(~Vhwphi~(`QXRf}gR)x_WV^lvP*auqqvapS)e{z|izjo(ZUpZZxUx(UQQahheg)UZVemYco(hymSU|fw(tmywr^Si)T}YSaw`Z){adSQZru(WQVbo_f|(u`{Wo_~z(PicVh_|}(g]UtfxiX)tfs]yUns(VdYacudR)`l^a~n}S*qjjqy_Sk)tt~v}z{](WS{}u{dz(Tr`]y]u|(w~p]pnTS)|TS`u{gb)Y[Sbjy{P)ex`{Prrw(wvuzYvXy(udzjVhYz(vY|beYl|(yd~otykW)efTst{jS)fQmiqY~T)xfuP_R`S)cSoSuutz(pjvkd[P}(tbY}{U[}(^oQUi{gl(jXv[uZx}(YVdW}e]^)bh|ytUV{({`p_WZ{Q)esfTkV_S)SrXevssR)|cRopuzS)T}aji_zQ)mhVztkzT)k_yZPUf}(e{Yuxn{~(xhvRw`[|({u^bvcmR)jp^|{fSR)sq_j|y{P){vbeQl~}(ySs~]ZW])^Qqvg[av({wgdpyr](p_e{`p`X(_}m[durl(|^|xSlS])~ivkwRql(nPpoze`c)d`efg~zP)}YYy]bi^*U^zidaV|(c`[z[n{u'PTlnlZrW)Pj`Qtxjk(uTYrntox(TWxVolYS)yV`qn[oo*U}^Zd~aV(T`ptniZs(UcvYn_eQ(Yaag|vxX)Sfpez[p])Wee_UPdZ)TWe_gtnw)bh|`~j}W)|Rrwh^qs(l|y|[[}l(_PnrTk[b)sVcYkkSx(Xrzany{P)jqrXq}Tz(qZsy}iw|(yk|sUhbP)UT}{izhT)]Pyvisw^)tk[lSQjS)brir~UdS)rcY[TeVS)cU{}n|_z(]ibxjTpP)VtdXVQn|([bS[~glR)|zwnVoWZ)wVjcSoi[)xPrwxVc|(QmfheSzP)ezpgdwTR)~VprmrsP)xsau]Y_u(_qW~ydoQ)wyT{RviT)vzT`u}k{(vfimblaP)fsVdizvP)yWpZWs`T)pXtbTx[Q)ynZT}y{P)yh}|zjw~(W^w_ehtb(gpwrracg*e[dqRQ|W+Z{[lhevV(tbYpm[Ri(b|spm[^U)picSWdhR)vxgUpZrY){u`|Tebt'PVtrjdab(y`uvPhXa(f]wkwTjR(QXt}s~lr(S]mo_kfW*Prn~bnxk)uwRaenwc)kXkcqZq`+pPRtugrS(U{UYgYny(bgU^Xltc'XR[wosyg(znfWo_Re)Tjypaj^v(nnTvbQS`){^[Uumxc*ubn}i^vu(viacibbu(pVnc~nhS)dblvXz{](ihXPrw{P)]nwTuudp(WQZpjbPv(PXa{R]rw(btnr~gvr(qSl|rTTa)ZliRd|yW){cpi_fwX)zZ|azvnV)keh`vWnu(][V}cuf~(ZrQamobz(v^bstT`u({Zsq{tqu(gTqpml|o(sh||lanV)qXij]{eQ)n`fXborU)t^Wl~ymT)rxY]{`lW)]tqxiwwR)vynkwf~W)igoZrol|(c}Z_Qb[~(dwwm|qn}(YvWjn~ZU)V]hy~a|R)`j`]Qz{P)n]^YmggP)Zez}Zez[)oP{^gyTa(ltyVsn{[(cmS]onho(x|YkZ`}t(zxZX}V|S)|arxg~R`)PUjeVPVU)y[gq}qQV)ql{~nZjd)wSkluwuq(R[UYTgVb(Zt|uXy~S)voljrvko(uh~ac`jx(XsZaRf[u(yfu^WXST*hbywzrsn(QVXdziw|(SZvYVph`(Vgusda]U)tVy}_]tV)^]ePc`Sk)l]whbus[*wSkluwuq(lZZzl[tV)hadUqdl{(QRUebwRU)pj[cxeuf(|_WjTz{P)R_qa_Rn~(ZU`Pvsu~(_Romus]Q)|abSTQ^T)|cprjP]^)`VVmnu|P)bn~[usu~(TneTsTpP)f_{h{`f~(Phledd^P)`n[x~|n~(UaWT{ye~(k{xluccP)wr[mfoul)a`V[[ly}(tor`^fqP)dm[x~|n~(`rftl}]P)hwkSS]UP)dWs^ukYQ)P_x~P}z}(exWhxZl~(c`wa}iuP)yXPpUpeP)v~wYjSlT)wP{`}UfP)cmok|y{P)[SWb{X{~(ZY`jP`~z(hR|Rhu[|(sau[cliq(g[qi`Pjo(]`eV`_~z(lcakZ{hV)Qdtb]~Ws)gSgZXcsZ)ky{c`zy`(_ntdgy{P)jZgtm|Ws)fa_jS~he(~jXy{xZz(qa|nv{]`)z{_s}VgX)~jQ|b_zQ)oy^iuyaU)PXP}ghbn(qUcq`gwx(mb[jo^}T)U~dz{iqt(_Un[~zje)]sUS_|Zt)S}f^ey{P)Pmb~Vbwp(awlRZx^l(gbRhjjqt(}ezdnUqX)l_^ixzZt)mXZzsx{P)oomkum_s(ieP]rhVw(VzwSSx`z(k`nd}[n}(pfdVz}vV)x_jeqerV)|V]YY]rY)jeqpfl]V){n^Rlfwv(cYRpgel}(z|]fxsaz(owboft`t(Xy{nmapS)clizSz{P)nVai`s_{(|pqplpjR)~ol}~PhV)^g[yafcT)Q[RfsSnQ)moeijbwR)`oPpfYzZ)_[]]Q`r{(QYi}k}i~(qird[c^}(uuZT]^UR)RzZyWh`S)~wdi}y{P)zxwjfW~P)Wq{SU}Ue)XPW}v`SR(lZQny|eP(n|t{uUTo(T`a}ziqt(bQnh_`lW)X_wf_drT)}YWQ`yWY)mht|Y_lx)tz_PTci^*lWfaaxWe)i{iip}mb*wympak^])VydakSdY(zx_tmfgn({vyzt`fo(sz[u^jeu(fi{eg`Ro(rymeVfuy(`k}Wu``v(b_gmqjzd)btkQ|_qs(Uv_XdXuX)^d{`itnw)`|cjun`Y)fe_ss[p])Yqsme}~w(P~hlTYq])Xc`Zsuev(u{VZ]{{P)VY~WailT)nVP_~UdS)bP{TbUiS){PWP{~ZU)nQsag]`R)_rihcaa~({|[hQjw|(cwbTw~_~(t}|wu]ZR)VTwUkrsP)szpgdwTR)xabtUpcS)Y|adhqs}(dp~_toi[)TQo}hXbZ)iXgZUlYQ)}rdXVQn|(c^mwZZ}}(vpofPesz(RcngmUYQ)WecXi[i{(~Xjbavm}(}~X^[U_Q)ldvb`^bQ)]WqitxmR)Us|lZkw~(Vo[m~y{P)wgrb^UT~(VtV`d]Ri(|Zy}Wmrl*bs]R_|QP+XdUmuVTu'vsYcsftb(tTx|[~~^)ee_rfhXa(wnU~lwfg)crw|QxcZ(QimUy^ho)m[~QqdhR)wudxn}jU){om}Tzg{(WVvr[uws)su[hdehd)WSYif~Vi)gu^ZX~[v*tQ~pednq'xcSYki]p(T_SVj}gi'ta}P~abu(epjmvdR[)|hPh[{{](u~iinxuq(oYe`fjXU+~kvYmcvl(arpyQuyg(`jvncYXc)pqdyvh^v(VosQ[x{P)cQv|oSxq(jwVig_Qx(elqVs`^y(d~Tn_l]t({haqhVUY)sqa]|RVY)vihw_cxZ)nvjvws{W)[rVVhPfu(lb_zUtdP)n[d[gUV{(WS^Qr`h{(egjXn{z{(pQsffX{a)ogiQZsl^(WwZ|xrZR)eywS[UgV)mdWnTbdT)f{Yuxgi|(Pxo[qisS)]hfky[Y[)TSW`x|_z(irgi_id~(yPh]`Uw~(vmd}QvuS)QwgmlV_S)S_`fSz{P)qywYmjWR)oPsUjZrW)jSy~htum(}zyVjk~l(UdZ]R_}^*flQ}^_eT)l`~c~bVW(aYWmijw~(vw~zP}S|'Ypd]|Qvf)YteTtfni(wTu_uxwr(reZPfYYY)PrptTsxR)]VUqlcdt(Q[VZTPRy(TYhl~Z_y(oTehP}|U(u|sgPxlc*yl~PdmRw)U_Uf[n{p)pfT}rp[V)zxeQUjvt(nQpwXVc|(rzfb}Wxy(]oZb|Pca(V[gv_qyr(jPo`zV`S*ko|maxqV(wlkopSSt(p{ttxz{P)XQ^}vfrX)lkrg_RjU)xP_hspQT)zbY{hd~S)a^_SbUsU)[_vmQj]R)wpVtSdne(f`~ZQhvr(cfcXaivV)`n[rXYcQ)nyxyQpVT)cmc~{RqT)^UezlPqP)rThxwUnU)^]WyRglP)qg~gbryX)_~mqZrVX)SfeQRicv(Rldxc}]P)_sWxSrW|(xvocl]ZR)byazkSxS)jwjrshsQ)zmr~~|xQ)c`^ZhoQR)VxXhwVqx(huv{|y{P)Q{xVzWaR)VVirPme^)[vupjmRa(aZSmszUY(oXkePckp*bhaWVgzS*bofzgxTT)ZePY[Ru}([j[iuRhT)gfzb|WQs)]k[xguxr(k^YgQua|(esjWR^}h)W|o~iTxU)r|tPkPni(elaq~aus(vli[`j}u(l|lYRgyl'Xz}drQzx*b}S_zU[}(kwfo}y]Q*esV_PVj[)]nb]rvdp(m]raXhR}(d~b}olut(QQxP^YxV(`QVRhln[(ivw}{Tr|(o_wdjl`m)sRp]l{py(aklq_{{P){S[Z|q`R)wjZwePqP)^pYmQbrP)kUoZV{eQ)vv|on]}R)W|`f]ZyT)RgW|tubU)zoa]pQZQ)v^dnhPeQ)r[Ynyc{}(so|rZqqQ)}c[y]`w}(xyomPuRQ)pY}Uo}i~(`We^dwmP)SffnsXZ^)WSaPypfZ)S~gt}cVQ)a`zrvkr~(nnnw~e~s(dWjq{dg{(z|sc}Wo}(rZun^[}P)ilb^dtdP)mg]sXk_Q)xRl}upjR)T_hZ|y{P)^fY[S}xQ)Sqj~jlxY)}iecUbml(X[ulVo`l(aghse}Vf(t|vpXusr(haaYawiV)P[zV}joy(vj[xYVkR)enwo^u`j)oUWxm_my(xvYUxpop(eX[Pmbv[)u}maSc|T)[]VPlYco(mq}}rVUw(eZeaQ_tx(mRPUsmSi(x_ee{yYc(x`~|ST_~(Sp]bUmca)[flQtpYY)XmVq^hct(iPgud{dz(pPkcn[tV)g~pX^evl(yX^zp`U`*bXq|WhlR)UlmwXxxx(wmcS{Pe~(WcUr{z{P)~Z~my^eV)ymtVVpVT)t~eUSmYS)dZr~}yVS)Ppa^[{oS)kj^jizSP)klwZkfmt(RVtd^^~x(Tb^yddrT)WzkSQz{P)_o^T~lYS)eZom{R}S)[^`WUjRP)_}|~qR{V)a{f[~WmQ)wxZZm[i{(Vhcemn{~(ydwdyrY{(oi~mw]z~(dRpQu]i}(wfsfzTa`)}]Wq]}xQ)h{|nhrgQ)pSj_vWmQ)fgUa{RsQ)bZaRrYl|(jryi~y{P)aorQ_Z{Q)~rb}{xdX)TjYR{kTm(zcyY^R|i(hsiYSPvY*k]svezmo*qTf~oawd)R`dQ~cj~([fsivo{a)}sf`mymf)xQzQX}os(kpzYglXz(etPx}l`^)hnfRR{oS)~Sn[syrr(Ptp{T[kx(ce`rjwly({vqSuswV(a{x~XV|X*wWbakRes(}wphvnPo)rpgZ}^XW)xnd_vpwu(zholRXj}(djUd}fky(wdUmZyie(Ya}Xd~w])juagu}Qu(_juUYhbP)sppnznsy(xaTivz{P)rm]n^yhR)XXQ^pQZQ)PmyvQuRQ)ouxuzf`Q)WWmi`ibR)QoYakYU^)^SSmaXnY)WtRaYsnP)wlt`_RxQ)xl{_wsu~(tRkqUWrQ)pcby{v~~(Qbfz`^nP)}VtV~|UQ)YuYP~UfP)Spfruhu}(YQrsgbUl)`Vo]p_iR)k}Tw~Qn~(XuUaUee~(qV^p[ip}(kotiZ{}~(~vpWadQQ){p^fW{qP)|eSW}UYQ)`kivblRT){ya{{y{P)iVj]^nQP)hr}_qru|(_qVzndiZ)pQ_[Yd]Y)^cTqfVz|'zkqeQXU{(~SxTnwry)pl~Qne{P)zgk|ymhV*_abj{x_t(P[V[j`]g)yTv[^yl^)T}jyazj~(hrRYnbmP)]|mW{PtU)bZ~nub_T)hd|}|xwT)o`iRqcWk)guZxs|`{'tTS`W_mX(YSTtWatk(PabeyZx}(Pyx|`s{W)QaoPVomS)nlxktjUU)[hW~taWg)oPP^yWTS)TY|uk`sz'^oQqobwY*iPWuxqp])UW}~ay{P)tST_[chP){mwaXsbQ)S[WkjrgQ)}QPU_RxQ)lRrP{RPQ)bx{t}|UQ)qm}r}Zzz(`]c{pxq{(WziZTQlP)uzt}_URR)dtrdqYjP)[[WkkYtR)bzTcedhR)glTTwpl~(swsoWZoR)PqymPze~(whysxXmS)PPZQYo]x(uXsdqU]T)^duued~S)pcglte[U)w{qinzjQ)RYcVru|P)ici_Yk_Q)XyghqxVQ)augvbqs}(pmYR}y{P){Rygvk|Q)ZVSmrfQU)elzXQTSt(VQ]XsoTu(esgTThiV*ynnxy}TZ)iulRmkmx(Vc~k`^iP)ihc`v|Z{'`{xg^_Y`)YQfrrtai(s`SynVRr(ZhWZz`pS)jnYcgSnQ)jqu^v}ay(hcPYTyl{(hhPRrXZ{(^vetugtb(Y~fixmyW*`dXsbbiw)bwYpslzh)SqiohSxS)PcejoTow(mtSvd]u|(~WWZZdl{(badkTtyg(rbu}~glR)jWbk}~Xu*g]eXXkav'ajsrVVns(}f{klz{P)s[]c_U]T)vehfm}gR)k[tZspvQ)oRarkrgQ)TQi^]ZoR)qnhP^ZoR)Rn|nXZwW)wf}jwsk|(lYbTtsgS)gjx~lggP)XYXdkudR)sVnwv{`Q)udyazkr~(zYi]o`zS)}_|tU}n~(|v~uQpoR)yalb{WyP)rrb^]]sb)SWpZlne}(fZYwpQP~(bWR^coS~(uY^TwZvQ)zUWqXc[Q)YSnsrpSQ)Xrki}UYQ)[brcg_xT)QVd^{y{P)zqtjQvf~(u`tTWsbe)i_tZ~[_h([`}yvX]Q(p|}`nqzW(j`tnTPgl(wrw}k_r`)Zg{Xogab(RcuP[yag)fmRqrkfs)aj{xqihW+yau^~aho)z`w}~ocv)ahT^{fPa)`sWwlUcU(YgxTyzln(S|o|Z|d|(ejfYumQb)vcXlVVoV(uSVvyeXp(vPg|di[h(eXRaZQhh)qSchh_my(}}_gVxUx(RPqbgYjd)yau^~aho)w]vpo^my(_^ZfPuai(Q[yn}fyi)[~fQf{rX)P`zQvz{P)VaulyW{|(yjyjfwy~(_ZcTkrgQ)[XsThw_T)ordq[vkQ)uoXsnu|P)hvWVjwy~(bhpcZ~zP)YTjSmac{(WuvmRchP)[WxVeX^~(gj`ZuRqT)hyyvbrVX)[vmZfjVy(_yoVpghX)PUnrXrxP)fVxVeX^~(gxW[rel}(knb_QVma)uylSRhgP)Qiaws^iP)t{ucmq_y(rdqtk{lP)g{RQYk_Q)}cdQvsPR)YgVaciWP)r|hf~y{P)ZeV_UsbQ)o}_c{cyQ)kVRYvbWb(sxh[xPfh(]}n[r[nP)}[qnrcyQ)]S`VQWYS)ekojsXZU*rbdowh}S)ybbg}ah}(pdxySz{P)]mzky[ZU*SSikSV`a*wwRggam}(sercQhlR)lzUPu`|P)snPx]PQs(bnxWvclr'~nnqaizP)r_U[_ip}(ZvbwyPip)[_fqhzx|(k^czx{vR)UoeapWQs)mgsufy{P)^^`vcUxq(ewTp]xQ~(th[rqzx|(ozrXRl`U)hVwhmWQs)bR~]}y{P)WdchVx`z(`Z`{dP]{(Si`Pgwo|(PTvsTsW~(a[hQT__}(VZw`znmS)Qv~VitlU)rd[XjgeS)eogtmw{{(tih^sWo}(QzjagSp}(WcWxnd|t(n{tcqxZz(RZZ_qy{P)jlj`l]{U)husRakuR)Yr_SbqXS)juRyT]SS)Vst|Zf`m(klzp_igR)rQUs{^}T)^dn]pZZ}(kai~UW[P)carc[~p}(Yngo[vwP)apyire^R)Pn]o~y{P)aWzV]~WP)mu[_~|bP)cXpXUUPU)|qjgmsUR)[_dnz[gw'xnrvc}Tk([igU]nmz)]gua}tp~(^yY^V[tY*|t|`hUcz(Xfm~rfyi)uSqlby`_)ttdxfmuT)PYX{tk|Q)c]Wc]vwP)jPVsXhxQ)zXpTQzVS)VpzmUY^c)`xdWqqxx'UxSUccbV(a|w^~Tpp(fhhTbU_Q)Uv`hstgU)fsVuvmTS)Zhh]fwRU){UxQ[ZXc)ho^aVyxx(yiu]Rmav'apzlv_sm*pywcysk_)uifply{P)Zqdz[Z{Q)pc^ow~]R)s[VsV{XR)xTo`pYtR)ageVu{SR)Sthaznq|(apb^xhR}(lTyYely}(aoqr_nhQ)q|kdynVR){`|tmVTQ)XdQyzisS)t~UiPb|R)XmxlueSP)g_mjad[S)sXQzcXfT)_sYQVPzy([[kqm}ay(eSbZ_PQU){X{vajr_)XTY{SQ~W)X^tgodtQ)tVvjhlTQ)_ogoUTiQ)Z|QXr]gQ)wRfdvTY~(Zr~Q~y{P)_TXny]qS)cczua|oi)txXoSP}u'alkxax_o'Wf~Sofj_*aePtjxep)dg{lk[zz(ijaXYxdv(PqmUsjvr(`rZhh~rd*ykgdVPud(vfucQi[f(_Xuz^{lu)qZWTc`jZ)]ur__TVT(YlWhyvlh(Snxilygl(VXc[UWgy&vlmfrc}d*cZYS_QYZ)qwcjPvwi*zy{dp}qf)XpapPU}`(Tov`cksu({kVWw_oz(bYjRPrei'{n}fZslt)PiVX`Sub)YTvxk_WQ)mnfYlr[t(WoZqn|{P)~WZc`UuR)Padit{x~(buv[t]PP)gWlbnQgP)^[Rqpe^R)v_S]Rm[P)gxlds]eT)l_xZjzvP){RUXqQZQ)v|wdrQu{(ZjqTTfXR)kvh}v}k{(phtVhwc}(kx~ssyyS)xyPrYxt~(|ZvehQVW)awb[o^z~(kwQWx|ST)vPnmb~~y(`n[s|sWc)wfxwlpmW){p]X[[zz(h~sT]myP)v~c[u{x~(QWdrwcVQ)ewRhgdhR)X`n[}y{P)^ZvQmoQR)}tUdclv])~m_ertcf(a`cjv[hd(Xpz|oUza(|skd_}Qd(nzXPQqmW)ZystQR~w(n^hlfh^V)vgi{srdq)emzScc{{(Rjs_Qaip(`w]ZR]Zb)_^q_kseV)|j{uSrui(eoxSc|^t(|kv^s~vv([ZTcWli`([u}[h_}a(qc]Xlxq{(vVmtkQvf)RQ^x}yP])_bw]{_gq(vYqpiUjy(ZdQeYZ~V)xRbht^Th(vnwt]r]V*VzWVaxj|(^Zsdoia^)vhcl~yhP)qTW_Y{{P)oRifkY|W)hdsYa^SU)kl^lh[{S)a}YgYhST)Si~u}ZtT)b{xkWhp{(h}wmestv(VmjY`UV{(TQU_SxpU)bSSlWm~P)yz^kWvuS)ylkh}^}T)SSRzjtdP)]xosQ~jW)xdf|ffXR)VZqddakQ)spmbhydv(TuiXwqW|(TZ}ub{lP)exYjowqy(iw|oVtkk(~n[XQZQR)dRTSW~nQ)cPa{kVwQ)zgPR|fSR)]xub^WQ}(~zngPz{P)f_mzVsnP)XPwnyhi~(wj{~^Wlx(^io|papo(rkhkpZnj(`SrUcVPu(m]YqtkZY)rkuPPheg)oSpTRir])xeSQqVZw(}Vm[f{rX)l]r}okvP*wrYl_euk)Zjpnse`~(wqk^ns}T)ZiThavRS)wn{xvdXP)XaRk{p~~'kQ`oTRRj(~^VP{g[w(`|{SRXqp)Sqp]q]u|(zStzxwdV)qro^Y|gb)xo}zjduf(~_iY^i^v(gS^jR~d~(b{ZYnVns(XusTjtk_)tqrU}n}S*]gdlly{P)xvolR}Yz(s`WwXky{(thes[ZZ}(nY|~XnQP)sTfblWyP)cXc{P}jU)t~ffw}oW)wojQ[kPU)cwQRahp{(Si^RYRn~(kxc`^nj}(XesUsQky(ubms{ocS)lev}}_ls({j_Sgq`R)vnqmt{jS)YZpf{nmS)Vl{RYslS)xswPhizP)mV`so`pQ)Y~z^cPVU)|eV{xsd}(PhWak}]P)}aiem}i~(xTVu`awP)^^rnsQqR)mUY}Pz{P)^iU_wZWx(np]tmrsf)`i^QX[`p(^mSwzv{h(bzlr~snR)PVpPwvfQ)Sm{i{U|Q)jz~tZ{hr(XW`Te~nQ)X|opWT|R*~ZRxdeyi)RkQj|PXR)fqwXWo``)r`Wz{{c{)~RRStWhd'wvoy]cUi(XVyxn[W|(nh}gX[ru(zz{xsWTS)mdfSkVaP)neSdRsSU)Vy|Za[hZ*^bd|awxx(uZT|tQ^r(i`wvvvRU)XZRa|Ua}(l_krSugU)ditniojP)_ox_X|eS)rtg}eWt}(ggib{y{P)Zlr`}mTq(o|vdphR}(~qlVvZSQ)k[{nQ_sR)~uv{pe^R)uXTX}qlQ){fqix~]R)fSSpw~iQ)Sjv~]XVn(anwbpWfT)_sYQVPzy(XaiU~QtW)gep_c~US)WwqPveSP)tbRyr~PS)sXRzioQR)Wa|tmVTQ)rPbtReoQ)pabrgztS)TncjojnS)ziS_TmfR)UXoekuTl(_STapdj~(mapth_zQ)fWix]nhQ){Rbut{`Q)[vXP}y{P)ndcVZksU)Sz{bdwep){R{yWi}h'kxXZTXQU'hZfTPm`U*[eo^s}oi)Yjglcmgv(^xlqeh[f(ismhqbYn(VS_`wRqm*TqlSixSm)xswXyzdv(Z[tywXhZ*fh]W_SSV)b[uozhoP(W_rVr^}c(_ou[oshj(]fsm_QlS'|_i^dfXY*tz{[`}p^)W~kVxun[*Uc^iVTub)sW|`uU]](ystxco[t(_UtyUbYV)dglwwTny'{}vrmrzp)XiSPk|qf)S_S}v_vu(ha^i|msu(xfbnc}{P)npn`wZjR)asySWhd|(nPca_c^}(jvXnR{}~(t_UXrT|~(Sxr|Sxt~(wyoTUx~Q)P`kjpeSP)kSghW`uQ)uZ{xogwx(|ugXYg}Q)ax~UoUXx(esvuPvkQ)fX]wQz}|(UUkgzdVS)|y[st`nT)SSX`t_p~(r{{ZfV_S)rpPiUpoR)jQggXkXZ)h{hoSyyQ)xiWqsoU{(f^PTs{qP)uwkTet|}(`RvxQm~P)`xy{fdtQ)ptxP}y{P)"

private noncomputable def extractSlot (w slot : ℕ) : ℤ :=
  let shifted := if Nat.beq slot 0 then w else if Nat.beq slot 1 then w / 65536 else w / 4294967296
  ((shifted % 65536 : ℕ) : ℤ) - 32768

private noncomputable def yColTree (j : I) : BinTree ℕ := invTripleForest.getD .empty j.val

private noncomputable def getColEntry (ct : BinTree ℕ) (k : ℕ) : ℤ :=
  extractSlot (ct.getD 0 (k / 3)) (k % 3)

noncomputable def y (k j : I) : ℤ := getColEntry (yColTree j) k.val

noncomputable def col (j : I) : Z := fun k => (y k j : ℝ) / 1000

noncomputable def Y : Z →ₗ[ℝ] Z where
  toFun w := ∑ j, w j • col j
  map_add' x z := by simp [add_smul, sum_add_distrib]
  map_smul' t x := by simp [smul_sum, mul_smul]

private noncomputable def evalZCol (ct : BinTree ℕ) : Row → ℤ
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

private noncomputable def colEntriesOk (ct : BinTree ℕ) : Bool :=
  (List.finRange 173).all fun k => Nat.ble (getColEntry ct k.val).natAbs 20000

private noncomputable def rowErrSum (r : Row) (i : I) : List (I × BinTree ℕ) → ℕ
  | [] => 0
  | (j, ct) :: rest =>
    (evalZCol ct r - (if Nat.beq i.val j.val then 1000000000 else 0)).natAbs +
      rowErrSum r i rest

private noncomputable def checkNewtonWithCols (cols : List (I × BinTree ℕ)) : Bool :=
  (cols.all fun p => colEntriesOk p.2) &&
  ((List.finRange 173).all fun i => Nat.ble (rowErrSum (jac6 i) i cols) 400000000)

private noncomputable def checkNewton1000 : Bool :=
  checkNewtonWithCols ((List.finRange 173).map fun j => (j, yColTree j))

private def NewtonGuarantee : Prop :=
  (∀ k j : I, (y k j).natAbs ≤ 20000) ∧
  (∀ i : I, rowErrSum (jac6 i) i ((List.finRange 173).map fun j => (j, yColTree j)) ≤ 400000000)

private theorem mkNewtonGuarantee (h : checkNewton1000 = true) : NewtonGuarantee := by
  unfold checkNewton1000 checkNewtonWithCols at h
  have hb := (Bool.and_eq_true _ _).mp h
  refine ⟨fun k j => ?_, fun i => Nat.le_of_ble_eq_true (List.all_eq_true.mp hb.2 i (List.mem_finRange i))⟩
  have hmem : (j, yColTree j) ∈ (List.finRange 173).map (fun j => (j, yColTree j)) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hcol := List.all_eq_true.mp hb.1 (j, yColTree j) hmem
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hcol k (List.mem_finRange k))

open Lean in
local elab "newton1000_kernel%" : term => do
  let p := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp (mkConst ``mkNewtonGuarantee) p

private theorem newton1000_ok : NewtonGuarantee := newton1000_kernel%

private theorem col_entry_le (k j : I) : |(col j) k| ≤ 20 := by
  have hk := newton1000_ok.1 k j
  have hint : |y k j| ≤ (20000 : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hreal : |(y k j : ℝ)| ≤ 20000 := by exact_mod_cast hint
  unfold col
  rw [abs_div, show |(1000 : ℝ)| = 1000 by norm_num]
  linarith

private theorem col_norm_le (j : I) : ‖col j‖ ≤ 20 := by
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
    |∑ j, w j * a j| ≤ 173 * (‖w‖ * r) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hb : ∀ i ∈ univ, |w i * a i| ≤ ‖w‖ * r := by
    intro i _
    rw [abs_mul]
    exact mul_le_mul (coord w i) (h i) (abs_nonneg _) (norm_nonneg _)
  simpa [I] using sum_le_card_nsmul _ _ _ hb

theorem Y_bound (w : Z) : ‖Y w‖ ≤ 9000 * ‖w‖ := by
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
        4 / 10000 + |(evalZCol (yColTree j) (jac6 i) : ℝ) - if i = j then 10^9 else 0| / 10^9 := by
    have hd := J_sub_jac6 (col j) i
    have hn := col_norm_le j
    have hd' : |J (col j) i - evalR (10^6) (col j) (jac6 i)| ≤ 4 / 10000 := by linarith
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
  have hconst : (∑ _j : I, (4 : ℝ)) = 173 * 4 := by simp [I]
  have hsum_eq : (∑ j : I, |(evalZCol (yColTree j) (jac6 i) : ℝ) - if i = j then 10^9 else 0|) =
      (rowErrSum (jac6 i) i ((List.finRange 173).map fun j => (j, yColTree j)) : ℝ) := by
    rw [rowErrSum_map, Fin.sum_univ_def]
  have hrow_nat := newton1000_ok.2 i
  have hrow_real : (rowErrSum (jac6 i) i ((List.finRange 173).map fun j => (j, yColTree j)) : ℝ) ≤
      400000000 := by exact_mod_cast hrow_nat
  rw [hconst, hsum_eq]
  linarith

theorem coercive (x : Z) : ‖x‖ ≤ 18000 * ‖J x‖ := by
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

noncomputable section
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

end
end Cover21.Newton
