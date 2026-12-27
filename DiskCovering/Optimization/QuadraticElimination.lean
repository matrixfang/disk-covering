import DiskCovering.Geometry.Extrema
import Lean

namespace DiskCover
open Finset
variable {ι : Type*}

theorem coord_variance (I : Finset ι) (w x : ι → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, w i*w j*(x i-x j)^2 =
    2*(∑ i ∈ I,w i)*(∑ i ∈ I,w i*x i^2)-2*(∑ i ∈ I,w i*x i)^2 := by
  have e (i j) : w i*w j*(x i-x j)^2 =
      w i*x i^2*w j + w i*(w j*x j^2) - (2*(w i*x i))*(w j*x j) := by ring
  simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  rw [← mul_sum]
  ring

-- The sum is over ordered pairs. Diagonal terms vanish and each unordered
-- pair occurs twice. Neither normalizing nor dividing by the mass is needed.
theorem variance_bound (I : Finset ι) (w s : ι → ℝ) (p : ι → P) (c : P)
    (pos : ∀ i ∈ I, 0 ≤ w i) (hit : ∀ i ∈ I, d (p i) c ≤ s i) :
    ∑ i ∈ I, ∑ j ∈ I, w i*w j*d (p i) (p j) ≤
    2*(∑ i ∈ I,w i)*(∑ i ∈ I,w i*s i) := by
  let x := fun i => (p i).1-c.1
  let y := fun i => (p i).2-c.2
  have e (i j) : d (p i) (p j) = (x i-x j)^2+(y i-y j)^2 := by unfold d x y; ring
  have h : (∑ i ∈ I,w i*x i^2)+(∑ i ∈ I,w i*y i^2) ≤ ∑ i ∈ I,w i*s i := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hit _ hi) (pos _ hi)
  simp_rw [e,mul_add,sum_add_distrib,coord_variance]
  linarith only [mul_le_mul_of_nonneg_left h (sum_nonneg pos),
    sq_nonneg (∑ i ∈ I,w i*x i),sq_nonneg (∑ i ∈ I,w i*y i)]

theorem three_anchor {p q r c : P} {s : ℝ}
    (a : d p c ≤ 25*s) (b : d q c ≤ s) (f : d r c ≤ 25*s) :
    6*d p q + 6*d q r + d p r ≤ 448*s := by
  unfold d at *
  linarith only [a,b,f,sq_nonneg (p.1+6*q.1+r.1-8*c.1),sq_nonneg (p.2+6*q.2+r.2-8*c.2)]

namespace SparseSOS

structure LEntry where
  u : ℕ
  c : ℤ
  deriving DecidableEq

structure QEntry where
  u : ℕ
  v : ℕ
  c : ℤ
  deriving DecidableEq

abbrev QuadForm := List QEntry
abbrev LinForm := List LEntry

def evalQ (x : ℕ → ℝ) : QuadForm → ℝ
  | [] => 0
  | ⟨u, v, c⟩ :: qs => (c : ℝ) * x u * x v + evalQ x qs

def evalLin (x : ℕ → ℝ) : LinForm → ℝ
  | [] => 0
  | ⟨u, c⟩ :: ls => (c : ℝ) * x u + evalLin x ls

def evalSq (x : ℕ → ℝ) : LinForm → ℝ
  | [] => 0
  | ⟨u, c⟩ :: ls => (c : ℝ) * (x u)^2 + evalSq x ls

def intIsZero : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

theorem intIsZero_eq {c : ℤ} (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => contradiction
  | negSucc n => contradiction

def intNonneg : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem intNonneg_le {c : ℤ} (h : intNonneg c = true) : (0 : ℤ) ≤ c := by
  cases c with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => contradiction

def intPos : ℤ → Bool
  | .ofNat (_ + 1) => true
  | _ => false

theorem intPos_lt {c : ℤ} (h : intPos c = true) : (0 : ℤ) < c := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ k => exact Int.natCast_pos.mpr (Nat.succ_pos k)
  | negSucc n => contradiction

def intEq : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem intEq_eq {a b : ℤ} (h : intEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [intEq, Nat.beq_eq] at h
  · rw [h]
  · rw [h]

theorem evalQ_append (x : ℕ → ℝ) (q1 q2 : QuadForm) :
    evalQ x (q1 ++ q2) = evalQ x q1 + evalQ x q2 := by
  induction q1 with
  | nil => simp [evalQ]
  | cons t q1 ih =>
    rcases t with ⟨u, v, c⟩
    simp only [List.cons_append, evalQ, ih]
    ring

def insertQ (u v : ℕ) (c : ℤ) : QuadForm → QuadForm
  | [] => if intIsZero c then [] else [⟨u, v, c⟩]
  | ⟨u', v', c'⟩ :: rest =>
    if Nat.beq u u' then
      if Nat.beq v v' then
        let s := c + c'
        if intIsZero s then rest else ⟨u', v', s⟩ :: rest
      else if Nat.ble v v' then
        if intIsZero c then ⟨u', v', c'⟩ :: rest else ⟨u, v, c⟩ :: ⟨u', v', c'⟩ :: rest
      else
        ⟨u', v', c'⟩ :: insertQ u v c rest
    else if Nat.ble u u' then
      if intIsZero c then ⟨u', v', c'⟩ :: rest else ⟨u, v, c⟩ :: ⟨u', v', c'⟩ :: rest
    else
      ⟨u', v', c'⟩ :: insertQ u v c rest

theorem evalQ_insertQ (x : ℕ → ℝ) (u v : ℕ) (c : ℤ) (qs : QuadForm) :
    evalQ x (insertQ u v c qs) = (c : ℝ) * x u * x v + evalQ x qs := by
  induction qs with
  | nil =>
    unfold insertQ
    split
    · rename_i h; simp [intIsZero_eq h, evalQ]
    · simp [evalQ]
  | cons t rest ih =>
    rcases t with ⟨u', v', c'⟩
    unfold insertQ
    split
    · rename_i hu
      rw [Nat.beq_eq] at hu; subst hu
      split
      · rename_i hv
        rw [Nat.beq_eq] at hv; subst hv
        dsimp only
        split
        · rename_i hs
          have hc : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast intIsZero_eq hs
          simp only [evalQ]
          linarith [congrArg (fun z : ℝ => z * (x u * x v)) hc]
        · simp only [evalQ, Int.cast_add]; ring
      · split
        · split
          · rename_i hc0; simp [intIsZero_eq hc0, evalQ]
          · simp [evalQ]
        · simp only [evalQ, ih]; ring
    · split
      · split
        · rename_i hc0; simp [intIsZero_eq hc0, evalQ]
        · simp [evalQ]
      · simp only [evalQ, ih]; ring

def addSymQ (u v : ℕ) (c : ℤ) (qs : QuadForm) : QuadForm :=
  if Nat.ble u v then insertQ u v c qs else insertQ v u c qs

theorem evalQ_addSymQ (x : ℕ → ℝ) (u v : ℕ) (c : ℤ) (qs : QuadForm) :
    evalQ x (addSymQ u v c qs) = (c : ℝ) * x u * x v + evalQ x qs := by
  unfold addSymQ
  split
  · exact evalQ_insertQ x u v c qs
  · rw [evalQ_insertQ]; ring

def mergeConsQ (u1 v1 : ℕ) (c1 : ℤ) (r1 : QuadForm)
    (mergeR1 : QuadForm → QuadForm) : QuadForm → QuadForm
  | [] => ⟨u1, v1, c1⟩ :: r1
  | ⟨u2, v2, c2⟩ :: r2 =>
    if Nat.beq u1 u2 then
      if Nat.beq v1 v2 then
        let s := c1 + c2
        if intIsZero s then mergeR1 r2
        else ⟨u1, v1, s⟩ :: mergeR1 r2
      else if Nat.ble v1 v2 then
        ⟨u1, v1, c1⟩ :: mergeR1 (⟨u2, v2, c2⟩ :: r2)
      else
        ⟨u2, v2, c2⟩ :: mergeConsQ u1 v1 c1 r1 mergeR1 r2
    else if Nat.ble u1 u2 then
      ⟨u1, v1, c1⟩ :: mergeR1 (⟨u2, v2, c2⟩ :: r2)
    else
      ⟨u2, v2, c2⟩ :: mergeConsQ u1 v1 c1 r1 mergeR1 r2

theorem evalQ_mergeConsQ (x : ℕ → ℝ) (u1 v1 : ℕ) (c1 : ℤ) (r1 : QuadForm)
    (mergeR1 : QuadForm → QuadForm)
    (hR1 : ∀ q, evalQ x (mergeR1 q) = evalQ x r1 + evalQ x q) (q2 : QuadForm) :
    evalQ x (mergeConsQ u1 v1 c1 r1 mergeR1 q2) =
      ((c1 : ℝ) * x u1 * x v1 + evalQ x r1) + evalQ x q2 := by
  induction q2 with
  | nil => simp [mergeConsQ, evalQ]
  | cons e2 r2 ih =>
    rcases e2 with ⟨u2, v2, c2⟩
    unfold mergeConsQ
    split
    · rename_i hu
      rw [Nat.beq_eq] at hu; subst hu
      split
      · rename_i hv
        rw [Nat.beq_eq] at hv; subst hv
        dsimp only
        split
        · rename_i hs
          have hc : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast intIsZero_eq hs
          rw [hR1 r2]
          simp only [evalQ]
          linarith [congrArg (fun z : ℝ => z * (x u1 * x v1)) hc]
        · simp only [evalQ, hR1 r2, Int.cast_add]; ring
      · split
        · simp only [evalQ, hR1]; ring
        · simp only [evalQ, ih]; ring
    · split
      · simp only [evalQ, hR1]; ring
      · simp only [evalQ, ih]; ring

def mergeSortedQ : QuadForm → QuadForm → QuadForm
  | [], q2 => q2
  | ⟨u1, v1, c1⟩ :: r1, q2 => mergeConsQ u1 v1 c1 r1 (mergeSortedQ r1) q2

theorem evalQ_mergeSortedQ (x : ℕ → ℝ) (q1 q2 : QuadForm) :
    evalQ x (mergeSortedQ q1 q2) = evalQ x q1 + evalQ x q2 := by
  induction q1 generalizing q2 with
  | nil => simp [mergeSortedQ, evalQ]
  | cons e1 r1 ih =>
    rcases e1 with ⟨u1, v1, c1⟩
    simp only [mergeSortedQ, evalQ]
    exact evalQ_mergeConsQ x u1 v1 c1 r1 (mergeSortedQ r1) ih q2

def scaleQ (d : ℤ) : QuadForm → QuadForm
  | [] => []
  | ⟨u, v, c⟩ :: qs =>
    let dc := d * c
    if intIsZero dc then scaleQ d qs else ⟨u, v, dc⟩ :: scaleQ d qs

theorem evalQ_scaleQ (x : ℕ → ℝ) (d : ℤ) (qs : QuadForm) :
    evalQ x (scaleQ d qs) = (d : ℝ) * evalQ x qs := by
  induction qs with
  | nil => simp [scaleQ, evalQ]
  | cons t qs ih =>
    rcases t with ⟨u, v, c⟩
    unfold scaleQ
    dsimp only
    split
    · rename_i hz
      have hdc : (d : ℝ) * (c : ℝ) = 0 := by exact_mod_cast intIsZero_eq hz
      simp only [evalQ, ih]
      linarith [congrArg (fun z : ℝ => z * (x u * x v)) hdc]
    · simp only [evalQ, ih, Int.cast_mul]; ring

def linRowNeg (u : ℕ) (a : ℤ) : LinForm → QuadForm
  | [] => []
  | ⟨v, b⟩ :: ls =>
    let c := -(2 * a * b)
    if intIsZero c then linRowNeg u a ls else ⟨u, v, c⟩ :: linRowNeg u a ls

theorem evalQ_linRowNeg (x : ℕ → ℝ) (u : ℕ) (a : ℤ) (ls : LinForm) :
    evalQ x (linRowNeg u a ls) = - (2 * (a : ℝ) * x u * evalLin x ls) := by
  induction ls with
  | nil => simp [linRowNeg, evalQ, evalLin]
  | cons t ls ih =>
    rcases t with ⟨v, b⟩
    unfold linRowNeg
    dsimp only
    split
    · rename_i hz
      have hc : - (2 * (a : ℝ) * (b : ℝ)) = 0 := by exact_mod_cast intIsZero_eq hz
      simp only [evalLin, ih]
      linarith [congrArg (fun z : ℝ => z * (x u * x v)) hc]
    · simp only [evalQ, evalLin, ih, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
      ring

def linSqNeg : LinForm → QuadForm
  | [] => []
  | ⟨u, a⟩ :: ls =>
    let d := -(a * a)
    let row := if intIsZero d then linRowNeg u a ls else ⟨u, u, d⟩ :: linRowNeg u a ls
    row ++ linSqNeg ls

theorem evalQ_linSqNeg (x : ℕ → ℝ) (L : LinForm) :
    evalQ x (linSqNeg L) = - (evalLin x L)^2 := by
  induction L with
  | nil => simp [linSqNeg, evalQ, evalLin]
  | cons t ls ih =>
    rcases t with ⟨u, a⟩
    unfold linSqNeg
    dsimp only
    rw [evalQ_append, ih]
    split
    · rename_i hd0
      have ha2 : - ((a : ℝ) * (a : ℝ)) = 0 := by exact_mod_cast intIsZero_eq hd0
      rw [evalQ_linRowNeg]
      simp only [evalLin]
      nlinarith [congrArg (fun z : ℝ => z * (x u)^2) ha2]
    · simp only [evalQ, evalQ_linRowNeg, evalLin, Int.cast_neg, Int.cast_mul]
      ring

def insertLin (u : ℕ) (c : ℤ) : LinForm → LinForm
  | [] => [⟨u, c⟩]
  | ⟨u', c'⟩ :: rest =>
    if Nat.beq u u' then ⟨u', c + c'⟩ :: rest
    else if Nat.ble u u' then ⟨u, c⟩ :: ⟨u', c'⟩ :: rest
    else ⟨u', c'⟩ :: insertLin u c rest

theorem evalSq_insertLin (x : ℕ → ℝ) (u : ℕ) (c : ℤ) (ls : LinForm) :
    evalSq x (insertLin u c ls) = (c : ℝ) * (x u)^2 + evalSq x ls := by
  induction ls with
  | nil => simp [insertLin, evalSq]
  | cons t rest ih =>
    rcases t with ⟨u', c'⟩
    unfold insertLin
    split
    · rename_i heq; rw [Nat.beq_eq] at heq; subst heq
      simp only [evalSq, Int.cast_add]; ring
    · split
      · simp only [evalSq]
      · simp only [evalSq, ih]; ring

def buildMargins : QuadForm → LinForm → LinForm
  | [], acc => acc
  | ⟨u, v, c⟩ :: qs, acc =>
    if Nat.beq u v then
      buildMargins qs (insertLin u (2 * c) acc)
    else
      let a : ℤ := c.natAbs
      buildMargins qs (insertLin u (-a) (insertLin v (-a) acc))

theorem evalSq_buildMargins_le (x : ℕ → ℝ) (qs : QuadForm) (acc : LinForm) :
    evalSq x (buildMargins qs acc) ≤ 2 * evalQ x qs + evalSq x acc := by
  induction qs generalizing acc with
  | nil => simp [buildMargins, evalQ]
  | cons t qs ih =>
    rcases t with ⟨u, v, c⟩
    unfold buildMargins
    split
    · rename_i heq
      rw [Nat.beq_eq] at heq; subst heq
      refine (ih _).trans ?_
      rw [evalSq_insertLin, evalQ, Int.cast_mul, Int.cast_ofNat]
      linarith
    · refine (ih _).trans ?_
      rw [evalSq_insertLin, evalSq_insertLin, evalQ, Int.cast_neg]
      have habs : ((c.natAbs : ℤ) : ℝ) = |(c : ℝ)| := by
        rw [← Int.cast_abs, Int.natCast_natAbs]
      rw [habs]
      have hpair : 0 ≤ |(c : ℝ)| * (x u)^2 + |(c : ℝ)| * (x v)^2 + 2 * (c : ℝ) * x u * x v := by
        rcases le_total 0 (c : ℝ) with hc | hc
        · rw [abs_of_nonneg hc]
          nlinarith [mul_nonneg hc (sq_nonneg (x u + x v))]
        · rw [abs_of_nonpos hc]
          nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (x u - x v))]
      linarith

def allMarginsNonneg : LinForm → Bool
  | [] => true
  | ⟨_, c⟩ :: ls => intNonneg c && allMarginsNonneg ls

theorem evalSq_nonneg (x : ℕ → ℝ) {ls : LinForm}
    (h : allMarginsNonneg ls = true) : 0 ≤ evalSq x ls := by
  induction ls with
  | nil => simp [evalSq]
  | cons t ls ih =>
    rcases t with ⟨u, c⟩
    simp only [allMarginsNonneg, Bool.and_eq_true] at h
    rw [evalSq]
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast intNonneg_le h.1
    exact add_nonneg (mul_nonneg hc (sq_nonneg _)) (ih h.2)

structure PivotCert where
  scale : ℤ
  lin : LinForm
  quad : QuadForm

def checkPivot (p : PivotCert) : Bool :=
  intPos p.scale &&
  let rem := mergeSortedQ (scaleQ p.scale p.quad) (linSqNeg p.lin)
  allMarginsNonneg (buildMargins rem [])

theorem checkPivot_nonneg (x : ℕ → ℝ) {p : PivotCert}
    (ok : checkPivot p = true) : 0 ≤ evalQ x p.quad := by
  rcases p with ⟨d, L, q⟩
  unfold checkPivot at ok
  simp only [Bool.and_eq_true] at ok
  rcases ok with ⟨hd_pos, hmarg⟩
  let rem := mergeSortedQ (scaleQ d q) (linSqNeg L)
  have hrem0 : 0 ≤ evalQ x rem := by
    have h1 := evalSq_nonneg x hmarg
    have h2 := evalSq_buildMargins_le x rem []
    simp only [evalSq] at h2
    linarith
  have hrem_eq : evalQ x rem = (d : ℝ) * evalQ x q - (evalLin x L)^2 := by
    unfold rem
    rw [evalQ_mergeSortedQ, evalQ_scaleQ, evalQ_linSqNeg]
    ring
  have hd_real : (0 : ℝ) < d := by exact_mod_cast intPos_lt hd_pos
  have hprod : 0 ≤ (d : ℝ) * evalQ x q := by
    linarith [hrem0, hrem_eq, sq_nonneg (evalLin x L)]
  exact nonneg_of_mul_nonneg_right hprod hd_real

def sumEvalQ (x : ℕ → ℝ) : List QuadForm → ℝ
  | [] => 0
  | q :: qs => evalQ x q + sumEvalQ x qs

def foldMergeQ : List QuadForm → QuadForm
  | [] => []
  | q :: qs => mergeSortedQ q (foldMergeQ qs)

theorem evalQ_foldMergeQ (x : ℕ → ℝ) (qs : List QuadForm) :
    evalQ x (foldMergeQ qs) = sumEvalQ x qs := by
  induction qs with
  | nil => simp [foldMergeQ, evalQ, sumEvalQ]
  | cons q qs ih => simp [foldMergeQ, evalQ_mergeSortedQ, sumEvalQ, ih]

def mergePairwiseQ : List QuadForm → List QuadForm
  | q1 :: q2 :: rest => mergeSortedQ q1 q2 :: mergePairwiseQ rest
  | qs => qs

theorem sumEvalQ_mergePairwiseQ (x : ℕ → ℝ) (qs : List QuadForm) :
    sumEvalQ x (mergePairwiseQ qs) = sumEvalQ x qs := by
  match qs with
  | [] => rfl
  | [_] => rfl
  | q1 :: q2 :: rest =>
    simp only [mergePairwiseQ, sumEvalQ, evalQ_mergeSortedQ, sumEvalQ_mergePairwiseQ x rest]
    ring

def mergeTreeQ : ℕ → List QuadForm → QuadForm
  | _, [] => []
  | _, [q] => q
  | 0, qs => foldMergeQ qs
  | fuel + 1, qs => mergeTreeQ fuel (mergePairwiseQ qs)

theorem evalQ_mergeTreeQ (x : ℕ → ℝ) (fuel : ℕ) (qs : List QuadForm) :
    evalQ x (mergeTreeQ fuel qs) = sumEvalQ x qs := by
  induction fuel generalizing qs with
  | zero =>
    cases qs with
    | nil => simp [mergeTreeQ, evalQ, sumEvalQ]
    | cons q rest =>
      cases rest with
      | nil => simp [mergeTreeQ, sumEvalQ]
      | cons q2 rest2 => exact evalQ_foldMergeQ x (q :: q2 :: rest2)
  | succ fuel ih =>
    cases qs with
    | nil => simp [mergeTreeQ, evalQ, sumEvalQ]
    | cons q rest =>
      cases rest with
      | nil => simp [mergeTreeQ, sumEvalQ]
      | cons q2 rest2 =>
        change evalQ x (mergeTreeQ fuel (mergePairwiseQ (q :: q2 :: rest2))) = _
        rw [ih, sumEvalQ_mergePairwiseQ]

def allPivotsOk : List PivotCert → Bool
  | [] => true
  | p :: ps => checkPivot p && allPivotsOk ps

theorem sumEvalQ_pivots_nonneg (x : ℕ → ℝ) {ps : List PivotCert}
    (ok : allPivotsOk ps = true) : 0 ≤ sumEvalQ x (ps.map PivotCert.quad) := by
  induction ps with
  | nil => simp [sumEvalQ]
  | cons p ps ih =>
    simp only [allPivotsOk, Bool.and_eq_true] at ok
    simp only [List.map_cons, sumEvalQ]
    exact add_nonneg (checkPivot_nonneg x ok.1) (ih ok.2)

def eqQuadForm : QuadForm → QuadForm → Bool
  | [], [] => true
  | ⟨u1, v1, c1⟩ :: r1, ⟨u2, v2, c2⟩ :: r2 =>
    Nat.beq u1 u2 && Nat.beq v1 v2 && intEq c1 c2 && eqQuadForm r1 r2
  | _, _ => false

theorem eqQuadForm_eq {q1 q2 : QuadForm} (h : eqQuadForm q1 q2 = true) : q1 = q2 := by
  induction q1 generalizing q2 with
  | nil =>
    cases q2 with
    | nil => rfl
    | cons _ _ => simp [eqQuadForm] at h
  | cons e1 r1 ih =>
    cases q2 with
    | nil => simp [eqQuadForm] at h
    | cons e2 r2 =>
      rcases e1 with ⟨u1, v1, c1⟩
      rcases e2 with ⟨u2, v2, c2⟩
      simp only [eqQuadForm, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hc⟩, hr⟩
      rw [intEq_eq hc, ih hr]

inductive BlockSpec
  | rod (a b c : ℤ) (ux vx uy vy : ℕ)
  | pin0 (a b c : ℤ) (vx vy : ℕ)
  | arc0 (a b c : ℤ) (ux uy : ℕ)

def evalBlockSpec (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : ℕ → ℝ) : BlockSpec → ℝ
  | .rod a b c ux vx uy vy => f a b c (x ux - x vx) (x uy - x vy)
  | .pin0 a b c vx vy => f a b c (0 - x vx) (0 - x vy)
  | .arc0 a b c ux uy => f a b c (x ux - 0) (x uy - 0)

def evalBlockListAcc (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : ℕ → ℝ) : ℝ → List BlockSpec → ℝ
  | acc, [] => acc
  | acc, s :: ss => evalBlockListAcc f x (acc + evalBlockSpec f x s) ss

def addBlockSpec : BlockSpec → QuadForm → QuadForm
  | .rod a b c ux vx uy vy, acc =>
    addSymQ ux ux a (addSymQ ux vx (-2 * a) (addSymQ vx vx a
      (addSymQ ux uy (2 * b) (addSymQ ux vy (-2 * b) (addSymQ vx uy (-2 * b) (addSymQ vx vy (2 * b)
        (addSymQ uy uy c (addSymQ uy vy (-2 * c) (addSymQ vy vy c acc)))))))))
  | .pin0 a b c vx vy, acc =>
    addSymQ vx vx a (addSymQ vx vy (2 * b) (addSymQ vy vy c acc))
  | .arc0 a b c ux uy, acc =>
    addSymQ ux ux a (addSymQ ux uy (2 * b) (addSymQ uy uy c acc))

theorem evalQ_addBlockSpec (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ a b c u v, f a b c u v = a * u^2 + 2 * b * u * v + c * v^2)
    (x : ℕ → ℝ) (s : BlockSpec) (acc : QuadForm) :
    evalQ x (addBlockSpec s acc) = evalQ x acc + evalBlockSpec f x s := by
  cases s with
  | rod a b c ux vx uy vy =>
    simp only [addBlockSpec, evalBlockSpec, hf, evalQ_addSymQ, Int.cast_mul, Int.cast_neg,
      Int.cast_ofNat]
    ring
  | pin0 a b c vx vy =>
    simp only [addBlockSpec, evalBlockSpec, hf, evalQ_addSymQ, Int.cast_mul, Int.cast_ofNat]
    ring
  | arc0 a b c ux uy =>
    simp only [addBlockSpec, evalBlockSpec, hf, evalQ_addSymQ, Int.cast_mul, Int.cast_ofNat]
    ring

theorem sumEvalQ_blocks_eq (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ a b c u v, f a b c u v = a * u^2 + 2 * b * u * v + c * v^2)
    (x : ℕ → ℝ) (ss : List BlockSpec) (acc : ℝ) :
    acc + sumEvalQ x (ss.map (fun s => addBlockSpec s [])) =
      evalBlockListAcc f x acc ss := by
  induction ss generalizing acc with
  | nil => simp [sumEvalQ, evalBlockListAcc]
  | cons s ss ih =>
    simp only [List.map_cons, sumEvalQ, evalBlockListAcc, evalQ_addBlockSpec f hf, evalQ, zero_add]
    rw [← add_assoc]
    exact ih (acc + evalBlockSpec f x s)

def checkBlocksSOS (bs : List BlockSpec) (ps : List PivotCert) : Bool :=
  allPivotsOk ps &&
  eqQuadForm (mergeTreeQ 12 (bs.map (fun s => addBlockSpec s [])))
             (mergeTreeQ 12 (ps.map PivotCert.quad))

theorem blocks_nonneg (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ a b c u v, f a b c u v = a * u^2 + 2 * b * u * v + c * v^2)
    (x : ℕ → ℝ) (b₀ : BlockSpec) (bs : List BlockSpec)
    (ps : List PivotCert)
    (ok : checkBlocksSOS (b₀ :: bs) ps = true) :
    0 ≤ evalBlockListAcc f x (evalBlockSpec f x b₀) bs := by
  simp only [checkBlocksSOS, Bool.and_eq_true] at ok
  have hpos := sumEvalQ_pivots_nonneg x ok.1
  rw [← evalQ_mergeTreeQ x 12 (ps.map PivotCert.quad), ← eqQuadForm_eq ok.2,
      evalQ_mergeTreeQ x 12] at hpos
  simpa only [List.map_cons, sumEvalQ, evalQ_addBlockSpec f hf, evalQ, zero_add,
    sumEvalQ_blocks_eq f hf] using hpos

open Lean Meta

private def mkIntExpr (z : Int) : Expr :=
  if z ≥ 0 then
    mkApp (mkConst ``Int.ofNat) (mkRawNatLit z.toNat)
  else
    mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-z - 1).toNat)

-- Format: flat array of signed integers encoding `n` pivots:
-- For each pivot: `lenL`, then `lenL` pairs `(u, c)`, then `lenQ`, then `lenQ` triples `(u, v, c)`.
-- Normalizes `lin` sorted by `u` ascending (storing leading `d` as `scale`) and `quad` sorted
-- canonically by `(min u v, max u v)` ascending with zero entries omitted.
elab "sosPivots[" xs:term,* "]" : term => do
  let mut nums : Array Int := #[]
  for stx in xs.getElems do
    match stx with
    | `($n:num) => nums := nums.push (n.getNat : Int)
    | `(-$n:num) => nums := nums.push (-(n.getNat : Int))
    | _ => throwErrorAt stx "expected integer literal"
  let lEntryTy := mkConst ``LEntry
  let qEntryTy := mkConst ``QEntry
  let pivotTy := mkConst ``PivotCert
  let mkL (u : Nat) (c : Int) : Expr :=
    mkApp2 (mkConst ``LEntry.mk) (mkRawNatLit u) (mkIntExpr c)
  let mkQ (u v : Nat) (c : Int) : Expr :=
    mkApp3 (mkConst ``QEntry.mk) (mkRawNatLit u) (mkRawNatLit v) (mkIntExpr c)
  let mut certs : Array Expr := #[]
  let mut idx := 0
  while idx < nums.size do
    let lenL := nums[idx]!.toNat
    idx := idx + 1
    let mut rawLs : Array (Nat × Int) := #[]
    for _ in [:lenL] do
      let u := nums[idx]!.toNat
      let c := nums[idx + 1]!
      idx := idx + 2
      rawLs := rawLs.push (u, c)
    let scale : Int := if h : 0 < rawLs.size then rawLs[0].2 else 0
    let sortedLs := rawLs.qsort (fun a b => a.1 < b.1)
    let ls := sortedLs.map fun (u, c) => mkL u c
    let lenQ := nums[idx]!.toNat
    idx := idx + 1
    let mut rawQs : Array (Nat × Nat × Int) := #[]
    for _ in [:lenQ] do
      let u := nums[idx]!.toNat
      let v := nums[idx + 1]!.toNat
      let c := nums[idx + 2]!
      idx := idx + 3
      if c != 0 then
        let u0 := min u v
        let v0 := max u v
        rawQs := rawQs.push (u0, v0, c)
    let sortedQs := rawQs.qsort (fun a b => if a.1 == b.1 then a.2.1 < b.2.1 else a.1 < b.1)
    let qs := sortedQs.map fun (u, v, c) => mkQ u v c
    let lList ← mkListLit lEntryTy ls.toList
    let qList ← mkListLit qEntryTy qs.toList
    certs := certs.push (mkApp3 (mkConst ``PivotCert.mk) (mkIntExpr scale) lList qList)
  mkListLit pivotTy certs.toList

elab "blocks_nonneg_kernel%" "(" fStx:term ")" "(" hfStx:term ")" "(" xStx:term ")"
    "(" b0Stx:term ")" "(" bsStx:term ")" "(" psStx:term ")" : term => do
  let fE ← Elab.Term.elabTerm fStx none
  let hfE ← Elab.Term.elabTerm hfStx none
  let xE ← Elab.Term.elabTerm xStx none
  let b0E ← Elab.Term.elabTerm b0Stx (some (mkConst ``BlockSpec))
  let bsE ← Elab.Term.elabTerm bsStx (some (mkApp (mkConst ``List [.zero]) (mkConst ``BlockSpec)))
  let psE ← Elab.Term.elabTerm psStx (some (mkApp (mkConst ``List [.zero]) (mkConst ``PivotCert)))
  let okProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``blocks_nonneg) #[fE, hfE, xE, b0E, bsE, psE, okProof]

end SparseSOS
end DiskCover
