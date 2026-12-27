import DiskCovering.N21.Classification.ProofDag
import DiskCovering.Optimization.AngleGrid
namespace DiskCover.AngleDag
open Plantri.Grid ProofDag Real

structure Bound where
  src : ℕ
  dst : ℕ
  cost : ℤ
  deriving DecidableEq

def boundEq (a b : Bound) : Bool :=
  Nat.beq a.src b.src && Nat.beq a.dst b.dst && intEqBool a.cost b.cost

theorem boundEq_iff (a b : Bound) : boundEq a b = true ↔ a = b := by
  cases a; cases b
  simp [boundEq, Bool.and_eq_true, Nat.beq_eq, intEqBool_iff, and_assoc]

def memBounds (e : Bound) : List Bound → Bool
  | [] => false
  | x :: xs => boundEq e x || memBounds e xs

theorem memBounds_iff (e : Bound) (xs : List Bound) : memBounds e xs = true ↔ e ∈ xs := by
  induction xs with
  | nil => simp [memBounds]
  | cons x xs ih => simp [memBounds, Bool.or_eq_true, boundEq_iff, ih]

def Holds (θ : ℕ → ℝ) (e : Bound) := B (θ e.src) (θ e.dst) e.cost

-- A leaf cites an input index. Two parents compose a path or tighten
-- a matrix entry after a split. No global minimality of the cost is needed.
def verify (input : List Bound) (e : Bound) (i : ℕ) : List Bound → Bool
  | [] =>
    match input[i]? with
    | some x => boundEq x e
    | none => false
  | [a,b] =>
    Nat.beq e.src a.src && Nat.beq e.dst b.dst &&
    Nat.beq a.dst b.src && intLeBool (a.cost + b.cost) e.cost
  | _ => false

variable {θ : ℕ → ℝ} {input : List Bound}
def rules (valid : ∀ e ∈ input, Holds θ e) : Rule Bound ℕ (fun e => ¬ Holds θ e) where
  check := verify input
  sound := by
    intro e i xs ok bad
    cases xs with
    | nil =>
      unfold verify at ok
      cases hi : input[i]? with
      | none => simp [hi] at ok
      | some x =>
        simp only [hi, boundEq_iff] at ok
        subst ok
        exact (bad (valid _ (List.mem_of_getElem? hi))).elim
    | cons a xs =>
      cases xs with
      | nil => simp [verify] at ok
      | cons b xs =>
        cases xs with
        | cons => simp [verify] at ok
        | nil =>
          simp only [verify, Bool.and_eq_true, Nat.beq_eq, intLeBool_iff] at ok
          obtain ⟨⟨⟨l, r⟩, m⟩, c⟩ := ok
          by_cases x : Holds θ a
          · by_cases y : Holds θ b
            · exfalso
              apply bad
              unfold Holds at *
              rw [l,r]
              rw [m] at x
              exact le_trans (link x y) (mul_le_mul_of_nonneg_right
                (by exact_mod_cast c) (by unfold unit; positivity))
            exact ⟨b,by simp,y⟩
          exact ⟨a,by simp,x⟩


theorem bounds (valid : ∀ e ∈ input, Holds θ e)
    {ns : List (Node Bound ℕ)} {db : List Bound}
    (ok : execute (verify input) [] ns = some db) (e : Bound) (m : e ∈ db) : Holds θ e :=
  Classical.byContradiction (run_ok (rules valid) (by simp) ok e m)

theorem cycle (valid : ∀ e ∈ input, Holds θ e)
    {ns : List (Node Bound ℕ)} {db : List Bound} {i : ℕ} {w : ℤ}
    (ok : execute (verify input) [] ns = some db) (m : ⟨i,i,w⟩ ∈ db) (neg : w < 0) : False := by
  have k := bounds valid ok _ m
  simp only [Holds,B,sub_self] at k
  exact (mul_neg_of_neg_of_pos (by exact_mod_cast neg : (w:ℝ)<0)
    (by unfold unit; positivity : 0 < unit)).not_ge k

end DiskCover.AngleDag
