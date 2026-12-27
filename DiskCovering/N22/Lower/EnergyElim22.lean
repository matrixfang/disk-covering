import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace DiskCover.TwentyTwo.Energy
abbrev Row := List ℤ
abbrev Net := List Row
noncomputable section
def moment (x : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | w::ws => w*x 0 + moment (fun i => x (i+1)) ws
def fan (a : ℝ) (x : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | w::ws => w*(a-x 0)^2 + fan a (fun i => x (i+1)) ws
def energy (x : ℕ → ℝ) : Net → ℝ
  | [] => 0
  | r::rs => fan (x 0) (fun i => x (i+1)) r + energy (fun i => x (i+1)) rs

theorem shift (a b : ℝ) (x : ℕ → ℝ) (r : Row) :
    fan a x r = fan b x r + r.sum*(a^2-b^2) - 2*(a-b)*moment x r := by
  induction r generalizing x with
  | nil => simp [fan,moment]
  | cons w ws ih =>
    rw [fan, fan, moment, List.sum_cons, Int.cast_add, ih]
    ring

def products : Row → Net
  | [] => []
  | w::ws => ws.map (w*·) :: products ws

theorem scale (a : ℝ) (x : ℕ → ℝ) (w : ℤ) (r : Row) :
    fan a x (r.map (w*·)) = w*fan a x r := by
  induction r generalizing x with
  | nil => simp [fan]
  | cons u us ih =>
    rw [List.map_cons,fan,fan,ih,Int.cast_mul]
    ring

theorem variance (a : ℝ) (x : ℕ → ℝ) (r : Row) :
    (r.sum:ℝ)*fan a x r = energy x (products r) + (r.sum*a-moment x r)^2 := by
  induction r generalizing x with
  | nil => simp [fan,moment,products,energy]
  | cons w ws ih =>
    rw [products,energy,scale,List.sum_cons,Int.cast_add,fan,moment,
      shift (x 0) a,← sub_eq_of_eq_add (ih (fun i => x (i+1)))]
    ring

def rowOK (p : ℤ) : Row → Row → Row → Bool
  | [],[],[] => true
  | a::as,b::bs,c::cs => decide (p*c ≤ p*a+b) && rowOK p as bs cs
  | _,_,_ => false

def netOK (p : ℤ) : Net → Net → Net → Bool
  | [],[],[] => true
  | a::as,b::bs,c::cs => rowOK p a b c && netOK p as bs cs
  | _,_,_ => false

theorem rowBound (p : ℤ) (z : ℝ) (x : ℕ → ℝ) (a b c : Row) (ok : rowOK p a b c) :
    p*fan z x c ≤ p*fan z x a + fan z x b := by
  induction a generalizing b c x with
  | nil => cases b <;> cases c <;> simp_all [rowOK,fan]
  | cons u us ih =>
    cases b <;> cases c <;> simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    all_goals try contradiction
    rename_i v vs w ws
    have e : (p:ℝ)*w ≤ p*u+v := by exact_mod_cast ok.1
    rw [fan,fan,fan]
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (z-x 0)),ih (fun i => x (i+1)) vs ws ok.2]

theorem netBound (p : ℤ) (x : ℕ → ℝ) (a b c : Net) (ok : netOK p a b c) :
    p*energy x c ≤ p*energy x a + energy x b := by
  induction a generalizing b c x with
  | nil => cases b <;> cases c <;> simp_all [netOK,energy]
  | cons u us ih =>
    cases b <;> cases c <;> simp only [netOK,Bool.and_eq_true] at ok
    all_goals try contradiction
    rename_i v vs w ws
    rw [energy,energy,energy]
    linarith only [rowBound p (x 0) (fun i => x (i+1)) u v w ok.1,ih (fun i => x (i+1)) vs ws ok.2]

def check : List Net → Bool
  | [[]] => true
  | [[[]]] => true
  | (r::rs)::n::ns => decide (0 < r.sum) && netOK r.sum rs (products r) n && check (n::ns)
  | _ => false

theorem positive (x : ℕ → ℝ) (a : Net) (tail : List Net) (ok : check (a::tail)) :
    0 ≤ energy x a := by
  induction tail generalizing x a with
  | nil =>
    rcases a with _|⟨_|⟨w,ws⟩, _|rs⟩ <;> simp_all [check,energy,fan]
  | cons n ns ih =>
    cases a with
    | nil => simp [energy]
    | cons r rs =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      have hp : (0:ℝ) < r.sum := by exact_mod_cast ok.1.1
      let y := fun i => x (i+1)
      have m := netBound r.sum y rs (products r) n ok.1.2
      have l := mul_nonneg hp.le (ih y n ok.2)
      rw [energy]
      apply nonneg_of_mul_nonneg_right _ hp
      change 0 ≤ _ * (fan (x 0) y r + energy y rs)
      linarith only [variance (x 0) y r,sq_nonneg (r.sum*x 0-moment y r),m,l]
theorem eliminate (x : ℕ → ℝ) (r : Row) (rs n : Net)
    (ok : decide (0 < r.sum) && netOK r.sum rs (products r) n = true) :
    energy (fun i => x (i+1)) n ≤ energy x (r::rs) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have hp : (0:ℝ) < r.sum := by exact_mod_cast ok.1
  let y := fun i => x (i+1)
  have m := netBound r.sum y rs (products r) n ok.2
  rw [energy]
  apply le_of_mul_le_mul_left _ hp
  change _ * energy y n ≤ _ * (fan (x 0) y r + energy y rs)
  linarith only [variance (x 0) y r,sq_nonneg (r.sum*x 0-moment y r),m]
end
end DiskCover.TwentyTwo.Energy
