import Schur23

namespace Cover23
open Sparse Schur
noncomputable section

def blockQ (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2

namespace Schur
structure Block where
  i : ℕ
  j : ℕ
  a : ℤ
  b : ℤ
  c : ℤ

def coord (n : ℕ) (x : ℕ → ℝ) (i : ℕ) := if i < n then x i else 0

def single (n i j : ℕ) (a : ℤ) : Terms :=
  if i < n ∧ j < n then [entry i j a] else []

theorem single_val (x : ℕ → ℝ) (n i j : ℕ) (a : ℤ) :
    val (mono (coord n x)) (single n i j a) = a*(coord n x i * coord n x j) := by
  unfold single
  split
  · rw [entry_val]; simp [val]
  · rename_i h
    by_cases hi : i < n
    · have hj : ¬j < n := fun e => h ⟨hi,e⟩
      simp [coord,hj,val]
    simp [coord,hi,val]

def diff (n i j k l : ℕ) (a : ℤ) :=
  single n i k a ++ single n j l a ++ single n i l (-a) ++ single n j k (-a)

theorem diff_val (x : ℕ → ℝ) (n i j k l : ℕ) (a : ℤ) :
    val (mono (coord n x)) (diff n i j k l a) =
    a*(coord n x i - coord n x j)*(coord n x k - coord n x l) := by
  simp only [diff,val_app,single_val,Int.cast_neg]
  ring

-- Negate the target blocks, then check cancellation with the pivot sum.
def negBlock (n : ℕ) (b : Block) :=
  diff n b.i b.j b.i b.j (-b.a) ++ diff n b.i b.j (b.i+1) (b.j+1) (-2*b.b) ++
  diff n (b.i+1) (b.j+1) (b.i+1) (b.j+1) (-b.c)

def energy (n : ℕ) (x : ℕ → ℝ) (b : Block) :=
  blockQ b.a b.b b.c (coord n x b.i - coord n x b.j)
    (coord n x (b.i+1) - coord n x (b.j+1))

def sumQ (n : ℕ) (x : ℕ → ℝ) : List Block → ℝ
  | [] => 0
  | b::bs => sumQ n x bs + energy n x b

theorem assemble (n : ℕ) (x : ℕ → ℝ) (bs : List Block) :
    val (mono (coord n x)) (collect (negBlock n) bs) = -sumQ n x bs := by
  induction bs with
  | nil => simp [collect,val,sumQ]
  | cons b bs ih =>
    rw [collect,val_app,ih,sumQ]
    simp only [negBlock,val_app,diff_val,energy,blockQ,Int.cast_neg,Int.cast_mul,Int.cast_ofNat]
    ring

def bit (d : ℕ) (k : Key) :=
  if d < 7 then k.1.testBit d else k.2.1.testBit (d-7)

theorem pins (n : ℕ) (x : ℕ → ℝ) (bs : List Block) (ps : List Pivot)
    (hp : ps.all fun v => decide (0 < v.p))
    (ok : check bit 14 (collect form ps ++ collect (negBlock n) bs)) :
    0 ≤ sumQ n x bs := by
  have h := Sparse.sound (mono (coord n x)) _ _ _ ok
  rw [val_app,assemble,← sub_eq_add_neg,sub_eq_zero] at h
  rw [← h]
  exact collect_nn _ _ _ (fun a ha => pivot_ok _ a (of_decide_eq_true ha)) ps hp

end Schur
end
end Cover23
