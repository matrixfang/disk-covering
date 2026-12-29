import Sparse23

namespace Cover23.Virtual
open Sparse
noncomputable section
abbrev Field := ℕ → ℝ

-- Indices n,n+1 are the fixed point (1,0). Its displacement is zero.
def base (n : ℕ) (s : Field) (i : ℕ) := if i<n then s i else if i=n then (1:ℝ) else 0
def delta (n : ℕ) (d : Field) (i : ℕ) := if i<n then d i else 0
def mon (n : ℕ) (s d : Field) (k : Key) := base n s k.2.1 * s k.2.2 * delta n d k.1

-- Signed terms in the stationarity equation for one moving coordinate.
inductive Factor where
  | pos (j w : ℕ)
  | neg (j w : ℕ)
  | fixed (w : ℕ)

def factor (n : ℕ) (s : Field) : Factor → ℝ
  | .pos j w => 1 * base n s j * s w
  | .neg j w => -1 * base n s j * s w
  | .fixed w => -1 * s w

def dual (n i : ℕ) : Factor → Key × ℤ
  | .pos j w => ((i,j,w),-1)
  | .neg j w => ((i,j,w),1)
  | .fixed w => ((i,n,w),1)

inductive Row where
  | first (a : Factor)
  | add (r : Row) (a : Factor)

def eqn (n : ℕ) (s : Field) : Row → ℝ
  | .first a => factor n s a
  | .add r a => eqn n s r + factor n s a

def coeff (n i : ℕ) : Row → Terms
  | .first a => [dual n i a]
  | .add r a => dual n i a :: coeff n i r

theorem dual_ok (n : ℕ) (s d : Field) (i : ℕ) (t : Factor) (l : Terms) :
    val (mon n s d) (dual n i t :: l) =
      val (mon n s d) l - factor n s t * delta n d i := by
  have b : base n s n = 1 := by simp [base]
  cases t <;> simp only [dual,factor,val,mon,b,Int.cast_neg,Int.cast_one] <;> ring

theorem coeff_ok (n : ℕ) (s d : Field) (i : ℕ) (r : Row) :
    val (mon n s d) (coeff n i r) = -(eqn n s r * delta n d i) := by
  induction r with
  | first a => rw [coeff,dual_ok,eqn]; simp [val]
  | add r a ih => rw [coeff,dual_ok,ih,eqn]; ring

def zero (n : ℕ) (s : Field) : List (ℕ × Row) → Prop
  | [] => True
  | (_,r)::rs => eqn n s r = 0 ∧ zero n s rs

def forces (n : ℕ) (r : ℕ × Row) := coeff n r.1 r.2

theorem zero_ok (n : ℕ) (s d : Field) (rs : List (ℕ × Row)) (h : zero n s rs) :
    val (mon n s d) (collect (forces n) rs) = 0 := by
  induction rs with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,r⟩ := a
    rw [zero] at h
    simp only [collect,val_app,forces,coeff_ok,h.1,ih h.2,zero_mul,neg_zero,add_zero]

def atom (n i j w : ℕ) (c : ℤ) : Terms :=
  if i<n ∧ j≤n then [((i,j,w),c)] else []

theorem atom_ok (n : ℕ) (s d : Field) (i j w : ℕ) (c : ℤ) :
    val (mon n s d) (atom n i j w c) = c*(base n s j*s w*delta n d i) := by
  unfold atom
  split
  · simp [val,mon]
  · rename_i h
    by_cases hi : i<n
    · have hj : n<j := by omega
      simp [val,base,not_lt.mpr hj.le,hj.ne']
    simp [val,delta,hi]

abbrev Edge := ℕ × ℕ × ℕ
def axis (n i j w : ℕ) :=
  atom n i i w 1 ++ atom n i j w (-1) ++ atom n j i w (-1) ++ atom n j j w 1

def edge (n : ℕ) (v : Edge) :=
  axis n v.1 v.2.1 v.2.2 ++ axis n (v.1+1) (v.2.1+1) v.2.2

def rim (n : ℕ) (v : ℕ × ℕ) :=
  atom n v.1 v.1 v.2 (-1) ++ atom n (v.1+1) (v.1+1) v.2 (-1)

def rodWork (n : ℕ) (s d : Field) (v : Edge) :=
  let i := v.1
  let j := v.2.1
  s v.2.2 * (-2*((base n s i-base n s j)*(delta n d i-delta n d j) +
    (base n s (i+1)-base n s (j+1))*(delta n d (i+1)-delta n d (j+1))))

def rimWork (n : ℕ) (s d : Field) (v : ℕ × ℕ) :=
  s v.2 * (-2*(base n s v.1*delta n d v.1 + base n s (v.1+1)*delta n d (v.1+1)))

def work {α : Type} (f : α → ℝ) : List α → ℝ
  | [] => 0
  | [a] => f a
  | a::b::xs => work f (b::xs) + f a

theorem work_ok {α : Type} (f : α → ℝ) (g : α → Terms) (m : Key → ℝ) (k : ℝ)
    (e : ∀ a, f a = k*val m (g a)) (xs : List α) :
    work f xs = k*val m (collect g xs) := by
  induction xs with
  | nil => simp [work,collect,val]
  | cons a l ih =>
    rw [collect,val_app,mul_add,← e,← ih]
    cases l with
    | nil => simp [work]
    | cons => rw [work,add_comm]

def part (b : ℕ) (k : Key) :=
  if b < 7 then k.1.testBit b else if b < 14 then k.2.1.testBit (b-7) else k.2.2.testBit (b-14)

theorem balance (n : ℕ) (s d : Field) (es : List Edge) (bs : List (ℕ × ℕ))
    (rs : List (ℕ × Row)) (h : zero n s rs)
    (test : check part 22 (collect (edge n) es ++ collect (rim n) bs ++ collect (forces n) rs)) :
    work (rodWork n s d) es = work (rimWork n s d) bs := by
  have v := Sparse.sound (mon n s d) _ _ _ test
  rw [val_app,val_app,zero_ok _ _ _ _ h] at v
  have er (a : Edge) : rodWork n s d a = -2*val (mon n s d) (edge n a) := by
    simp only [rodWork,edge,axis,val_app,atom_ok,Int.cast_neg,Int.cast_one]
    ring
  have eb (a : ℕ × ℕ) : rimWork n s d a = 2*val (mon n s d) (rim n a) := by
    simp only [rimWork,rim,val_app,atom_ok,Int.cast_neg,Int.cast_one]
    ring
  rw [work_ok _ _ _ _ er,work_ok _ _ _ _ eb]
  linarith only [v]

end
end Cover23.Virtual
