import Sparse23

namespace Cover23.Schur
open Sparse
noncomputable section
set_option maxHeartbeats 1500000

def up (p a b : ℤ) := - ((-(a*b)) / p)

theorem rounding (p a b : ℤ) (hp : 0 < p) :
    0 ≤ (p:ℝ)*up p a b - a*b ∧ (p:ℝ)*up p a b - a*b ≤ p := by
  have h : p * up p a b - a*b = -(a*b) % p := by
    unfold up
    rw [mul_neg]
    linarith only [Int.emod_add_mul_ediv (-(a*b)) p]
  have h' : 0 ≤ p * up p a b - a*b ∧ p * up p a b - a*b ≤ p := by
    rw [h]
    exact ⟨Int.emod_nonneg _ hp.ne', (Int.emod_lt_of_pos _ hp).le⟩
  exact_mod_cast h'

abbrev Row := List (ℕ × ℤ)
def mono (x : ℕ → ℝ) (k : Key) := x k.1 * x k.2.1
def entry (i j : ℕ) (a : ℤ) : Key × ℤ :=
  if i ≤ j then ((i,j,0),a) else ((j,i,0),a)

theorem entry_val (x : ℕ → ℝ) (i j : ℕ) (a : ℤ) (r : Terms) :
    val (mono x) (entry i j a :: r) = a*(x i*x j) + val (mono x) r := by
  unfold entry
  split <;> simp [val,mono,mul_comm]

def lin (x : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | (i,a)::r => a*x i + lin x r

def mass (x : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | (i,_)::r => (x i)^2 + mass x r

def cross (p : ℤ) (i : ℕ) (a : ℤ) : Row → Terms
  | [] => []
  | (j,b)::r => entry i j (2*up p a b) :: cross p i a r

-- Each off-diagonal rounding error costs at most one copy of each square.
theorem cross_ok (x : ℕ → ℝ) (p : ℤ) (hp : 0 < p) (i : ℕ) (a : ℤ) (r : Row) :
    2*(a:ℝ)*x i*lin x r ≤ p * (val (mono x) (cross p i a r) +
      (r.length:ℝ)*(x i)^2 + mass x r) := by
  induction r with
  | nil => simp [cross,val,lin,mass]
  | cons t r ih =>
    obtain ⟨j,b⟩ := t
    obtain ⟨lo,hi⟩ := rounding p a b hp
    have h := mul_nonneg lo (sq_nonneg (x i + x j))
    have g := mul_le_mul_of_nonneg_right hi (add_nonneg (sq_nonneg (x i)) (sq_nonneg (x j)))
    simp only [lin,mass,cross,entry_val,List.length_cons,Nat.cast_add,Nat.cast_one,
      Int.cast_mul,Int.cast_ofNat]
    linarith only [h,g,ih]

def tailQ (p : ℤ) : ℤ → Row → Terms
  | _,[] => []
  | s,(i,a)::r =>
    entry i i (up p a a + s + r.length) :: (cross p i a r ++ tailQ p (s+1) r)

-- s counts earlier neighbours. Thus every square receives degree minus one.
theorem tail_ok (x : ℕ → ℝ) (p : ℤ) (hp : 0 < p) (s : ℤ) (r : Row) :
    (lin x r)^2 + (p:ℝ)*s*mass x r ≤ p*val (mono x) (tailQ p s r) := by
  induction r generalizing s with
  | nil => simp [tailQ,val,lin,mass]
  | cons t r ih =>
    obtain ⟨i,a⟩ := t
    have h := mul_nonneg (rounding p a a hp).1 (sq_nonneg (x i))
    have h' := ih (s+1)
    simp only [lin,mass,tailQ,entry_val,val_app,Int.cast_add,Int.cast_natCast,Int.cast_one] at h' ⊢
    linarith only [h,h',cross_ok x p hp i a r]

def lead (i : ℕ) : Row → Terms
  | [] => []
  | (j,a)::r => entry i j (2*a) :: lead i r

theorem lead_ok (x : ℕ → ℝ) (i : ℕ) (r : Row) :
    val (mono x) (lead i r) = 2*x i*lin x r := by
  induction r with
  | nil => simp [lead,val,lin]
  | cons t r ih =>
    obtain ⟨j,b⟩ := t
    rw [lead,entry_val,ih,lin]
    push_cast
    ring

structure Pivot where
  k : ℕ
  p : ℤ
  r : Row

def form (v : Pivot) :=
  entry v.k v.k v.p :: (lead v.k v.r ++ tailQ v.p 0 v.r)

theorem pivot_ok (x : ℕ → ℝ) (v : Pivot) (hp : 0 < v.p) :
    0 ≤ val (mono x) (form v) := by
  obtain ⟨i,p,r⟩ := v
  change 0 < p at hp
  have h := tail_ok x p hp 0 r
  simp only [Int.cast_zero,mul_zero,zero_mul,add_zero] at h
  simp only [form,entry_val,val_app,lead_ok]
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < p by exact_mod_cast hp)
  linarith only [h,sq_nonneg ((p:ℝ)*x i+lin x r)]

end
end Cover23.Schur
