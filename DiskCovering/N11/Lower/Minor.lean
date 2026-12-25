import DiskCovering.N11.Lower.Pinned
namespace DiskCover.Plantri.Grid
open Finset
noncomputable section

def Minor (k w : ℝ) (v : P) (a b c : ℝ) : Prop :=
  let e := |10000000000*w*20*v.1*v.2-b|
  e ≤ 10000000000*w*(k+20*v.1^2)-a ∧ e ≤ 10000000000*w*(k+20*v.2^2)-c

def energy (k w : ℝ) (v y : P) := 10000000000*w*(k*d v y+5*(loss v y)^2)

theorem Minor.bound {k w a b c : ℝ} {v : P} (h : Minor k w v a b c) (y : P) :
    blockQ a b c (y-v).1 (y-v).2 ≤ energy k w v y := by
  let z := 10000000000*w*20*v.1*v.2-b
  let x := y.1-v.1
  let t := y.2-v.2
  have e : 0 ≤ |z| *x^2+2*z*x*t+|z| *t^2 := by
    rcases le_total 0 z with a|a
    · rw [abs_of_nonneg a]
      linarith only [mul_nonneg a (sq_nonneg (x+t))]
    rw [abs_of_nonpos a]
    linarith only [mul_nonneg (neg_nonneg.mpr a) (sq_nonneg (x-t))]
  have u := mul_le_mul_of_nonneg_right h.1 (sq_nonneg x)
  have l := mul_le_mul_of_nonneg_right h.2 (sq_nonneg t)
  unfold z x t at *
  simp only [blockQ,energy,d,loss,dot,Prod.fst_sub,Prod.snd_sub]
  linarith only [e,u,l]

def nodal (X : Frame11) (i : ℕ) : P :=
  if h : i < 9 then X.rim ⟨i,h⟩ else if i < 20 then X.face (i-9) else X.center ⟨(i-20)%11,by omega⟩

def delta (X Y : Frame11) (i : ℕ) : P := nodal Y i - nodal X i

def coords (X Y : Frame11) (i : ℕ) : ℝ :=
  if i%2=0 then (delta X Y (i/2)).1 else (delta X Y (i/2)).2

theorem vec_delta (X Y : Frame11) (i : Fin 51) :
    Y.vec i-X.vec i = delta X Y (node i)-delta X Y (20+(dst i).val) := by
  have h : node i < 20 := (by decide +kernel : ∀ i : Fin 51, node i < 20) i
  have c (Z : Frame11) : nodal Z (20+(dst i).val) = Z.center (dst i) := by
    simp [nodal,show ¬ 20+(dst i).val < 9 by omega, Nat.mod_eq_of_lt (dst i).isLt]
  unfold delta
  rw [c,c]
  unfold Frame11.vec nodal
  simp only [ite_eq_left h]
  abel

theorem energy_stiff (X Y : Frame11) (w : Fin 51 → ℝ) (l : Fin 9 → ℝ)
    (e : 0 ≤ (∑ i, energy 1 (w i) (X.vec i) (Y.vec i)) +
      ∑ j, energy (-6/5) (l j) (X.rim j) (Y.rim j)) :
    6/5 * (∑ j, l j*d (X.rim j) (Y.rim j)) ≤ (∑ i, w i*d (X.vec i) (Y.vec i)) +
    5*((∑ i, w i*(loss (X.vec i) (Y.vec i))^2) +
        ∑ j, l j*(loss (X.rim j) (Y.rim j))^2) := by
  have a (k w : ℝ) (v y : P) : energy k w v y =
      (10000000000*k)*(w*d v y)+50000000000*(w*(loss v y)^2) := by unfold energy; ring
  simp only [a,sum_add_distrib,← mul_sum] at e
  linarith
end
end DiskCover.Plantri.Grid
