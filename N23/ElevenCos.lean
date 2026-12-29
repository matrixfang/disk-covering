import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace DiskCover.Plantri.Grid
open Real
set_option maxHeartbeats 1400000
def S : ℤ := 100000000000000000000000000000
def P0 : ℤ := 314159265358979323846
def Q : ℤ := 33554432000000000000000000000000000
noncomputable def unit : ℝ := π/5000000

def start (n : ℤ) := S - S*(n*P0)^2/(2*Q^2)
def step (v : ℤ) := 2*v^2/S-S
def go (n : ℤ) : ℕ → ℤ
  | 0 => start n
  | k+1 => step (go n k)
def C (n : ℤ) := go n 26
def E : ℤ := 500000000000000000

theorem rounding (a b : ℤ) (p : 0 < b) :
    |((a/b:ℤ):ℝ) - (a:ℝ)/b| ≤ 1 := by
  have h : (0:ℝ) < b := by exact_mod_cast p
  have z : (a:ℝ) = (b:ℝ)*((a/b:ℤ):ℝ)+((a%b:ℤ):ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a b).symm
  have l : (0:ℝ) ≤ ((a%b:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a p.ne'
  have u : ((a%b:ℤ):ℝ) < b := by exact_mod_cast Int.emod_lt_of_pos a p
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ h <;>
    simp only [mul_sub,mul_div_cancel₀ _ h.ne'] <;> linarith

theorem init (n : ℤ) (hn : |n| ≤ 15000000) :
    |(start n:ℝ)-S*cos (n*unit/67108864)| ≤ 100 := by
  let x : ℝ := n*unit/67108864
  let y : ℝ := n*P0/Q
  have v : |(n:ℝ)| ≤ 15000000 := by exact_mod_cast hn
  have hx : |x| ≤ 1/5000000 := by
    unfold x unit
    rw [abs_div,abs_mul,abs_div,abs_of_pos pi_pos]
    norm_num
    nlinarith [pi_lt_d2,abs_nonneg (n:ℝ)]
  have err : |x-y| ≤ 1/10^27 := by
    rw [show x-y=(n:ℝ)*((π/5000000)/67108864-(P0:ℝ)/Q) by unfold x y unit;ring,abs_mul]
    apply le_trans (mul_le_mul v (show |(π/5000000)/67108864-(P0:ℝ)/Q| ≤ 4/10^35 by
      rw [abs_le]; norm_num [Q,P0]; constructor <;> linarith [pi_gt_d20,pi_lt_d20])
      (abs_nonneg _) (by norm_num))
    norm_num
  have xy : |x+y| ≤ 1/1000000 := by
    rw [abs_le] at hx err ⊢
    constructor <;> linarith
  have sq : |x^2-y^2| ≤ 1/10^33 := by
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul xy err (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h := cos_bound (show |x| ≤ 1 by linarith)
  have a := pow_le_pow_left₀ (abs_nonneg x) hx 4
  have b := rounding (S*(n*P0)^2) (2*Q^2) (by decide +kernel)
  push_cast at b
  rw [show (S:ℝ)*(n*P0)^2/(2*(Q:ℝ)^2) = S*y^2/2 by unfold y;ring] at b
  change |(start n:ℝ)-S*cos x| ≤ 100
  unfold start
  rw [Int.cast_sub]
  rw [abs_le] at b h sq ⊢
  norm_num only [S,Int.cast_ofNat] at b ⊢
  constructor <;> linarith


theorem estimate (n : ℤ) (hn : |n| ≤ 15000000) (k : ℕ) :
    |go n k| ≤ S ∧
    |(go n k:ℝ)-S*cos (2^k*(n*unit/67108864))| ≤ 101*4^k-1 := by
  have p : 0 < S := by decide
  have r : (0:ℝ) < S := by exact_mod_cast p
  induction k with
  | zero =>
    simp only [go,pow_zero,one_mul]
    refine ⟨?_,by norm_num; exact init n hn⟩
    have h := Int.ediv_nonneg (show (0:ℤ) ≤ S*(n*P0)^2 by positivity)
      (show (0:ℤ) ≤ 2*Q^2 by positivity)
    have e : S*(n*P0)^2/(2*Q^2) ≤ S := by
      apply Int.ediv_le_of_le_mul (by decide)
      apply mul_le_mul_of_nonneg_left _ p.le
      rw [mul_pow]
      apply le_trans (mul_le_mul_of_nonneg_right (show n^2 ≤ 15000000^2 by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg n) hn _) (sq_nonneg P0))
      decide +kernel
    unfold start
    rw [abs_le]
    omega
  | succ k ih =>
    let a := go n k
    let x := (2:ℝ)^k*(n*unit/67108864)
    have u : |a| ≤ S := ih.1
    have m := Int.ediv_nonneg (show 0 ≤ 2*a^2 by positivity) p.le
    have j : 2*a^2/S ≤ 2*S := by
      apply Int.ediv_le_of_le_mul p
      rw [mul_assoc,← pow_two,← sq_abs a]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg a) u _) (by decide)
    rw [go,pow_succ',mul_assoc]
    refine ⟨show |2*a^2/S-S| ≤ S by rw [abs_le]; omega,?_⟩
    have v : |(a:ℝ)| ≤ S := by exact_mod_cast u
    have t : |(a:ℝ)+S*cos x| ≤ 2*S := by
      have w := mul_le_mul_of_nonneg_left (abs_cos_le_one x) r.le
      rw [abs_le] at v ⊢
      have z := mul_le_mul_of_nonneg_left (neg_one_le_cos x) r.le
      have y := mul_le_mul_of_nonneg_left (cos_le_one x) r.le
      constructor <;> linarith
    have b := mul_le_mul (show |(a:ℝ)-S*cos x| ≤ 101*4^k-1 from ih.2) t
      (abs_nonneg _) ((abs_nonneg _).trans ih.2)
    rw [← abs_mul,mul_comm (_-_) (_+_),← sq_sub_sq] at b
    have c := rounding (2*a^2) S p
    push_cast at c
    have f := mul_le_mul_of_nonneg_left (abs_le.mp c).1 r.le
    have g := mul_le_mul_of_nonneg_left (abs_le.mp c).2 r.le
    rw [mul_sub,mul_div_cancel₀ _ r.ne'] at f g
    change |((2*a^2/S-S:ℤ):ℝ)-S*cos (2*x)| ≤ _
    rw [Int.cast_sub,cos_two_mul,pow_succ (4:ℝ) k,abs_le]
    rw [abs_le] at b
    constructor <;> apply le_of_mul_le_mul_left _ r <;> linarith only [b,f,g,r]

theorem approx (n : ℤ) (hn : |n| ≤ 15000000) :
    |(C n:ℝ)-S*cos (n*unit)| ≤ E := by
  have h := (estimate n hn 26).2
  rw [show (2:ℝ)^26*(n*unit/67108864)=n*unit by ring] at h
  exact h.trans (by norm_num [E])
#print axioms approx
end DiskCover.Plantri.Grid
