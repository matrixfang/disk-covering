import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DiskCover.Plantri.Grid
open Real
set_option maxHeartbeats 1400000

def S : ℤ := 1000000000000000000
def P0 : ℤ := 314159265358979323846
def Q : ℤ := 256000000000000000000000000000
def D2 : ℤ := 65536000000000000000000000000000000000000
noncomputable def unit : ℝ := π / 5000000

def start (n : ℤ) : ℤ :=
  let np := n * P0
  let u := (np * np) / D2
  S - (u * (360 * S * S - u * (30 * S - u))) / (720 * S * S)

def step (v : ℤ) : ℤ := (2 * (v * v)) / S - S

def go (n : ℤ) : ℕ → ℤ
  | 0 => start n
  | k + 1 => step (go n k)

def C (n : ℤ) := go n 9
def E : ℤ := 1310720

private theorem q2_eq : Q ^ 2 = S * D2 := by decide
private theorem step_eq (v : ℤ) : step v = 2 * v ^ 2 / S - S := by
  simp only [step, pow_two]

theorem rounding (a b : ℤ) (p : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a : ℝ) / b| ≤ 1 := by
  have h : (0 : ℝ) < b := by exact_mod_cast p
  have z : (a : ℝ) = (b : ℝ) * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a b).symm
  have l : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a p.ne'
  have u : ((a % b : ℤ) : ℝ) < b := by exact_mod_cast Int.emod_lt_of_pos a p
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ h <;>
    simp only [mul_sub, mul_div_cancel₀ _ h.ne'] <;> linarith

private lemma nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hp : ∀ t ≥ 0, 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t).deriv]; exact hp t (Set.mem_Ici.mp (interior_subset ht)))
  simpa [h0] using hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx

private lemma cos_deg6_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) ∧
    cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) ≤ x ^ 8 / 40320 := by
  have h4 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t := fun t ht =>
    nonneg_of_deriv (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - cos y) (by norm_num)
      (fun y => ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)).congr_deriv (by norm_num; ring))
      (fun y hy => sub_nonneg.mpr (sin_ge_sub_cube hy)) ht
  have h5 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t := fun t ht =>
    nonneg_of_deriv (f := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - sin y) (by norm_num)
      (fun y => ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)).congr_deriv (by norm_num; ring))
      h4 ht
  have h6 : ∀ t ≥ 0, 0 ≤ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht =>
    nonneg_of_deriv (f := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) (by norm_num)
      (fun y => ((hasDerivAt_cos y).sub ((((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)).sub
        ((hasDerivAt_pow 6 y).div_const 720))).congr_deriv (by norm_num; ring))
      h5 ht
  have h7 : ∀ t ≥ 0, 0 ≤ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht =>
    nonneg_of_deriv (f := fun y => sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)) (by norm_num)
      (fun y => ((hasDerivAt_sin y).sub ((((hasDerivAt_id y).sub
        ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub
        ((hasDerivAt_pow 7 y).div_const 5040))).congr_deriv (by norm_num; ring))
      h6 ht
  have h8 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - cos t :=
    fun t ht => nonneg_of_deriv
      (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - cos y) (by norm_num)
      (fun y => ((((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)).add
        ((hasDerivAt_pow 8 y).div_const 40320)).sub (hasDerivAt_cos y)).congr_deriv (by norm_num; ring))
      h7 ht
  exact ⟨h6 x hx, by linarith [h8 x hx]⟩

private lemma cos_deg6_bound (x : ℝ) :
    |(1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) - cos x| ≤ x ^ 8 / 40320 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨l, u⟩ := cos_deg6_nonneg hx
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨l, u⟩ := cos_deg6_nonneg (neg_nonneg.mpr hx)
    rw [cos_neg] at l u
    have e2 : (-x) ^ 2 = x ^ 2 := by ring
    have e4 : (-x) ^ 4 = x ^ 4 := by ring
    have e6 : (-x) ^ 6 = x ^ 6 := by ring
    have e8 : (-x) ^ 8 = x ^ 8 := by ring
    rw [e2, e4, e6] at l u
    rw [e8] at u
    rw [abs_le]; constructor <;> linarith

private lemma u_bounds (n : ℤ) (hn : |n| ≤ 15000000) :
    0 ≤ (n * P0) * (n * P0) / D2 ∧ (n * P0) * (n * P0) / D2 ≤ 350000000000000 := by
  constructor
  · exact Int.ediv_nonneg (mul_self_nonneg _) (by decide)
  · apply Int.ediv_le_of_le_mul (by decide)
    rw [← pow_two, mul_pow]
    have hn2 : n ^ 2 ≤ 15000000 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg n) hn 2
    exact le_trans (mul_le_mul_of_nonneg_right hn2 (sq_nonneg P0)) (by decide +kernel)

theorem init (n : ℤ) (hn : |n| ≤ 15000000) :
    |(start n : ℝ) - S * cos (n * unit / 512)| ≤ 4 := by
  let x : ℝ := n * unit / 512
  let y : ℝ := n * P0 / Q
  let u : ℤ := (n * P0) * (n * P0) / D2
  let z : ℝ := (u : ℝ) / S
  have hu := u_bounds n hn
  have hz0 : 0 ≤ z := by unfold z; exact div_nonneg (by exact_mod_cast hu.1) (by norm_num [S])
  have hz1 : z ≤ 1 / 2000 := by
    unfold z
    have h1 : (u : ℝ) ≤ 350000000000000 := by exact_mod_cast hu.2
    norm_num [S]; linarith
  have v : |(n : ℝ)| ≤ 15000000 := by exact_mod_cast hn
  have hx : |x| ≤ 1 / 50 := by
    unfold x unit
    rw [abs_div, abs_mul, abs_div, abs_of_pos pi_pos]
    norm_num
    nlinarith [pi_lt_d2, abs_nonneg (n : ℝ)]
  have hx2 : x ^ 2 ≤ 1 / 2500 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have err : |x - y| ≤ 1 / 10 ^ 20 := by
    rw [show x - y = (n : ℝ) * ((π / 5000000) / 512 - (P0 : ℝ) / Q) by unfold x y unit; ring, abs_mul]
    apply le_trans (mul_le_mul v (show |(π / 5000000) / 512 - (P0 : ℝ) / Q| ≤ 4 / 10 ^ 30 by
      rw [abs_le]; norm_num [Q, P0]; constructor <;> linarith [pi_gt_d20, pi_lt_d20])
      (abs_nonneg _) (by norm_num))
    norm_num
  have xy : |x + y| ≤ 1 / 20 := by
    rw [abs_le] at hx err ⊢
    constructor <;> linarith
  have sq_xy : |x ^ 2 - y ^ 2| ≤ 1 / 10 ^ 21 := by
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul xy err (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hD : (((n * P0) * (n * P0) : ℤ) : ℝ) / D2 = S * y ^ 2 := by
    have hq : (Q : ℝ) ^ 2 = (S : ℝ) * D2 := by exact_mod_cast q2_eq
    unfold y
    rw [div_pow, ← mul_div_assoc, hq, mul_div_mul_left _ _ (by norm_num [S] : (S : ℝ) ≠ 0)]
    push_cast; ring
  have ru : |(u : ℝ) - S * y ^ 2| ≤ 1 := by
    rw [← hD]
    exact rounding ((n * P0) * (n * P0)) D2 (by decide)
  have hzy : |z - y ^ 2| ≤ 1 / 10 ^ 18 := by
    unfold z
    rw [abs_le] at ru ⊢
    norm_num [S] at ru ⊢
    constructor <;> linarith
  have hzx : |z - x ^ 2| ≤ 11 / 10 ^ 19 := by
    rw [abs_le] at sq_xy hzy ⊢
    constructor <;> linarith
  have hpoly : |(1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720) -
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ 11 / 10 ^ 19 := by
    have hfac : (1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720) -
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) =
        -(z - x ^ 2) * (1 / 2 - (z + x ^ 2) / 24 + (z ^ 2 + z * x ^ 2 + x ^ 4) / 720) := by ring
    rw [hfac, abs_mul, abs_neg]
    have hmid : |1 / 2 - (z + x ^ 2) / 24 + (z ^ 2 + z * x ^ 2 + x ^ 4) / 720| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, hz0, hz1, hx2]
    exact (mul_le_mul hzx hmid (abs_nonneg _) (by linarith [abs_nonneg (z - x ^ 2)])).trans (by norm_num)
  have rstart := rounding (u * (360 * S * S - u * (30 * S - u))) (720 * S * S) (by decide)
  have hstart_alg : (S : ℝ) - (u * (360 * S * S - u * (30 * S - u)) : ℝ) / (720 * S * S : ℤ) =
      (S : ℝ) * (1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720) := by
    unfold z
    have hS0 : (S : ℝ) ≠ 0 := by norm_num [S]
    push_cast
    field_simp [hS0]
    ring
  have htaylor := cos_deg6_bound x
  have hx8 : x ^ 8 ≤ (1 / 50 : ℝ) ^ 8 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg x) hx 8
    have habs : x ^ 8 ≤ |x| ^ 8 := by rw [← abs_pow]; exact le_abs_self _
    exact habs.trans hpow
  have htaylorS : |(S : ℝ) * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) - S * cos x| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num [S] : (0 : ℝ) < S)]
    have hstep : (S : ℝ) * |(1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) - cos x| ≤
        (S : ℝ) * (x ^ 8 / 40320) :=
      mul_le_mul_of_nonneg_left htaylor (by norm_num [S])
    refine hstep.trans ?_
    norm_num [S] at hx8 ⊢
    linarith
  unfold start
  change |(((S - (u * (360 * S * S - u * (30 * S - u))) / (720 * S * S) : ℤ) : ℝ)) - S * cos x| ≤ 4
  rw [Int.cast_sub]
  rw [abs_le] at rstart hpoly htaylorS ⊢
  push_cast at rstart hstart_alg
  norm_num [S] at hstart_alg rstart hpoly htaylorS ⊢
  constructor <;> linarith

theorem estimate (n : ℤ) (hn : |n| ≤ 15000000) (k : ℕ) :
    |go n k| ≤ S ∧
    |(go n k : ℝ) - S * cos (2 ^ k * (n * unit / 512))| ≤ 5 * 4 ^ k - 1 := by
  have p : 0 < S := by decide
  have r : (0 : ℝ) < S := by exact_mod_cast p
  induction k with
  | zero =>
    simp only [go, pow_zero, one_mul]
    refine ⟨?_, by norm_num; exact init n hn⟩
    let u := (n * P0) * (n * P0) / D2
    have hu := u_bounds n hn
    change 0 ≤ u ∧ u ≤ 350000000000000 at hu
    have huS : u ≤ S := hu.2.trans (by decide)
    have h30 : 0 ≤ u * (30 * S - u) := mul_nonneg hu.1 (by linarith)
    have hinner_le : 360 * S * S - u * (30 * S - u) ≤ 720 * S * S := by
      have : 0 ≤ S * S := mul_self_nonneg S
      linarith
    have hinner_ge : 0 ≤ 360 * S * S - u * (30 * S - u) := by
      have : u * (30 * S - u) ≤ S * (30 * S) :=
        mul_le_mul huS (by linarith [hu.1]) (by linarith) p.le
      have : 0 ≤ S * S := mul_self_nonneg S
      linarith
    have hnum_nonneg : 0 ≤ u * (360 * S * S - u * (30 * S - u)) :=
      mul_nonneg hu.1 hinner_ge
    have hdiv_nonneg : 0 ≤ (u * (360 * S * S - u * (30 * S - u))) / (720 * S * S) :=
      Int.ediv_nonneg hnum_nonneg (by decide)
    have hdiv_le : (u * (360 * S * S - u * (30 * S - u))) / (720 * S * S) ≤ S := by
      apply Int.ediv_le_of_le_mul (by decide)
      exact (mul_le_mul huS hinner_le hinner_ge p.le).trans_eq (mul_comm S (720 * S * S))
    change |S - (u * (360 * S * S - u * (30 * S - u))) / (720 * S * S)| ≤ S
    rw [abs_le]; omega
  | succ k ih =>
    let a := go n k
    let x := (2 : ℝ) ^ k * (n * unit / 512)
    have u : |a| ≤ S := ih.1
    have m := Int.ediv_nonneg (show 0 ≤ 2 * a ^ 2 by positivity) p.le
    have j : 2 * a ^ 2 / S ≤ 2 * S := by
      apply Int.ediv_le_of_le_mul p
      rw [mul_assoc, ← pow_two, ← sq_abs a]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg a) u _) (by decide)
    rw [go, step_eq, pow_succ' (2 : ℝ) k, mul_assoc]
    refine ⟨show |2 * a ^ 2 / S - S| ≤ S by rw [abs_le]; omega, ?_⟩
    have v : |(a : ℝ)| ≤ S := by exact_mod_cast u
    have t : |(a : ℝ) + S * cos x| ≤ 2 * S := by
      rw [abs_le] at v ⊢
      have z := mul_le_mul_of_nonneg_left (neg_one_le_cos x) r.le
      have y := mul_le_mul_of_nonneg_left (cos_le_one x) r.le
      constructor <;> linarith
    have b := mul_le_mul (show |(a : ℝ) - S * cos x| ≤ 5 * 4 ^ k - 1 from ih.2) t
      (abs_nonneg _) ((abs_nonneg _).trans ih.2)
    rw [← abs_mul, mul_comm (_ - _) (_ + _), ← sq_sub_sq] at b
    have c := rounding (2 * a ^ 2) S p
    push_cast at c
    have f := mul_le_mul_of_nonneg_left (abs_le.mp c).1 r.le
    have g := mul_le_mul_of_nonneg_left (abs_le.mp c).2 r.le
    rw [mul_sub, mul_div_cancel₀ _ r.ne'] at f g
    change |((2 * a ^ 2 / S - S : ℤ) : ℝ) - S * cos (2 * x)| ≤ _
    rw [Int.cast_sub, cos_two_mul, pow_succ (4 : ℝ) k, abs_le]
    rw [abs_le] at b
    constructor <;> apply le_of_mul_le_mul_left _ r <;> linarith only [b, f, g, r]

theorem approx (n : ℤ) (hn : |n| ≤ 15000000) :
    |(C n : ℝ) - S * cos (n * unit)| ≤ E := by
  have h := (estimate n hn 9).2
  rw [show (2 : ℝ) ^ 9 * (n * unit / 512) = n * unit by ring] at h
  exact h.trans (by norm_num [E])

end DiskCover.Plantri.Grid
