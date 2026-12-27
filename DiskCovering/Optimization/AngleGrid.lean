import DiskCovering.Optimization.CosineBounds
import DiskCovering.Optimization.Projection
import DiskCovering.Reduction.DualBoundary
import Mathlib.Tactic.LinearCombination

namespace DiskCover.Plantri.Grid
open Real
noncomputable section
set_option maxHeartbeats 1600000

theorem sector {a x b : ℝ} (u v k : ℝ) (lo : a ≤ x) (hi : x ≤ b) (width : b-a < π)
    (pos : 0 ≤ k) (left : k ≤ u*cos a+v*sin a) (right : k ≤ u*cos b+v*sin b) :
    k ≤ u*(pt x).1 + v*(pt x).2 := by
  rcases lo.eq_or_lt with rfl|_
  · exact left
  have p := sin_pos_of_pos_of_lt_pi (show 0 < b-a by linarith) width
  have t := mul_le_mul_of_nonneg_right left
    (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b-x) (by linarith))
  have r := mul_le_mul_of_nonneg_right right
    (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x-a) (by linarith))
  have h : sin (b-a) ≤ sin (b-x)+sin (x-a) := by
    rw [show b-a=(b-x)+(x-a) by ring,sin_add]
    have y := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b-x) (by linarith)
    have z := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x-a) (by linarith)
    nlinarith [cos_le_one (x-a),cos_le_one (b-x)]
  have u' := mul_le_mul_of_nonneg_left h pos
  apply le_of_mul_le_mul_right _ p
  simp only [sin_sub,pt] at t r u' ⊢
  linarith only [t,r,u']

theorem cosUpper (n : ℤ) (hn : |n| ≤ 15000000) (a : ℤ)
    (chk : (C n + E)*10000 ≤ a*S) : cos (n*unit) ≤ a/10000 := by
  have h := (abs_le.mp (approx n hn)).1
  have c : ((C n:ℝ)+E)*10000 ≤ a*(S:ℝ) := by exact_mod_cast chk
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S])
  linarith

def EndOK (n x y k : ℤ) : Prop :=
  |n| ≤ 15000000 ∧ |2500000-n| ≤ 15000000 ∧
  k*S ≤ x*C n+y*C (2500000-n)-(|x|+|y|)*E
instance (n x y k : ℤ) : Decidable (EndOK n x y k) := by unfold EndOK; infer_instance

def intLeBool (a b : ℤ) : Bool :=
  match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

theorem intLeBool_iff (a b : ℤ) : intLeBool a b = true ↔ a ≤ b := by
  unfold intLeBool
  rw [← Int.sub_nonneg]
  cases b - a with
  | ofNat n => simp [Int.natCast_nonneg n]
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    exact Int.not_le.mpr (Int.negSucc_lt_zero n)

def intLtBool (a b : ℤ) : Bool := intLeBool (a + 1) b

theorem intLtBool_iff (a b : ℤ) : intLtBool a b = true ↔ a < b :=
  (intLeBool_iff (a + 1) b).trans Int.add_one_le_iff

def intEqBool : ℤ → ℤ → Bool
  | .ofNat x, .ofNat y => Nat.beq x y
  | .negSucc x, .negSucc y => Nat.beq x y
  | _, _ => false

theorem intEqBool_iff (a b : ℤ) : intEqBool a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEqBool, Nat.beq_eq]

def endOKBool (n x y k : ℤ) : Bool :=
  intLeBool (n.natAbs : ℤ) 15000000 &&
  intLeBool ((2500000 - n).natAbs : ℤ) 15000000 &&
  intLeBool (k * S) (x * C n + y * C (2500000 - n) - ((x.natAbs : ℤ) + (y.natAbs : ℤ)) * E)

theorem endOKBool_iff (n x y k : ℤ) : endOKBool n x y k = true ↔ EndOK n x y k := by
  simp only [endOKBool, EndOK, Bool.and_eq_true, intLeBool_iff, Int.natCast_natAbs, and_assoc]

def endOKScaledBool (b n x y k : ℤ) : Bool :=
  intLeBool (n.natAbs : ℤ) 15000000 &&
  intLeBool ((2500000 - n).natAbs : ℤ) 15000000 &&
  intLeBool (k * S) (b * (x * C n + y * C (2500000 - n) - ((x.natAbs : ℤ) + (y.natAbs : ℤ)) * E))

theorem endOKScaledBool_iff {b : ℤ} (hb : 0 ≤ b) (n x y k : ℤ) :
    endOKScaledBool b n x y k = true ↔ EndOK n (b * x) (b * y) k := by
  have hx : ((b * x).natAbs : ℤ) = b * (x.natAbs : ℤ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_mul, abs_of_nonneg hb]
  have hy : ((b * y).natAbs : ℤ) = b * (y.natAbs : ℤ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_mul, abs_of_nonneg hb]
  have hrhs : b * (x * C n + y * C (2500000 - n) - ((x.natAbs : ℤ) + (y.natAbs : ℤ)) * E) =
      (b * x) * C n + (b * y) * C (2500000 - n) -
        (((b * x).natAbs : ℤ) + ((b * y).natAbs : ℤ)) * E := by
    rw [hx, hy]; ring
  simp only [endOKScaledBool, Bool.and_eq_true, intLeBool_iff, hrhs]
  simp only [EndOK, Int.natCast_natAbs, and_assoc]

theorem endPt {n x y k : ℤ} (h : EndOK n x y k) :
    (k:ℝ) ≤ x*cos (n*unit)+y*sin (n*unit) := by
  have one (a w : ℤ) (m : |a| ≤ 15000000) :
      w*(C a:ℝ)-|(w:ℝ)| * E ≤ w*(S*cos (a*unit)) := by
    have z := mul_le_mul_of_nonneg_left (approx a m) (abs_nonneg (w:ℝ))
    rw [← abs_mul] at z
    linarith only [(abs_le.mp z).2]
  have z := one (2500000-n) y h.2.1
  rw [show ((2500000-n:ℤ):ℝ)*unit = π/2 - n*unit by push_cast; unfold unit; ring,cos_pi_div_two_sub] at z
  have r : (k:ℝ)*S ≤ x*(C n:ℝ)+y*(C (2500000-n):ℝ)-(|(x:ℝ)|+|(y:ℝ)|)*E := by
    exact_mod_cast h.2.2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S])
  linarith only [r,z,one n x h.1]

def B (a b : ℝ) (n : ℤ) := b-a ≤ n*unit
theorem link {a b c : ℝ} {m n : ℤ} (p : B a b m) (q : B b c n) : B a c (m+n) := by
  unfold B at *
  push_cast
  linarith

theorem support {a b : ℝ} {u v : ℤ} (x y k : ℤ)
    (lo : B b a u) (hi : B a b v)
    (h : u+v < 5000000 ∧ 0 ≤ k ∧ EndOK (-u) x y k ∧ EndOK v x y k) :
    (k:ℝ) ≤ x*(pt (b-a)).1+y*(pt (b-a)).2 := by
  apply sector _ _ _ _ _ _ _ (endPt h.2.2.1) (endPt h.2.2.2)
  · unfold B at lo; push_cast; linarith
  · exact hi
  · have t : (u:ℝ)+v < 5000000 := by exact_mod_cast h.1
    push_cast
    unfold unit
    nlinarith [mul_lt_mul_of_pos_right t pi_pos]
  exact_mod_cast h.2.1

theorem fallback (x y k : ℤ) (a : ℝ)
    (h : k ≤ 0 ∧ x^2+y^2 ≤ k^2) :
    (k:ℝ) ≤ x*(pt a).1+y*(pt a).2 := by
  have p : (k:ℝ) ≤ 0 := by exact_mod_cast h.1
  have c : (x:ℝ)^2+(y:ℝ)^2 ≤ (k:ℝ)^2 := by exact_mod_cast h.2
  have e := congrArg (fun z => ((x:ℝ)^2+(y:ℝ)^2)*z) (sin_sq_add_cos_sq a)
  simp only [pt]
  nlinarith only [p,c,e,sq_nonneg ((x:ℝ)*sin a-y*cos a)]

theorem cut {a b : ℝ} (k : ℤ) (h : B a b k → False) : B b a (-k) := by
  unfold B at *
  push_cast
  by_contra! q; apply h; linarith

theorem zero (a : ℝ) : B a a 0 := by simp [B]

theorem wrapB {a b c : ℝ} (k : ℤ) (e : c = b+2*Real.pi)
    (h : B a c k) : B a b (k-10000000) := by
  unfold B unit at *
  push_cast
  linarith

theorem close_angle {p : P} {a : ℝ} (one : sq p = 1)
    (close : d p (pt a) ≤ 1/1000000) :
    ∃ t, pt t = p ∧ |t-a| ≤ 100000*unit := by
  let u := cos a*p.1+sin a*p.2
  let v := cos a*p.2-sin a*p.1
  have sum : u^2+v^2=1 := by
    unfold u v
    unfold sq at one
    linear_combination (p.1^2+p.2^2)*cos_sq_add_sin_sq a + one
  have hu : 9999/10000 ≤ u := by
    unfold d pt at close; dsimp at close
    unfold sq at one
    unfold u
    linarith [cos_sq_add_sin_sq a]
  have eq := cos_arccos (show -1 ≤ u by linarith) (show u ≤ 1 by nlinarith [sq_nonneg v])
  have small : arccos u ≤ 100000*unit := by
    by_contra! h
    have m := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 100000*unit by unfold unit; positivity)
      (arccos_le_pi u) h
    have b := cosUpper 100000 (by decide) 9990 (by decide +kernel)
    norm_num at b
    linarith
  have sv : sin (arccos u)^2 = v^2 := by linarith [sin_sq_add_cos_sq (arccos u),congrArg (· ^ 2) eq]
  have ang : ∃ b, cos b=u ∧ sin b=v ∧ |b| ≤ 100000*unit := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sv with h|h
    · exact ⟨_,eq,h,by rwa [abs_of_nonneg (arccos_nonneg _)]⟩
    exact ⟨-arccos u,by rwa [cos_neg],by rw [sin_neg,h,neg_neg],by rwa [abs_neg,abs_of_nonneg (arccos_nonneg _)]⟩
  obtain ⟨b,h,k,l⟩ := ang
  refine ⟨a+b,?_,by simpa using l⟩
  ext <;> simp only [pt,cos_add,sin_add,h,k,u,v]
  · linear_combination p.1 * cos_sq_add_sin_sq a
  · linear_combination p.2 * cos_sq_add_sin_sq a

theorem arc_inside {a b s : ℝ} {c : P} (len : b-a < π) (cap : s ≤ 1)
    (ha : d (pt a) c ≤ s) (hb : d (pt b) c ≤ s) :
    ∀ t ∈ Set.Icc a b, d (pt t) c ≤ s := by
  intro t ht
  have draw (x : ℝ) : d (pt x) c = 1+sq c-2*(c.1*cos x+c.2*sin x) := by
    simp only [pt,d,sq]
    linarith [cos_sq_add_sin_sq x]
  rw [draw] at ha hb ⊢
  have h := sector c.1 c.2 ((1+sq c-s)/2) ht.1 ht.2 len
    (by have : 0 ≤ sq c := by unfold sq; positivity
        linarith) (by linarith) (by linarith)
  simp only [pt] at h
  linarith

theorem near_cos (n a : ℤ) (hn : |n| ≤ 15000000)
    (check : |C n * 10000000 - a * S| + E * 10000000 ≤ S*2) :
    |cos (n*unit) - a/10000000| ≤ 2/10000000 := by
  have v : |(C n:ℝ)*10000000 - a * (S:ℝ)| + E * (10000000:ℝ) ≤ (S:ℝ)*2 := by exact_mod_cast check
  rw [abs_le]
  have y := abs_le.mp (approx n hn)
  have g := abs_le.mp (show |(C n:ℝ)*10000000 - a * (S:ℝ)| ≤ (S:ℝ)*2 - E*10000000 by linarith)
  constructor <;> apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S]) <;> linarith

theorem near_sin (n a : ℤ) (hn : |2500000-n| ≤ 15000000)
    (check : |C (2500000-n) * 10000000 - a * S| + E * 10000000 ≤ S*2) :
    |sin (n*unit) - a/10000000| ≤ 2/10000000 := by
  have f := near_cos _ _ hn check
  rw [show ((2500000-n:ℤ):ℝ)*unit = π/2-n*unit by push_cast; unfold unit; ring,cos_pi_div_two_sub] at f
  exact f

theorem near_sq {x y a b : ℝ} (u : |x-a| ≤ 2/10000000) (v : |y-b| ≤ 2/10000000) :
    (x-y)^2 ≤ (|a-b|+4/10000000)^2 := by
  have q : |x-y| ≤ |a-b|+4/10000000 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp u,abs_le.mp v,le_abs_self (a-b),neg_le_abs (a-b)]
  simpa using pow_le_pow_left₀ (abs_nonneg _) q 2

end
end DiskCover.Plantri.Grid
