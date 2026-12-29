import E23Remainder

namespace Cover23.Newton.Quad
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- A coefficient has separate interpretations so evaluation unfolds to F by rfl.
inductive Weight where
  | pos | neg | dbl

def coeff : Weight → ℝ
  | .pos => 1
  | .neg => -1
  | .dbl => -2

def intCoeff : Weight → ℤ
  | .pos => 1
  | .neg => -1
  | .dbl => -2

@[simp] theorem castCoeff (a : Weight) : (intCoeff a : ℝ) = coeff a := by
  cases a <;> norm_num [intCoeff, coeff]

inductive Atom where
  | c (a : Weight)
  | l (a : Weight) (j : I)
  | q (a : Weight) (j k : I)

def value (x : Z) : Atom → ℝ
  | .c a => coeff a
  | .l a j => coeff a * x j
  | .q a j k => coeff a * x j * x k

def scaled : Atom → ℤ
  | .c a => intCoeff a * 10^176
  | .l a j => intCoeff a * numerator j * 10^88
  | .q a j k => intCoeff a * numerator j * numerator k

theorem scale_value (t : Atom) :
    value mid t * 10^176 = (scaled t : ℝ) := by
  cases t <;> simp only [value, scaled, mid,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,castCoeff] <;> ring

-- Subtract one derivative coefficient from the proposed integer row.
def shift (j : I) (d : ℤ) : Row → Row
  | [] => [(j,-d)]
  | (k,c)::r => if j = k then (k,c-d)::r else (k,c)::shift j d r

theorem shift_ok (y : Z) (j : I) (d : ℤ) (r : Row) :
    evalR y (shift j d r) = evalR y r - d / (10:ℝ)^88 * y j := by
  induction r with
  | nil => simp [shift,evalR]; ring
  | cons a r ih =>
    obtain ⟨k,c⟩ := a
    by_cases e : j=k
    · subst j; simp [shift,evalR]; ring
    simp [shift,e,evalR,ih]; ring

def takeD (r : Row) : Atom → Row
  | .c _ => r
  | .l a j => shift j (intCoeff a * 10^88) r
  | .q a j k => shift k (intCoeff a * numerator j) (shift j (intCoeff a * numerator k) r)

theorem atom_bound {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (r : Row) (t : Atom) :
    |value x t - value z t - evalR (x-z) r + evalR (x-z) (takeD r t)| ≤
      4 / 10^65 * ‖x-z‖ := by
  cases t with
  | c => simp [value,takeD]
  | l a j =>
    simp only [value,takeD,shift_ok,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,castCoeff,Pi.sub_apply]
    rw [show coeff a*x j - coeff a*z j - evalR (x-z) r +
        (evalR (x-z) r - coeff a * 10^88 / 10^88 * (x j-z j)) = 0 by ring,abs_zero]
    positivity
  | q a j k =>
    have e := term_error hx hz j k
    unfold mid at e
    simp only [value,takeD,shift_ok,Int.cast_mul,castCoeff,Pi.sub_apply]
    cases a <;> simp only [coeff] <;> rw [abs_le] <;>
      constructor <;> linarith only [abs_le.mp e,norm_nonneg (x-z)]

inductive Poly where
  | single (t : Atom)
  | add (p : Poly) (t : Atom)

def run (x : Z) : Poly → ℝ
  | .single t => value x t
  | .add p t => run x p + value x t

def total : Poly → ℤ
  | .single t => scaled t
  | .add p t => total p + scaled t

def count : Poly → ℕ
  | .single _ => 1
  | .add p _ => count p + 1

def rest (r : Row) : Poly → Row
  | .single t => takeD r t
  | .add p t => takeD (rest r p) t

theorem scaled_ok (p : Poly) : run mid p * 10^176 = (total p : ℝ) := by
  induction p with
  | single t => exact scale_value t
  | add p t ih => simp only [run,total,add_mul,ih,scale_value,Int.cast_add]

theorem error_sum {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (r : Row) (p : Poly) :
    |run x p - run z p - evalR (x-z) r + evalR (x-z) (rest r p)| ≤
      (count p : ℝ) * (4 / 10^65 * ‖x-z‖) := by
  induction p with
  | single t => simpa [run,rest,count] using atom_bound hx hz r t
  | add p t ih =>
    simp only [run,rest,count,Nat.cast_add,Nat.cast_one]
    have h := atom_bound hx hz (rest r p) t
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp ih]

def check (p : Poly) (r : Row) : Bool :=
  decide (|total p| ≤ 10^101 ∧ count p ≤ 100) && (rest r p).all (fun a => a.2 == 0)

theorem zeroRow (v : Z) (r : Row) (h : r.all (fun a => a.2 == 0)) : evalR v r = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨i,c⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [evalR,h.1,ih h.2]

def Accurate (i : I) : Prop :=
  |F mid i| ≤ 1/10^75 ∧ ∀ {x z : Z}, x ∈ box → z ∈ box →
    |F x i - F z i - J (x-z) i| ≤ 1/10^55 * ‖x-z‖

theorem sound (i : I) (p : Poly) (same : ∀ x, F x i = run x p)
    (h : check p (jac i)) : Accurate i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · rw [same]
    have b : |(total p : ℝ)| ≤ 10^101 := by exact_mod_cast h.1.1
    rw [← scaled_ok,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10^176)] at b
    linarith
  intro x z hx hz
  rw [same,same]
  change |run x p - run z p - evalR (x-z) (jac i)| ≤ _
  have e := error_sum hx hz (jac i) p
  rw [zeroRow _ _ h.2,add_zero] at e
  have c : (count p : ℝ) ≤ 100 := by exact_mod_cast h.1.2
  exact e.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end
end Cover23.Newton.Quad
