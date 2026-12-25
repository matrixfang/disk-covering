import DiskCovering.Geometry.Reduction
import Mathlib.Tactic.NormNum

namespace DiskCover.Rational
abbrev Point := ℚ × ℚ
variable {n : ℕ}

def norm2 (p : Point) := p.1^2 + p.2^2
def det (p q : Point) := p.1*q.2-p.2*q.1
def inner (p q : Point) := p.1*q.1+p.2*q.2
def normal (p : Point) : Point := (-p.2,p.1)
def rhs (p q : Point) := (norm2 q - norm2 p) * (1/2)
def cmp (u v w : ℚ) : Prop :=
  (0 ≤ v ∧ (u ≤ 0 ∨ u^2 ≤ v^2*w)) ∨
  (v < 0 ∧ u ≤ 0 ∧ v^2*w ≤ u^2)

instance (u v w : ℚ) : Decidable (cmp u v w) := by unfold cmp; infer_instance

def line (c : Fin n → Point) (s : ℚ) (a : Point) (b : ℚ) : Prop :=
  0 < norm2 a → b^2 ≤ norm2 a → ∀ sign : Bool, ∃ i,
    cmp (norm2 a * (1 + norm2 (c i) - s) - 2*b*inner a (c i))
      (2*(if sign then (1:ℚ) else -1)*det a (c i)) (norm2 a - b^2)

instance (c : Fin n → Point) (s : ℚ) (a : Point) (b : ℚ) : Decidable (line c s a b) := by
  unfold line
  infer_instance

def meet (c : Fin n → Point) (s : ℚ) (a b : Point) (u v : ℚ) : Prop :=
  let w := det a b
  let q : Point := (u*b.2-v*a.2,v*a.1-u*b.1)
  w ≠ 0 → norm2 q < w^2 → ∃ i, (q.1-w*(c i).1)^2+(q.2-w*(c i).2)^2 ≤ s*w^2

instance (c : Fin n → Point) (s : ℚ) (a b : Point) (u v : ℚ) :
    Decidable (meet c s a b u v) := by unfold meet; dsimp only; infer_instance

def tests (c : Fin n → Point) (s : ℚ) : Prop :=
  line c s (normal (1,0)) 0 ∧
  (∀ i, line c s (normal (c i)) 0) ∧
  (∀ i j, i < j → line c s (c j - c i) (rhs (c i) (c j))) ∧
  (∀ i j k, i < j → j < k →
    meet c s (c j - c i) (c k - c i) (rhs (c i) (c j)) (rhs (c i) (c k)))

instance (c : Fin n → Point) (s : ℚ) : Decidable (tests c s) := by
  unfold tests
  infer_instance

def check (c : Fin n → Point) (s : ℚ) : Bool := decide (tests c s)
noncomputable def lift (p : Point) : P := (p.1,p.2)

private theorem line_cast (c : Fin n → Point) (s : ℚ) (a : Point) (b : ℚ) :
    chord (lift ∘ c) s (lift a) b ↔ line c s a b := by
  simp only [chord, line, lift, sq, norm2, dot, inner, cross, det, Function.comp_apply,
    radicalLE, cmp, Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true]
  norm_cast

private theorem meet_cast (c : Fin n → Point) (s : ℚ) (a b : Point) (u v : ℚ) :
    vertex (lift ∘ c) s (lift a) (lift b) u v ↔ meet c s a b u v := by
  simp only [vertex,meet,num,scaled,lift,sq,norm2,cross,det,Function.comp_apply]
  norm_cast

theorem check_iff [NeZero n] (c : Fin n → Point) (s : ℚ) :
    check c s = true ↔ Covers (lift ∘ c) s := by
  rw [covers_iff_tests,check,decide_eq_true_eq]
  have per (p : Point) : perp (lift p) = lift (normal p) := by simp [perp,lift,normal]
  have sub (p q : Point) : lift p - lift q = lift (p-q) := by
    ext <;> simp [lift]
  have off (p q : Point) : offset (lift p) (lift q) = rhs p q := by
    simp [offset,lift,sq,rhs,norm2]
  have base : perp axis = lift (normal (1,0)) := by simp [axis,perp,lift,normal]
  have zero : (0 : ℝ) = ((0 : ℚ) : ℝ) := by simp
  simp only [Tests, tests, Function.comp_apply, base, per, sub, off,
    zero, line_cast, meet_cast]

end DiskCover.Rational

#print axioms DiskCover.Rational.check_iff
