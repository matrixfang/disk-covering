import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Gap
namespace DiskCover.Gap24
set_option maxHeartbeats 3000000
noncomputable section
abbrev I := Fin 24
def left : Fin 5 → I := ![23,18,14,0,20]
def right : Fin 5 → I := ![18,14,0,20,23]
def midP (a b : P) : P := ((a.1+b.1)/2,(a.2+b.2)/2)
def meetP (a b : P) (s : ℝ) : P :=
  let t := Real.sqrt (s/d a b - 1/4)
  ((a.1+b.1)/2-t*(b.2-a.2),(a.2+b.2)/2+t*(b.1-a.1))
def points (c : Layout 24) (s : ℝ) (k : Fin 5) := meetP (c (left k)) (c (right k)) s
def adjacent (i j : I) := ∃ k, (i = left k ∧ j = right k) ∨ (i = right k ∧ j = left k)
instance (i j : I) : Decidable (adjacent i j) := by unfold adjacent; infer_instance

variable {a b p q o : P} {s : ℝ}
theorem hit (lo : 0 < d a b) (hi : d a b < 4*s) :
    d (meetP a b s) a = s ∧ d (meetP a b s) b = s := by
  have h : 0 ≤ s/d a b - 1/4 := sub_nonneg.mpr ((le_div_iff₀ lo).mpr (by linarith))
  have e := Real.sq_sqrt h
  have t := congrArg (fun x => x * d a b) e

  rw [sub_mul,div_mul_cancel₀ _ lo.ne'] at t
  unfold meetP
  constructor <;> unfold d at * <;> dsimp only <;> linarith

theorem uniqueHit (lo : 0 < d a b) (far : s < d (midP a b) o)
    (pa : d p a = s) (pb : d p b = s) (qa : d q a = s) (qb : d q b = s)
    (po : d p o ≤ s) (qo : d q o ≤ s) : p = q := by
  by_contra ne
  have dp : 0 < d p q := by
    unfold d
    by_cases h : p.1 = q.1
    · have h' : p.2 ≠ q.2 := fun e => ne (Prod.ext h e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  let x := p.1-q.1
  let y := p.2-q.2
  let u := p.1+q.1-a.1-b.1
  let v := p.2+q.2-a.2-b.2
  let r := b.1-a.1
  let t := b.2-a.2
  unfold d at *
  have e : x*r+y*t = 0 := by unfold x y r t; linarith
  have f : u*r+v*t = 0 := by unfold u v r t; linarith
  have g : x*u+y*v = 0 := by unfold x y u v; linarith
  have h : x*v-y*u = 0 := by
    apply (mul_eq_zero.mp (show ((a.1-b.1)^2+(a.2-b.2)^2)*(x*v-y*u) = 0 by
      unfold r t at e f
      linear_combination (v*(b.1-a.1)-u*(b.2-a.2))*e + (x*(b.2-a.2)-y*(b.1-a.1))*f)).resolve_left lo.ne'
  have hu : u = 0 := by
    have hh : 0 < x^2+y^2 := dp
    exact (mul_eq_zero.mp (show (x^2+y^2)*u = 0 by linear_combination x*g - y*h)).resolve_left hh.ne'
  have hv : v = 0 := by
    have hh : 0 < x^2+y^2 := dp
    exact (mul_eq_zero.mp (show (x^2+y^2)*v = 0 by linear_combination y*g + x*h)).resolve_left hh.ne'
  have m : midP a b = midP p q := by
    simp only [u,v] at hu hv
    apply Prod.ext <;> simp only [midP] <;> linarith
  rw [m] at far
  simp only [midP] at far
  linarith

theorem common (hp : d p a ≤ s) (hq : d p b ≤ s) : d a b ≤ 4*s := by
  unfold d at *
  linarith [sq_nonneg (2*p.1-a.1-b.1),sq_nonneg (2*p.2-a.2-b.2)]

theorem concrete (c : Layout 24) (hs : 0 < s) (cov : Covers c s)
    (inside : ∀ x, d x (c 19) ≤ s → sq x < 1)
    (edges : ∀ i j, i ≠ 19 → j ≠ 19 → i ≠ j → d (c 19) (c i) ≤ 4*s →
      d (c 19) (c j) ≤ 4*s → d (c i) (c j) ≤ 4*s → adjacent i j)
    (data : ∀ k, 0 < d (c (left k)) (c (right k)) ∧ d (c (left k)) (c (right k)) < 4*s ∧
      s < d (midP (c (left k)) (c (right k))) (c 19) ∧ d (points c s k) (c 19) ≤ s)
    (z : P) : Covers (replace c z) s ↔ ∀ k, d (points c s k) z ≤ s := by
  have ok : ∀ k, left k ≠ 19 ∧ right k ≠ 19 ∧ ∀ i, i ≠ left k → i ≠ right k →
      ¬ (adjacent (left k) i ∧ adjacent (right k) i) := by decide +kernel
  apply five _ hs cov inside
  · intro k
    obtain ⟨lo,hi,_,old⟩ := data k
    obtain ⟨ha,hb⟩ := hit lo hi
    let x := points c s k
    let a := c (left k)
    let b := c (right k)
    change d x a = s at ha
    change d x b = s at hb
    have side (i : I) (h : i ≠ 19) (t : d x (c i) ≤ s) : i = left k ∨ i = right k := by
      by_contra! e
      exact (ok k).2.2 i e.1 e.2
        ⟨edges _ _ (ok k).1 h e.1.symm (common old ha.le) (common old t) (common ha.le t),
         edges _ _ (ok k).2.1 h e.2.symm (common old hb.le) (common old t) (common hb.le t)⟩
    refine ⟨inside _ old,?_,x-midP a b,?_,?_⟩
    · intro i h
      by_contra! t
      rcases side i h t.le with rfl|rfl
      · exact t.ne ha
      · exact t.ne hb
    · change d a b < 4*s at hi

      simp only [sq,midP,Prod.fst_sub,Prod.snd_sub]
      unfold d at ha hb hi
      linarith
    intro i h
    change d a b < 4*s at hi
    change 0 ≤ dot (x-c i) (x-midP a b)
    rcases side i h.1 h.2.le with rfl|rfl <;>
      simp only [dot,midP,Prod.fst_sub,Prod.snd_sub] <;>
      unfold d at ha hb hi <;> dsimp only [a,b] at * <;> linarith
  intro x old _ i j ne hi hj
  have e := edges i j hi.1 hj.1 ne (common old hi.2.le) (common old hj.2.le) (common hi.2.le hj.2.le)
  obtain ⟨k,hk⟩ := e
  obtain ⟨lo,lt,far,t⟩ := data k
  obtain ⟨ha,hb⟩ := hit lo lt
  refine ⟨k,?_⟩
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact uniqueHit lo far hi.2 hj.2 ha hb old t
  · exact uniqueHit lo far hj.2 hi.2 ha hb old t
#print axioms concrete
end
end DiskCover.Gap24


