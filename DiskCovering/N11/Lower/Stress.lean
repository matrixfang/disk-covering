import DiskCovering.N11.Lower.Zone
namespace DiskCover.Plantri.Grid
open Finset Real
noncomputable section

/-- Twice the inward component of a displacement, measured against the reference vector. -/
def loss (a b : P) := -2*dot a (b-a)

theorem loss_eq (a b : P) : loss a b = d a b + sq a - sq b := by
  simp [loss,d,dot,sq]
  ring

theorem penalty_bound {I : Type} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) {k : ℝ}
    (cut : ∀ i, 0 < w i → x i ≤ k) :
    ∑ i, w i * x i ^ 2 ≤ k * ∑ i, w i * x i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with h|h
  · simp [← h]
  have a := mul_le_mul_of_nonneg_right (cut i h) (mul_nonneg (hw i) (hx i))
  linarith

theorem stress_contradiction {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (l : J → ℝ) (u : I → ℝ) (v : J → ℝ) (q : I → ℝ)
    (hw : ∀ i, w i = 0 ∨ 1/400 ≤ w i)
    (hl : ∀ j, 0 ≤ l j) (budget : ∑ j, l j ≤ 3/20)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1/2500)
    (balance : ∑ i, w i*u i = ∑ j, l j*v j)
    (drop : ∑ i, w i*q i < ∑ i, w i*u i)
    (rigid : 6/5 * (∑ j, l j*v j) ≤ (∑ i, w i*q i) +
      5*((∑ i, w i*u i^2) + ∑ j, l j*v j^2)) : False := by
  have pos (i : I) : 0 ≤ w i := by rcases hw i with h|h <;> linarith
  have small : ∑ j, l j*v j ≤ 3/50000 := calc
    _ ≤ ∑ j, l j*(1/2500) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (hl j)
    _ ≤ _ := by rw [← sum_mul]; linarith
  have one (i : I) (h : 0 < w i) : u i ≤ 3/125 := by
    have b : w i*u i ≤ ∑ i, w i*u i :=
      single_le_sum (f:=fun i => w i*u i) (fun j _ => mul_nonneg (pos j) (hu j)) (mem_univ _)
    have lo := (hw i).resolve_left h.ne'
    linarith [mul_le_mul_of_nonneg_right lo (hu i)]
  have a := penalty_bound w u pos hu one
  have b := penalty_bound l v hl (fun j => (hv j).1) (k:=1/2500) (fun j _ => (hv j).2)
  have c : 0 ≤ ∑ j, l j*v j := sum_nonneg fun j _ => mul_nonneg (hl j) (hv j).1
  linarith only [a,b,c,balance,drop,rigid]

/-- A frame stores nine boundary contacts, eleven face points, and eleven centers. -/
structure Frame11 where
  rim : Fin 9 → P
  face : ℕ → P
  center : Layout 11

def Frame11.vec (X : Frame11) (i : Fin 51) : P :=
  (if h : node i < 9 then X.rim ⟨node i,h⟩ else X.face (node i-9)) - X.center (dst i)

def UnitRim (X : Frame11) := ∀ j, sq (X.rim j) = 1

structure Stress (X : Frame11) (s : ℝ) where
  w : Fin 51 → ℝ
  l : Fin 9 → ℝ
  rim : UnitRim X
  weights : ∀ i, w i = 0 ∨ 1/400 ≤ w i
  exists_pos : ∃ i, 0 < w i
  active : ∀ i, 0 < w i → sq (X.vec i) = s
  radial : ∀ j, 0 ≤ l j
  budget : ∑ j, l j ≤ 3/20
  balance : ∀ Y : Frame11, Y.rim 6 = X.rim 6 → (∑ i, w i*loss (X.vec i) (Y.vec i)) =
    ∑ j, l j*loss (X.rim j) (Y.rim j)
  stiffness : ∀ Y : Frame11, Y.rim 6 = X.rim 6 →
    6/5 * (∑ j, l j*d (X.rim j) (Y.rim j)) ≤ (∑ i, w i*d (X.vec i) (Y.vec i)) +
    5*((∑ i, w i*(loss (X.vec i) (Y.vec i))^2) +
        ∑ j, l j*(loss (X.rim j) (Y.rim j))^2)

theorem local_lower {X Y : Frame11} {s : ℝ} (cert : Stress X s)
    (unitY : UnitRim Y) (fix : Y.rim 6 = X.rim 6)
    (near : ∀ j, d (X.rim j) (Y.rim j) ≤ 1/2500)
    (smaller : ∀ i, sq (Y.vec i) < s) : False := by
  let u (i : Fin 51) := if 0 < cert.w i then loss (X.vec i) (Y.vec i) else 0
  have wpos (i) : 0 ≤ cert.w i := by rcases cert.weights i with h|h <;> linarith
  have diff (i) (h : 0 < cert.w i) : d (X.vec i) (Y.vec i) < u i := by
    simp only [u,ite_eq_left h,loss_eq,cert.active i h]
    linarith [smaller i]
  have vr (j) : loss (X.rim j) (Y.rim j) = d (X.rim j) (Y.rim j) := by
    rw [loss_eq,cert.rim j,unitY j]; ring
  have wu (i) : cert.w i*u i = cert.w i*loss (X.vec i) (Y.vec i) := by
    rcases (wpos i).eq_or_lt with h|h
    · simp [← h]
    simp [u,h]
  have wu2 (i) : cert.w i*u i^2 = cert.w i*(loss (X.vec i) (Y.vec i))^2 := by
    rcases (wpos i).eq_or_lt with h|h
    · simp [← h]
    simp [u,h]
  apply stress_contradiction cert.w cert.l u (fun j => d (X.rim j) (Y.rim j))
    (fun i => d (X.vec i) (Y.vec i)) cert.weights cert.radial cert.budget
  · intro i
    by_cases h : 0 < cert.w i
    · exact le_trans (by unfold d; positivity) (diff i h).le
    simp [u,h]
  · exact fun j => ⟨by unfold d; positivity,near j⟩
  · simp_rw [wu,cert.balance Y fix,vr]
  · obtain ⟨i,h⟩ := cert.exists_pos
    refine sum_lt_sum ?_ ⟨i,mem_univ _,mul_lt_mul_of_pos_left (diff i h) h⟩
    intro j _
    rcases (wpos j).eq_or_lt with e|e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (diff j e).le e.le
  · simpa only [wu2,vr] using cert.stiffness Y fix

#print axioms local_lower
end
end DiskCover.Plantri.Grid
