import DiskCovering.N11.Lower.FloorGrid
namespace DiskCover.Plantri.Grid
open Real
noncomputable section

def cap11 : ℝ := (23749/62500:ℝ)^2

theorem cap_le_limit : cap11 ≤ FixedRim.Eleven.limit := by
  norm_num [cap11, FixedRim.Eleven.limit]

theorem zoneRod {p q : P} {s : ℝ} (x y k : ℤ)
    (h : 0 ≤ k ∧ 23749^2*(x^2+y^2) ≤ k^2)
    (lt : s < cap11) (hit : d p q ≤ s) :
    (62500*x:ℝ)*(p.1-q.1)+(62500*y:ℝ)*(p.2-q.2) ≤ k := by
  have c : 23749^2*((x:ℝ)^2+(y:ℝ)^2) ≤ (k:ℝ)^2 := by exact_mod_cast h.2
  have u := Cuts.projection (v:=(62500*x,62500*y)) (cost:=k) (hit.trans lt.le)
    (by exact_mod_cast h.1) (by norm_num [sq,cap11]; linarith)
  simp only [dot] at u
  linarith only [u]

def refAngle (i : ℕ) : ℤ :=
  ([-6837039,-5617874,-4382126,-3162961,-2269077,-1184140,0,1184140,2269077] : List ℤ)[i]?.getD 0

def Zone (t : ℕ → ℝ) := ∀ i : Fin 9, |t i - t 6 - refAngle i * unit| ≤ 30000*unit

theorem within {a b : ℝ} {m n : ℤ} (l : B b a m) (u : B a b n) (k : ℤ)
    (h : m+k ≤ 30000 ∧ n-k ≤ 30000) : |b-a-k*unit| ≤ 30000*unit := by
  have h1 : (m:ℝ)+k ≤ 30000 := by exact_mod_cast h.1
  have h2 : (n:ℝ)-k ≤ 30000 := by exact_mod_cast h.2
  have pos : 0 ≤ unit := by unfold unit; positivity
  unfold B at l u
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right h1 pos],
    by linarith [mul_le_mul_of_nonneg_right h2 pos]⟩

theorem fork {a b : ℝ} {p : Prop} (k : ℤ) (l : B a b k → p) (r : B b a (-k) → p) : p := by
  by_cases h : B a b k
  · exact l h
  exact r (cut k h)
def node (i : Fin 51) : ℕ := ([0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19] : List ℕ)[i.val]?.getD 0
def dst (i : Fin 51) : Fin 11 := ([0, 3, 1, 0, 4, 1, 5, 4, 8, 5, 9, 8, 10, 9, 7, 10, 3, 7, 0, 1, 2, 0, 2, 3, 1, 4, 2, 2, 6, 3, 2, 4, 5, 2, 5, 6, 3, 6, 7, 5, 8, 6, 6, 10, 7, 6, 8, 9, 6, 9, 10] : List (Fin 11))[i.val]?.getD 0
def src (t : ℕ → ℝ) (p : ℕ → P) (i : Fin 51) : P :=
  if node i < 9 then pt (t (node i)) else p (node i - 9)
end
end DiskCover.Plantri.Grid
