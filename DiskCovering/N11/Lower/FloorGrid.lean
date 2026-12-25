import DiskCovering.N11.Classification.Grid

namespace DiskCover.Plantri.Grid
noncomputable def floor11 : ℝ := (18999/50000:ℝ)^2

theorem floor_le_limit : floor11 ≤ FixedRim.Eleven.limit := by
  norm_num [floor11, FixedRim.Eleven.limit]

theorem tightRod {p q : P} {s : ℝ} (x y k : ℤ)
    (h : 0 ≤ k ∧ 18999^2*(x^2+y^2) ≤ k^2)
    (lt : s < floor11) (hit : d p q ≤ s) :
    (50000*x:ℝ)*(p.1-q.1)+(50000*y:ℝ)*(p.2-q.2) ≤ k := by
  have c : 18999^2*((x:ℝ)^2+(y:ℝ)^2) ≤ (k:ℝ)^2 := by exact_mod_cast h.2
  have u := Cuts.projection (v:=(50000*x,50000*y)) (cost:=k) (hit.trans lt.le)
    (by exact_mod_cast h.1) (by norm_num [sq,floor11]; linarith)
  simp only [dot] at u
  linarith only [u]

theorem splitB {a b : ℝ} (k : ℤ) (l : B a b k → False) (r : B b a (-k) → False) :
    False := r (cut k l)
end DiskCover.Plantri.Grid
