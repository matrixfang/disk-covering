import DiskCovering.Geometry.Extrema
namespace DiskCover.Plantri.Cuts
open Finset Real
noncomputable section
variable {I : Type} {θ : I → ℝ} {D : I → I → ℝ}

def Bounds (θ : I → ℝ) (D : I → I → ℝ) := ∀ i j, θ j - θ i ≤ D i j
def insertBound (D : I → I → ℝ) (i j : I) (w : ℝ) :=
  fun a b => min (D a b) (D a i + w + D j b)

theorem update (ok : Bounds θ D) {i j : I} {w : ℝ} (h : θ j - θ i ≤ w) :
    Bounds θ (insertBound D i j w) := by
  intro a b
  exact le_min (ok a b) (by linarith only [ok a i,ok j b,h])

theorem tighten (ok : Bounds θ D) {i j : I} {w : ℝ}
    (dead : ¬ Bounds θ (insertBound D i j w)) :
    Bounds θ (insertBound D j i (-w)) := by
  have e : ¬ θ j - θ i ≤ w := fun h => dead (update ok h)
  exact update ok (by linarith)

theorem projection {p q v : P} {s cost : ℝ} (hit : d p q ≤ s) (pos : 0 ≤ cost)
    (sqcost : s * sq v ≤ cost^2) : dot v p - dot v q ≤ cost := by
  have a := (mul_le_mul_of_nonneg_right hit (show 0 ≤ sq v by unfold sq; positivity)).trans sqcost
  have b : (dot v p - dot v q)^2 ≤ cost^2 := by
    unfold d sq at a
    unfold dot
    linarith only [a,sq_nonneg (v.2*(p.1-q.1)-v.1*(p.2-q.2))]
  nlinarith

-- Give zero lower bounds to all free vertices with zero total incident force.
theorem eliminate {J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (p : I → P) (src dst : J → I) (v : J → P) (s : ℝ) (cost : J → ℝ) (low : I → ℝ)
    (hit : ∀ j, d (p (src j)) (p (dst j)) ≤ s)
    (pos : ∀ j, 0 ≤ cost j) (sqcost : ∀ j, s * sq (v j) ≤ cost j ^ 2)
    (support : ∀ i, low i ≤ dot
      ((∑ j, if src j = i then v j else 0) - ∑ j, if dst j = i then v j else 0) (p i))
    (gap : ∑ j, cost j < ∑ i, low i) : False := by
  have regroup (f : J → I) :
      (∑ i, dot (∑ j, if f j = i then v j else 0) (p i)) = ∑ j, dot (v j) (p (f j)) := by
    have dist (i : I) : dot (∑ j, if f j = i then v j else 0) (p i) =
        ∑ j, if f j = i then dot (v j) (p i) else 0 := by
      simp only [dot,Prod.fst_sum,Prod.snd_sum,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      split <;> simp
    simp_rw [dist]
    rw [sum_comm]
    simp
  have sub (x y z : P) : dot (x-y) z = dot x z - dot y z := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub]
    ring
  have h := sum_le_sum (s:=univ) (fun i _ => support i)
  simp_rw [sub] at h
  rw [sum_sub_distrib,regroup,regroup,← sum_sub_distrib] at h
  exact gap.not_ge (h.trans (sum_le_sum fun j _ => projection (hit j) (pos j) (sqcost j)))

#print axioms tighten
#print axioms eliminate
end
end DiskCover.Plantri.Cuts
