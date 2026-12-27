import DiskCovering.N21.Classification.LocalSeed
import DiskCovering.N21.Classification.Radial21
import DiskCovering.Geometry.Turn
namespace DiskCover.TwentyOne
open Plantri Plantri.Grid Real LocalProjection
variable {n : ℕ} {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem hop {p q : ℝ} {x y v : P} (lt : s < limit) (h : q-p ≤ π)
    (a : d (Plantri.pt p) x ≤ s) (b : d (Plantri.pt q) y ≤ s)
    (f : d x v ≤ 4*s) (g : d y v ≤ 4*s) : q-p ≤ 2895000*Grid.unit := by
  have m := diameter_sq (reach a f) (reach b g)
  have co := upperCos 2895000 (by decide) (-24500) (by decide +kernel)
  have w := angleCut (k:=2895000) h (by decide) (by
    norm_num at co ⊢
    unfold limit at lt
    linarith)
  norm_num at w
  linarith

theorem direct {p q : ℝ} {x y : P} (lt : s < limit) (h : q-p ≤ π)
    (a : d (Plantri.pt p) x ≤ s) (b : d (Plantri.pt q) y ≤ s)
    (f : d x y ≤ 4*s) : q-p ≤ 1770000*Grid.unit := by
  have m : d (Plantri.pt p) (Plantri.pt q) ≤ 16*s := by
    generalize Plantri.pt p = P at *
    generalize Plantri.pt q = Q at *
    unfold d at *
    linarith only [a,b,f,sq_nonneg (P.1-x.1+Q.1-y.1),sq_nonneg (P.2-x.2+Q.2-y.2),
      sq_nonneg (P.1-Q.1-2*(x.1-y.1)),sq_nonneg (P.2-Q.2-2*(x.2-y.2))]
  have co := upperCos 1770000 (by decide) 44300 (by decide +kernel)
  have w := angleCut (k:=1770000) h (by decide) (by
    norm_num at co ⊢
    unfold limit at lt
    linarith)
  norm_num at w
  linarith

private theorem mid {x y : P} (h : d x y ≤ 4*s) : ∃ p, d p x ≤ s ∧ d p y ≤ s := by
  refine ⟨((x.1+y.1)/2,(x.2+y.2)/2),?_⟩
  unfold d at *
  constructor <;> linarith

set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
-- The required interface is only four distances and an ordered lap.
theorem forbidden (lt : s < limit) (arc : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    (v : P) (a : d (z (u 3)) v ≤ 4*s) (b : d (z (u 6)) v ≤ 4*s)
    (c : d (z (u 10)) (z (u 12)) ≤ 4*s) (e : d (z (u 0)) (z (u 12)) ≤ 4*s) : False := by
  have left (i) (h : i<14) := (arc i h).2 _ ⟨le_rfl,(arc i h).1⟩
  have right (i) (h : i<14) : d (Plantri.pt (θ (i+1))) (z (u i)) ≤ s :=
    (arc i h).2 _ ⟨(arc i h).1,le_rfl⟩
  have wrap : d (Plantri.pt (θ 1+2*π)) (z (u 0)) ≤ s := by
    rw [Plantri.wrap]; exact right 0 (by decide)
  have step (i j : ℕ) (h : i ≤ j) (k : j ≤ 14) := span_sum span lt arc h k
  have h0 := step 0 1 (by decide) (by decide)
  have h1 := step 1 2 (by decide) (by decide)
  have h2 := step 2 3 (by decide) (by decide)
  have h3 := step 3 4 (by decide) (by decide)
  have h4 := step 4 5 (by decide) (by decide)
  have h5 := step 5 6 (by decide) (by decide)
  have h6 := step 6 7 (by decide) (by decide)
  have h7 := step 7 8 (by decide) (by decide)
  have h8 := step 8 9 (by decide) (by decide)
  have h9 := step 9 10 (by decide) (by decide)
  have h10 := step 10 11 (by decide) (by decide)
  have h11 := step 11 12 (by decide) (by decide)
  have h12 := step 12 13 (by decide) (by decide)
  have h13 := step 13 14 (by decide) (by decide)
  norm_num [cap,Grid.unit] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13

  have g1 := hop lt (by linarith [pi_pos] : θ 7-θ 3 ≤ π)
    (left 3 (by decide)) (right 6 (by decide)) a b
  have g2 := hop lt (by linarith [pi_pos] : θ 1+2*π-θ 10 ≤ π)
    (left 10 (by decide)) wrap c e
  have g3 := direct lt (by linarith [pi_pos] : θ 13-θ 10 ≤ π)
    (left 10 (by decide)) (right 12 (by decide)) c
  have g4 := direct lt (by linarith [pi_pos] : θ 1+2*π-θ 12 ≤ π)
    (left 12 (by decide)) wrap (by unfold d at e ⊢; linarith)
  obtain ⟨p0,a0,b0⟩ := mid a
  obtain ⟨p1,a1,b1⟩ := mid b
  obtain ⟨p2,a2,b2⟩ := mid c
  obtain ⟨p3,a3,b3⟩ := mid e
  let p := fun i : ℕ => if i < 14 then Plantri.pt (θ i-θ 3) else
    Force.turn (θ 3) (if i=29 then v else if i=35 then p0 else if i=36 then p1 else
      if i=37 then p2 else if i=38 then p3 else z (u (i-14)))
  apply banned (s:=s) lt.le p
  simp only [seed,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    Row.holds]
  refine ⟨Force.ends (a:=θ 3) (left 1 (by decide)),
    Force.ends (a:=θ 3) (right 0 (by decide)),
    Force.ends (a:=θ 3) (left 2 (by decide)),
    Force.ends (a:=θ 3) (right 1 (by decide)),
    Force.ends (a:=θ 3) (left 3 (by decide)),
    Force.ends (a:=θ 3) (right 2 (by decide)),
    Force.ends (a:=θ 3) (left 7 (by decide)),
    Force.ends (a:=θ 3) (right 6 (by decide)),
    Force.ends (a:=θ 3) (left 8 (by decide)),
    Force.ends (a:=θ 3) (right 7 (by decide)),
    Force.ends (a:=θ 3) (left 9 (by decide)),
    Force.ends (a:=θ 3) (right 8 (by decide)),
    Force.ends (a:=θ 3) (left 10 (by decide)),
    Force.ends (a:=θ 3) (right 9 (by decide)),
    Force.ends (a:=θ 3) (left 12 (by decide)),
    Force.ends (a:=θ 3) (right 12 (by decide)),
    Force.rotated (θ 3) a0,
    Force.rotated (θ 3) b0,
    Force.rotated (θ 3) a1,
    Force.rotated (θ 3) b1,
    Force.rotated (θ 3) a2,
    Force.rotated (θ 3) b2,
    Force.rotated (θ 3) b3,
    Force.rotated (θ 3) a3,
    ⟨θ 1-θ 3,rfl,?_,?_⟩,
    ⟨θ 2-θ 3,rfl,?_,?_⟩,
    ⟨θ 3-θ 3,rfl,?_,?_⟩,
    ⟨θ 7-θ 3,rfl,?_,?_⟩,
    ⟨θ 8-θ 3,rfl,?_,?_⟩,
    ⟨θ 9-θ 3,rfl,?_,?_⟩,
    ⟨θ 10-θ 3,rfl,?_,?_⟩,
    ⟨θ 12-θ 3,rfl,?_,?_⟩,
    ⟨θ 13-θ 3,rfl,?_,?_⟩,fun _ => trivial⟩
  all_goals unfold Grid.unit at g1 g2 g3 g4
  all_goals norm_num [Grid.B,Grid.unit]
  all_goals linarith
end DiskCover.TwentyOne
