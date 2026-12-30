import Orbit24
namespace DiskCover.TwentyFour
open TwentyOne Plantri Real
variable {g : Mesh 24} {z : Layout 24} {s : ℝ} {u : ℕ → Fin 24} {θ : ℕ → ℝ}
set_option maxHeartbeats 1500000

def Window (g : Mesh 24) (u : ℕ → Fin 24) (i : ℕ) :=
  ∃ v, edge g (u i) v ∧ edge g (u ((i+3)%13)) v

theorem noWindow (w : Witness g z s) (lt : s < cutoff) (a : Arcs z s 13 u θ)
    (lap : θ 13 = θ 0+2*π) {i : ℕ} (hi : i < 13) (x : Window g u i) : False := by
  obtain ⟨φ,b,q⟩ := shift a lap hi
  obtain ⟨v,e,f⟩ := x
  obtain ⟨x0,a0⟩ := b 0 (by decide)
  obtain ⟨x3,a3⟩ := b 3 (by decide)
  have l := span_sum Project24B13.tightSpan lt b (show 0 ≤ 4 by decide) (by decide)
  have m := span_sum Project24B13.tightSpan lt b (show 4 ≤ 13 by decide) le_rfl
  norm_num [Project24B13.tightArc,Grid.unit] at l m
  have first := a0 _ ⟨le_rfl,x0⟩
  simp only [Nat.add_zero,Nat.mod_eq_of_lt hi] at first
  have k := Project24B13.hop lt (show φ 4-φ 0 ≤ π by linarith [pi_pos])
    first (a3 _ ⟨x3,le_rfl⟩) (edge_distance w e) (edge_distance w f)
  norm_num [Grid.unit] at k
  linarith [pi_pos]
end DiskCover.TwentyFour
