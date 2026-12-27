import DiskCovering.N22.Classification.Reduce22
import DiskCovering.N21.Classification.Radial21

namespace DiskCover.TwentyTwo
open TwentyOne Plantri Real
variable {n l : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}
set_option maxHeartbeats 1000000

theorem costs {p q : ℝ} (len : q-p ≤ π) (lt : s < cutoff)
    {i j : Fin n} (a : d (Plantri.pt p) (z i) ≤ s) (b : d (Plantri.pt q) (z j) ≤ s)
    (w : Witness g z s) :
    (edge g i j → q-p ≤ 1691000*Grid.unit) ∧
    (∀ v, edge g i v → edge g j v → q-p ≤ 2747000*Grid.unit) := by
  unfold cutoff at lt
  constructor
  · intro e
    have k := anchor_distance w e a b
    have co := upperCos 1691000 (by decide) 48672 (by decide +kernel)
    have r := angleCut len (by decide : (0:ℤ) ≤ 1691000)
    norm_num at co r
    exact sub_le_iff_le_add.mpr (r (by linarith))
  intro v e f
  have k := diameter_sq (reach a (edge_distance w e)) (reach b (edge_distance w f))
  have co := upperCos 2747000 (by decide) (-15456) (by decide +kernel)
  have r := angleCut len (by decide : (0:ℤ) ≤ 2747000)
  norm_num at co r
  exact sub_le_iff_le_add.mpr (r (by linarith))

theorem originStep {p q : ℝ} (len : q-p ≤ π) (lt : s < cutoff)
    {i v : Fin n} (a : d (Plantri.pt p) (z i) ≤ s) (b : d (Plantri.pt q) (z i) ≤ s)
    (w : Witness g z s) (c : d (0,0) (z v) ≤ s) (e : edge g i v) :
    q-p ≤ 293000*Grid.unit := by
  have h : sq (z i) ≤ 9*s := by
    have f := edge_distance w e
    have k := reach c (show d (z v) (z i) ≤ 4*s by unfold d at *; linarith)
    simpa [d,sq] using k
  have k := commonChord (onCircle p) (onCircle q) a b h (by norm_num : (2:ℝ) ≤ 2621/1000)
  have co := upperCos 293000 (by decide) 98312 (by decide +kernel)
  have r := angleCut len (by decide : (0:ℤ) ≤ 293000)
  norm_num at co r
  unfold cutoff at lt
  exact sub_le_iff_le_add.mpr (r (by linarith))

theorem originPair {p q : ℝ} (len : q-p ≤ π) (lt : s < cutoff)
    {i j v : Fin n} (a : d (Plantri.pt p) (z i) ≤ s) (b : d (Plantri.pt q) (z j) ≤ s)
    (w : Witness g z s) (c : d (0,0) (z v) ≤ s) (e : edge g i v) (f : edge g j v) :
    q-p ≤ 889000*Grid.unit := by
  have h : sq (z v) ≤ s := by simpa [d,sq] using c
  have k := commonChord (onCircle p) (onCircle q) (reach a (edge_distance w e))
    (reach b (edge_distance w f)) h (by norm_num : (2:ℝ) ≤ 7592/1000)
  have co := upperCos 889000 (by decide) 84810 (by decide +kernel)
  have r := angleCut len (by decide : (0:ℤ) ≤ 889000)
  norm_num at co r
  unfold cutoff at lt
  exact sub_le_iff_le_add.mpr (r (by linarith))

theorem originUnique13 (w : Witness g z s) (lt : s < cutoff)
    (a : Arcs z s 13 u θ) (lap : θ 13 = θ 0+2*π)
    {v : Fin n} (c : d (0,0) (z v) ≤ s) {i j : ℕ} (ij : i < j) (jl : j < 13)
    (e : edge g (u i) v) (f : edge g (u j) v) : False := by
  have short (k : ℕ) (hl : k < 13) (adj : edge g (u k) v) :
      θ (k+1)-θ k ≤ 293000*Grid.unit := by
    obtain ⟨ord,x⟩ := a k hl
    have h := span_sum span22 lt a (Nat.le_succ k) hl
    norm_num [arc22,Grid.unit] at h
    exact originStep (by linarith [pi_pos]) lt (x _ ⟨le_rfl,ord⟩) (x _ ⟨ord,le_rfl⟩) w c adj
  have x := span_sum span22 lt a (Nat.zero_le i) (by omega)
  have y := span_sum span22 lt a (show i+1 ≤ j by omega) jl.le
  have t := span_sum span22 lt a (show j+1 ≤ 13 by omega) le_rfl
  have r := short i (by omega) e
  have q := short j jl f
  norm_num [arc22,Grid.unit] at x y t r q
  linarith [pi_pos]

end DiskCover.TwentyTwo
