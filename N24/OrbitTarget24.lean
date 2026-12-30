import Terminal24
import Orbit24
namespace DiskCover.TwentyFour
open Plantri Real
set_option maxRecDepth 8192
theorem candidateBelow : Cover24.solution 114 < cutoff := by
  have pos : 0 < Cover24.candidate := lt_trans (by norm_num) Cover24.interval.1
  rw [← show Cover24.candidate^2 = Cover24.solution 114 from Real.sq_sqrt (Real.sqrt_pos.mp pos).le]
  apply pow_lt_pow_left₀ _ pos.le (by decide : (2:ℕ) ≠ 0)
  exact Cover24.interval.2.trans (by norm_num)

theorem targetOrbit {g : Mesh 24} {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
    (lt : s < Cover24.solution 114) (w : Witness g z s)
    (a : Arcs z s 15 u θ) (lap : θ 15 = θ 0+2*π)
    {j : ℕ} (hj : j < 15) (rev : Bool) (f : ℕ → Fin 24)
    (same : ∀ i < 15, f i = u (index24 15 j rev i)) :
    ¬ Project24B15.Occurs g f Tight24.faces := by
  intro occ
  obtain ⟨T,φ,arc,turn,iso⟩ := oriented a lap hj rev f same
  apply Cover24.terminal24 lt arc turn
  intro t m
  obtain ⟨x,hx,k⟩ := occ t m
  obtain ⟨p,_,b,c,e⟩ := w.2 _ hx
  refine ⟨T p,?_⟩
  intro i hi
  rw [Function.comp_apply,iso]
  rcases k _ hi with q|q|q <;> rw [q] <;> assumption
end DiskCover.TwentyFour
