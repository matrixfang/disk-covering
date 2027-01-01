import Weak
import OrbitTarget24
namespace Cover24
open DiskCover Plantri Plantri.FixedRim Real AngleDag
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

variable {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
theorem terminalEq (small : s ≤ solution 114) (a : Arcs z s 15 u θ)
    (lap : θ 15 = θ 0 + 2*π) (m : Project24B15.Meets z u s Tight24.faces) :
    ExactFrame z u θ := by
  have lt : s < (122651/500000:ℝ)^2 := by
    apply lt_of_le_of_lt small
    exact lt_of_lt_of_eq TwentyFour.candidateBelow (by norm_num [TwentyFour.cutoff])
  exact competitorEq small a lap (matched m)
    (confined_angle Tight24.zone (by decide +kernel) (Tight24.confined lt a lap m))

end Cover24
namespace DiskCover.TwentyFour
open Plantri Real
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

def flip24 (i : ℕ) := if i < 15 then 14-i else if i = 15 then 15 else if i = 23 then 23 else 38-i

theorem unreverse {g : Mesh 24} {f : ℕ → Fin 24}
    (occ : Project24B15.Occurs g f Tight24.faces) :
    Project24B15.Occurs g (f ∘ flip24) Tight24.faces := by
  have h : ∀ t ∈ Tight24.faces, ∃ q ∈ Tight24.faces, ∀ i ∈ t, flip24 i ∈ q := by decide +kernel
  intro t ht
  obtain ⟨q,hq,k⟩ := h t ht
  obtain ⟨x,hx,b⟩ := occ q hq
  exact ⟨x,hx,fun i hi => b _ (k i hi)⟩

theorem targetOrbitEq {g : Mesh 24} {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
    (le : s ≤ Cover24.solution 114) (w : Witness g z s)
    (a : Arcs z s 15 u θ) (lap : θ 15 = θ 0+2*π)
    {j : ℕ} (hj : j < 15) (rev : Bool) (f : ℕ → Fin 24)
    (same : ∀ i < 15, f i = u (index24 15 j rev i))
    (occ : Project24B15.Occurs g f Tight24.faces) :
    ∃ v φ, Cover24.ExactFrame z v φ := by
  obtain ⟨φ,b,turn⟩ := shift a lap hj
  suffices ∃ v : ℕ → Fin 24, (∀ i < 15, v i = u ((j+i)%15)) ∧ Project24B15.Occurs g v Tight24.faces by
    obtain ⟨v,hv,m⟩ := this
    have arc : Arcs z s 15 v φ := by
      intro i hi
      rw [hv i hi]
      exact b i hi
    refine ⟨v,φ,Cover24.terminalEq le arc turn ?_⟩
    intro t ht
    obtain ⟨x,hx,k⟩ := m t ht
    obtain ⟨p,_,c,d₁,e⟩ := w.2 _ hx
    refine ⟨p,?_⟩
    intro i hi
    rcases k _ hi with q|q|q <;> rw [q] <;> assumption
  cases rev
  · exact ⟨f,same,occ⟩
  refine ⟨f ∘ flip24,?_,unreverse occ⟩
  intro i hi
  simp only [Function.comp_apply,flip24,ite_eq_left hi]
  rw [same _ (by omega)]
  change u ((j+(14-(14-i)))%15) = u ((j+i)%15)
  rw [show 14-(14-i)=i by omega]
#print axioms targetOrbitEq
end DiskCover.TwentyFour

