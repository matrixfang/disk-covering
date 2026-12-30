import AlignFaces24
import ZoneResult
namespace Cover24
open DiskCover Plantri Real

theorem terminal24 {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
    (lt : s < solution 114) (a : Arcs z s 15 u θ)
    (lap : θ 15 = θ 0 + 2*π) (m : Project24B15.Meets z u s Tight24.faces) : False :=
  rejectPattern Tight24.zone Tight24.confined (by decide +kernel) lt a lap m

end Cover24

namespace Cover24
open DiskCover Plantri Real
theorem terminalFaces {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
    (lt : s < solution 114) (seq : ∀ i < 15, (u i).val = i)
    (a : Arcs z s 15 u θ) (lap : θ 15 = θ 0 + 2*π)
    (m : ∀ x ∈ Independent24.faces, meet z s x) : False :=
  terminal24 lt (renumber a seq) lap (meets_all m)
end Cover24
