import Combine24
namespace Cover24
open DiskCover Plantri Real

def numbering (i : ℕ) : Fin 24 := ⟨i%24,by omega⟩

theorem renumber {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
    (a : Arcs z s 15 u θ) (seq : ∀ i < 15, (u i).val = i) :
    Arcs z s 15 numbering θ := by
  intro i hi
  have e : numbering i = u i := Fin.ext (by simp [numbering,seq i hi,Nat.mod_eq_of_lt (show i < 24 by omega)])
  rw [e]
  exact a i hi

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
theorem meets_all {z : Layout 24} {s : ℝ}
    (m : ∀ x ∈ Independent24.faces, meet z s x) :
    Project24B15.Meets z numbering s Tight24.faces := by
  have ok : ∀ f ∈ Tight24.faces, ∃ x ∈ Independent24.faces, ∀ i ∈ f,
      numbering i = x.1 ∨ numbering i = x.2.1 ∨ numbering i = x.2.2 := by decide +kernel
  intro f hf
  obtain ⟨x,hx,sub⟩ := ok f hf
  obtain ⟨p,_,h1,h2,h3⟩ := m x hx
  refine ⟨p,?_⟩
  intro i hi
  rcases sub i hi with h|h|h <;> rw [h] <;> assumption
end Cover24
