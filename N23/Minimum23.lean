import Network23
import Upper23
import Examples
namespace DiskCover.Independent23
open Finset Real Plantri
theorem minimum_exists {n : ℕ} {U : ℝ} (hu : 0 ≤ U) {c : Layout n} (hc : Covers c (U^2)) :
    ∃ R : ℝ, IsLeast {r : ℝ | 0 ≤ r ∧ ∃ z : Layout n, Covers z (r^2)} R := by
  let X : Set (ℝ × Layout n) := (Set.Icc 0 U ×ˢ Set.Icc (fun _ => (-1,-1)) (fun _ => (1,1))) ∩
    {a | Covers a.2 (a.1^2)}
  have compact : IsCompact X := by
    apply (isCompact_Icc.prod isCompact_Icc).inter_right
    simp only [Covers,Set.ofPred_forall,Set.ofPred_exists]
    apply isClosed_iInter; intro p
    apply isClosed_iInter; intro _
    apply isClosed_iUnion_of_finite; intro i
    unfold d; apply isClosed_le <;> fun_prop
  have lift {r : ℝ} (hr : 0 ≤ r) (le : r ≤ U) {a : Layout n} (h : Covers a (r^2)) :
      ∃ z, (r,z) ∈ X := by
    obtain ⟨z,b,k⟩ := bounded h
    exact ⟨z,⟨⟨hr,le⟩,fun i => ⟨(b i).1,(b i).2.2.1⟩,fun i => ⟨(b i).2.1,(b i).2.2.2⟩⟩,k⟩
  obtain ⟨z,h⟩ := lift hu le_rfl hc
  obtain ⟨a,m,b⟩ := compact.exists_isMinOn ⟨(U,z),h⟩ continuous_fst.continuousOn
  refine ⟨a.1,⟨m.1.1.1,a.2,m.2⟩,?_⟩
  rintro r ⟨hr,y,g⟩
  rcases le_total U r with le|le
  · exact m.1.1.2.trans le
  obtain ⟨x,k⟩ := lift hr le g
  exact b k


def radii := {r : ℝ | 0 ≤ r ∧ ∃ z : Layout 23, Covers z (r^2)}
def finiteRadii := {r : ℝ | 0 ≤ r ∧ r^2 < cutoff ∧ ∃ z θ, network z (r^2) θ}

theorem upperMem : (bound : ℝ) ∈ radii := ⟨by norm_num [bound], _, upper⟩

theorem attains : ∃ r, IsLeast radii r :=
  minimum_exists (by norm_num [bound]) upper

theorem below {r : ℝ} (h : IsLeast radii r) : r^2 < cutoff := by
  have hi := h.2 upperMem
  norm_num [bound] at hi
  norm_num [cutoff]
  nlinarith [show 0 ≤ r from h.1.1]

theorem sound : finiteRadii ⊆ radii := by
  rintro r ⟨hr,lt,z,θ,w⟩
  exact ⟨hr,z,sufficient lt w⟩

theorem reduceMinimum
    (necessary : ∀ {s : ℝ} {c : Layout 23}, Covers c s → s < cutoff → ∃ z θ, network z s θ) :
    ∃ r, IsLeast finiteRadii r ∧ IsLeast radii r := by
  obtain ⟨r,h⟩ := attains
  have lt := below h
  obtain ⟨hr,c,cov⟩ := h.1
  exact ⟨r,⟨⟨hr,lt,necessary cov lt⟩,fun _ m => h.2 (sound m)⟩,h⟩
#print axioms attains
#print axioms reduceMinimum
end DiskCover.Independent23
