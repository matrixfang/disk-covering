import DiskCovering.Geometry.Reduction
import Mathlib.Data.Fintype.Pi

namespace DiskCover

variable {n : ℕ}

def Box (c : Layout n) := ∀ i, -1 ≤ (c i).1 ∧ (c i).1 ≤ 1 ∧
    -1 ≤ (c i).2 ∧ (c i).2 ≤ 1

private noncomputable def clamp (x : ℝ) := max (-1) (min 1 x)

private theorem clamp_le (x a : ℝ) (hx : x^2 ≤ 1) : (x-clamp a)^2 ≤ (x-a)^2 := by
  unfold clamp
  rcases le_total a (-1) with h|h
  · rw [min_eq_right (by linarith : a ≤ 1),max_eq_left h]
    have : -1 ≤ x := by nlinarith
    nlinarith
  rcases le_total a 1 with h'|h'
  · rw [min_eq_right h',max_eq_right h]
  rw [min_eq_left h',max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  have : x ≤ 1 := by nlinarith
  nlinarith

theorem bounded {c : Layout n} {s : ℝ} (cov : Covers c s) :
    ∃ b : Layout n, Box b ∧ Covers b s := by
  refine ⟨fun i => (clamp (c i).1,clamp (c i).2),?_,?_⟩
  · intro i
    simp [clamp]
  intro p hp
  change p.1^2+p.2^2 ≤ 1 at hp
  obtain ⟨i,hi⟩ := cov p hp
  exact ⟨i,le_trans (add_le_add (clamp_le p.1 (c i).1 (by nlinarith [sq_nonneg p.2]))
    (clamp_le p.2 (c i).2 (by nlinarith [sq_nonneg p.1]))) hi⟩

open Set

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

end DiskCover
