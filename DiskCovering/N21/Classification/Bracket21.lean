import DiskCovering.N21.Classification.Layer21
import DiskCovering.N21.Upper.Upper21
import DiskCovering.N21.Classification.Examples
namespace DiskCover.TwentyOne
open Finset Plantri Real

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

set_option maxHeartbeats 16000000 in
theorem floor21 {c : Layout 21} {s : ℝ} (cov : Covers c s) : (2393/10000:ℝ)^2 ≤ s := by
  by_contra! lt
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (by linarith)
  have chord : 4*(2393/10000:ℝ)^2 ≤ 2-2*cos (769230*Grid.unit) := by
    have h := upperCos 769230 (by decide) 88546 (by decide +kernel)
    norm_num at h
    linarith
  have low := rim_required (m:=13) (by unfold Grid.unit; positivity)
    (by norm_num [Grid.unit]; linarith [pi_pos]) chord (show FeasibleBelow _ g from ⟨z,s,lt,w⟩)
  obtain ⟨hb,e⟩ := rimOwners w
  obtain ⟨x,hx⟩ := central (witness_covers d w) hb (a:=5214/10000)
    (by norm_num) (by norm_num) (by linarith)
  obtain ⟨B,b⟩ := outer_exists hx
  have k := capacity (show Valid pts8 2110 by decide +kernel) (by decide) hx (by norm_num; linarith) (by norm_num; linarith) b
  omega

noncomputable def R : ℝ := (minimum_exists (by norm_num [bound]) upper).choose

theorem attained : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} R :=
  (minimum_exists (by norm_num [bound]) upper).choose_spec

theorem bracket : 2393/10000 ≤ R ∧ R ≤ (bound : ℝ) := by
  obtain ⟨h,c,cov⟩ := attained.1
  exact ⟨by nlinarith [floor21 cov],attained.2 ⟨by norm_num [bound],_,upper⟩⟩

#print axioms attained
#print axioms bracket
end DiskCover.TwentyOne
