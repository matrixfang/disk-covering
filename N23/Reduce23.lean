import Radial21
import Start21
namespace DiskCover.Independent23
open TwentyOne Plantri Plantri.FixedRim Real Finset
noncomputable section

def cutoff : ℝ := (125000/500000:ℝ)^2

theorem eightNeeded {n : ℕ} {c : Layout n} {s : ℝ}
    (cov : Covers c s) (lt : s < 1/4) : 8 ≤ n := by
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (by linarith)
  have chord : 4*(1/4:ℝ) ≤ 2-2*cos (π/3) := by rw [cos_pi_div_three]; norm_num
  have low := rim_required (m:=6) (by positivity) (by norm_num; linarith [pi_pos])
    chord (show FeasibleBelow _ g from ⟨z,s,lt,w⟩)
  obtain ⟨hb,e⟩ := rimOwners w
  obtain ⟨i,hi⟩ := witness_covers d w (0,0) (by norm_num [D,sq])
  have out : i ∉ g.b.image Prod.fst := by
    intro hin
    obtain ⟨p,hp,a⟩ := hb.2 i hin
    have k := diameter_sq a hi
    simp [DiskCover.d] at k
    unfold sq at hp
    linarith
  have u := card_le_univ (insert i (g.b.image Prod.fst))
  rw [card_insert_of_notMem out,e,Fintype.card_fin] at u
  omega

theorem range23 {g : Mesh 23} {z : Layout 23} {s : ℝ}
    (d : Disk g) (w : Witness g z s) (lt : s < cutoff) :
    13 ≤ g.b.card ∧ g.b.card ≤ 15 := by
  have chord : 4*cutoff ≤ 2-2*cos (833333*Grid.unit) := by
    have h := upperCos 833333 (by decide) 86604 (by decide +kernel)
    norm_num at h
    unfold cutoff
    linarith
  have low := rim_required (m:=12) (by unfold Grid.unit; positivity)
    (by norm_num [Grid.unit]; linarith [pi_pos]) chord (show FeasibleBelow _ g from ⟨z,s,lt,w⟩)
  obtain ⟨hb,e⟩ := rimOwners w
  obtain ⟨x,hx⟩ := central (witness_covers d w) hb (a:=1/2) (by norm_num) (by norm_num) (by norm_num [cutoff] at lt ⊢; linarith)
  have b := eightNeeded hx (by norm_num [cutoff] at lt ⊢; linarith)
  omega

def arc23 : ℝ := 805000*Grid.unit

theorem span23 : SpanBound cutoff arc23 10 := by
  refine ⟨by unfold arc23 Grid.unit; positivity,?_,?_,?_⟩
  · have h := upperCos 805000 (by decide) 87500 (by decide +kernel)
    norm_num at h
    unfold cutoff arc23
    linarith
  · norm_num [arc23,Grid.unit]; linarith [pi_pos]
  have h := upperCos 8050000 (by decide) 45000 (by decide +kernel)
  norm_num at h
  norm_num [cutoff,arc23]
  rw [← mul_assoc]; norm_num
  linarith

theorem noChord13 {g : Mesh 23} (b : g.b.card = 13)
    (f : FeasibleBelow cutoff g) : NoDiagonal g :=
  no_diagonal span23 (by decide) (by omega) f

def stages := (Icc 13 15).biUnion (fun l => layer 23 l 10)
attribute [local irreducible] stages FixedRim.layer

theorem preserved23 {t : ℝ} (le : t ≤ cutoff) : ImprovementPreserved stages t := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [cutoff])))
  have b := range23 d w (lt.trans_le le)
  obtain ⟨h,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le le,w⟩ span23 (by omega) (by omega)
  have a : h ∈ stages := by
    unfold stages
    exact mem_biUnion.mpr ⟨g.b.card,mem_Icc.mpr b,m⟩
  exact ⟨h,a,eq.dominates.below ⟨z,s,lt,w⟩⟩

#print axioms range23
#print axioms preserved23
#print axioms noChord13
#print axioms span23
end
end DiskCover.Independent23
