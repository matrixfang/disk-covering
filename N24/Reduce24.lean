import Six21
import Bracket21
namespace DiskCover.TwentyFour
open TwentyOne Plantri Plantri.FixedRim Real Finset
noncomputable section

theorem eight_needed {n : ℕ} {c : Layout n} {s : ℝ} (cov : Covers c s)
    (lt : s < 1/4) : 8 ≤ n := by
  have seven := seven_needed cov (by linarith)
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (by linarith)
  have chord : 4*(1/4:ℝ) ≤ 2-2*cos (π/3) := by rw [cos_pi_div_three]; norm_num
  have low := rim_required (m:=6) (by positivity)
    (by norm_num; linarith [pi_pos]) chord (show FeasibleBelow _ g from ⟨z,s,lt,w⟩)
  obtain ⟨hb,e⟩ := rimOwners w
  obtain ⟨a,ha⟩ := exists_between (show √(4*s) < 1 by
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith))
  obtain ⟨x,hx⟩ := central (witness_covers d w) hb (a:=1-a)
    (by linarith [ha.2]) (by linarith [sqrt_nonneg (4*s),ha.1])
    (by rw [show 1-(1-a)=a by ring]; exact (Real.sqrt_lt' (by linarith [sqrt_nonneg (4*s),ha.1])).mp ha.1)
  obtain ⟨i,_⟩ := hx (0,0) (by norm_num [D,sq])
  have := i.isLt
  omega

def cutoff : ℝ := (245302/1000000:ℝ)^2

theorem range24 {g : Mesh 24} {z : Layout 24} {s : ℝ}
    (d : Disk g) (w : Witness g z s) (lt : s < cutoff) :
    13 ≤ g.b.card ∧ g.b.card ≤ 16 := by
  have chord : 4*cutoff ≤ 2-2*cos (833333*Grid.unit) := by
    have h := upperCos 833333 (by decide) 86604 (by decide +kernel)
    norm_num at h
    unfold cutoff
    linarith
  have low := rim_required (m:=12) (by unfold Grid.unit; positivity)
    (by norm_num [Grid.unit]; linarith [pi_pos]) chord (show FeasibleBelow _ g from ⟨z,s,lt,w⟩)
  obtain ⟨hb,e⟩ := rimOwners w
  unfold cutoff at lt
  obtain ⟨x,hx⟩ := central (witness_covers d w) hb (a:=1/2)
    (by norm_num) (by norm_num) (by linarith)
  have := eight_needed hx (by rw [div_lt_iff₀ (by norm_num : (0:ℝ) < (1/2)^2)]; linarith)
  omega

def arc24 : ℝ := 816000*Grid.unit

theorem span24 : SpanBound cutoff arc24 10 := by
  refine ⟨by unfold arc24 Grid.unit; positivity,?_,?_,?_⟩
  · have h := upperCos 816000 (by decide) 87150 (by decide +kernel)
    norm_num at h
    unfold cutoff arc24
    linarith
  · norm_num [arc24,Grid.unit]; linarith [pi_pos]
  have h := upperCos 8160000 (by decide) 45000 (by decide +kernel)
  norm_num at h
  norm_num [cutoff,arc24]
  rw [← mul_assoc]; norm_num
  linarith

theorem noChord13 {g : Mesh 24} (b : g.b.card = 13)
    (f : FeasibleBelow cutoff g) : NoDiagonal g :=
  no_diagonal span24 (by decide) (by omega) f

def stages := (Icc 13 16).biUnion (fun l => layer 24 l 10)
attribute [local irreducible] stages FixedRim.layer

theorem preserved24 {t : ℝ} (le : t ≤ cutoff) : ImprovementPreserved stages t := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [cutoff])))
  have b := range24 d w (lt.trans_le le)
  obtain ⟨h,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le le,w⟩ span24 (by omega) (by omega)
  have a : h ∈ stages := by
    unfold stages
    exact mem_biUnion.mpr ⟨g.b.card,mem_Icc.mpr b,m⟩
  exact ⟨h,a,eq.dominates.below ⟨z,s,lt,w⟩⟩

#print axioms range24
#print axioms preserved24
#print axioms noChord13
#print axioms span24
end
end DiskCover.TwentyFour
