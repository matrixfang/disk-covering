import DiskCovering.N21.Classification.Bridge21
import DiskCovering.Optimization.CosineBounds
import DiskCovering.Reduction.SpanGenerate
namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Plantri.Grid Real Finset
noncomputable section
def limit : ℝ := (131423/500000:ℝ)^2
def cap : ℝ := 847000*Grid.unit

theorem upperCos (n : ℤ) (hn : |n| ≤ 15000000) (a : ℤ)
    (chk : (C n + E)*100000 ≤ a*S) : cos (n*Grid.unit) ≤ a/100000 := by
  have h := (abs_le.mp (approx n hn)).1
  have c : ((C n:ℝ)+E)*100000 ≤ a*(S:ℝ) := by exact_mod_cast chk
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S])
  linarith

theorem span : SpanBound limit cap 9 := by
  refine ⟨by unfold cap Grid.unit; positivity,?_,?_,?_⟩
  · have h := upperCos 847000 (by decide) 86180 (by decide +kernel)
    norm_num at h
    unfold limit cap
    linarith
  · norm_num [cap,Grid.unit]; linarith [pi_pos]
  have h := upperCos 7623000 (by decide) 10000 (by decide +kernel)
  norm_num at h
  norm_num [limit,cap]
  rw [← mul_assoc]; norm_num
  linarith

def stages21 := (Icc 12 15).biUnion (fun l => layer 21 l 9)

private theorem member (l : ℕ) (h : Mesh 21) (a : 12 ≤ l) (b : l ≤ 15) (m : h ∈ layer 21 l 9) :
    h ∈ stages21 := by
  unfold stages21
  rw [Finset.mem_biUnion]
  exact ⟨l,mem_Icc.mpr ⟨a,b⟩,m⟩

attribute [local irreducible] stages21 FixedRim.layer

theorem start {t : ℝ} (le : t ≤ limit) : ImprovementPreserved stages21 t := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [limit])))
  obtain ⟨hb,e⟩ := rimOwners w
  have b := bounds (witness_covers d w) hb (lt.trans_le le)
  rw [e] at b
  obtain ⟨h,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le le,w⟩ span (by omega) (by omega)
  have a : h ∈ stages21 := by
    apply TwentyOne.member g.b.card h b.1 _ m
    omega
  have f : FeasibleBelow t h := eq.dominates.below ⟨z,s,lt,w⟩
  exact Exists.intro h (And.intro a f)

theorem twoGap : 36*limit ≤ 2-2*cos (8*cap) := by
  have h := upperCos 6776000 (by decide) (-40000) (by decide +kernel)
  norm_num at h
  unfold limit cap
  rw [← mul_assoc]; norm_num
  linarith

#print axioms start
end
end DiskCover.TwentyOne
