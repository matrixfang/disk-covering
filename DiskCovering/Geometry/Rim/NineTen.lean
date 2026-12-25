import DiskCovering.Reduction.SpanGenerate
import DiskCovering.Geometry.PolygonUpper
import DiskCovering.Geometry.Rim.Seven

namespace DiskCover.Plantri.FixedRim
open Finset Real Polygon
noncomputable section

private theorem five_cos (x : ℝ) :
    cos (5*x) = 2*(2*cos x^2-1)*(4*cos x^3-3*cos x)-cos x := by
  have e := cos_add_cos (5*x) x
  rw [show (5*x+x)/2=3*x by ring,show (5*x-x)/2=2*x by ring,
    cos_three_mul,cos_two_mul] at e
  linarith

theorem seven_arcs {c : ℝ} (lo : 5/8 ≤ c) (hi : c ≤ 1) :
    (7:ℝ)*arccos c ≤ 2*π := by
  have small := Disk8.Wheel.abounds.2
  unfold Disk8.Wheel.a Disk8.Wheel.tau Disk8.Wheel.h at small
  have h := arccos_lt_arccos (neg_one_le_cos (2*(π/7))) (by linarith) hi
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at h
  linarith

theorem five_span {c t : ℝ} (lo : 5/8 ≤ c) (hi : c < 1) (arc : 4*t ≤ 2-2*c)
    (gap : 16*t ≤ 2-2*(2*(2*c^2-1)*(4*c^3-3*c)-c)) : SpanBound t (arccos c) 5 := by
  have e := cos_arccos (show -1 ≤ c by linarith) hi.le
  refine ⟨arccos_pos.mpr hi,by rw [e]; exact arc,?_,?_⟩
  · norm_num
    linarith [seven_arcs lo hi.le,arccos_pos.mpr hi]
  rw [Nat.cast_ofNat,five_cos,e]
  exact gap

namespace Nine
def limit : ℝ := 69/400
theorem span : SpanBound limit (arccos (131/200)) 5 := by
  apply five_span <;> norm_num [limit]

theorem candidate : (radius 8)^2 < limit ∧ Covers (sites 8) ((radius 8)^2) := by
  refine ⟨?_,Polygon.upper (by decide)⟩
  norm_num [radius,limit]
  rw [show 2*π/8 = π/4 by ring,cos_pi_div_four]
  have q := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p : (1414:ℝ)/1000 < √2 := by nlinarith [sqrt_nonneg (2:ℝ)]
  field_simp
  nlinarith

def wheel : Mesh 9 := ⟨univ,(cycle 9 8).toFinset,
  {(0,1,8),(1,2,8),(2,3,8),(3,4,8),(4,5,8),(5,6,8),(6,7,8),(0,8,7)}⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem unique_layer : layer 9 8 5 = {wheel} := by decide +kernel

theorem complete : CompleteBelow {wheel} limit := by
  apply layers_complete (m := 7) span (by norm_num [limit])
    (by norm_num; exact seven_arcs (by norm_num) (by norm_num)) (by decide)
  intro l a b
  rw [show l = 8 by omega,unique_layer]

theorem preserves : ImprovementPreserved {wheel} ((radius 8)^2) := by
  apply CompleteBelow.preserves _ (candidate.1.le.trans (by norm_num [limit]))
  rintro g d f ⟨z,s,lt,w⟩
  exact complete g d f ⟨z,s,lt.trans candidate.1,w⟩

end Nine
namespace Ten
def limit : ℝ := 4/25
theorem span : SpanBound limit (arccos (17/25)) 5 := by
  apply five_span <;> norm_num [limit]

theorem candidate : (radius 9)^2 < limit ∧ Covers (sites 9) ((radius 9)^2) := by
  refine ⟨?_,Polygon.upper (by decide)⟩
  have b : 3/4 < cos (2*π/9) := by
    have p : 0 < 2*π/9 := by positivity
    have q : 2*π/9 < 7/10 := by linarith [pi_lt_d4]
    nlinarith [one_sub_sq_div_two_le_cos (x := 2*π/9)]
  norm_num [radius,limit]
  field_simp
  nlinarith

def catalogue := layer 10 8 5 ∪ layer 10 9 5
theorem complete : CompleteBelow catalogue limit := by
  apply layers_complete (m := 7) span (by norm_num [limit])
    (by norm_num; exact seven_arcs (by norm_num) (by norm_num)) (by decide)
  intro l a b
  rcases (show l = 8 ∨ l = 9 by omega) with rfl|rfl
  · exact subset_union_left
  exact subset_union_right

theorem preserves : ImprovementPreserved catalogue ((radius 9)^2) := by
  apply CompleteBelow.preserves _ (candidate.1.le.trans (by norm_num [limit]))
  rintro g d f ⟨z,s,lt,w⟩
  exact complete g d f ⟨z,s,lt.trans candidate.1,w⟩

end Ten
#print axioms Nine.candidate
#print axioms Nine.unique_layer
#print axioms Nine.preserves
#print axioms Ten.candidate
#print axioms Ten.preserves
end
end DiskCover.Plantri.FixedRim
