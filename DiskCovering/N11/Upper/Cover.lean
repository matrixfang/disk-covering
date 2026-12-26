import DiskCovering.N11.Upper.UpperData
import DiskCovering.N11.Classification.Target
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
open Cover11 Finset

def labels11 (i : ℕ) : Fin 11 := ([0, 1, 4, 5, 8, 9, 10, 7, 3, 0] : List (Fin 11))[i]?.getD 0
def triangles11 (i : Fin 11) : Face 11 := ([(0, 1, 2), (0, 2, 3), (1, 4, 2), (2, 6, 3), (2, 4, 5), (2, 5, 6), (3, 6, 7), (5, 8, 6), (6, 10, 7), (6, 8, 9), (6, 9, 10)] : List (Face 11))[i.val]?.getD (0,0,0)
theorem candidate_witness {z : Z} (h : Root z) : Witness targetRow (candidate z).center (z 56) := by
  have cap : z 56 ≤ 1 := (range11 h.1).2.trans (by norm_num [cap11])
  choose t ht near using fun i => close_angle11 (p:=(candidate z).rim i)
    (a:=refAngle i*unit) (pinned_unit h i) ((aligned11 h.1).2 i)
  let θ : ℕ → ℝ := fun i => if hi : i < 9 then t ⟨i,hi⟩ else t 0+2*π
  have hit (i : Fin 51) := allRods h i
  have arcs (i : Fin 9) : θ i ≤ θ (i.val+1) ∧ θ (i.val+1)-θ i < π ∧
      d (pt (θ i)) ((candidate z).center (labels11 i)) ≤ z 56 ∧
      d (pt (θ (i.val+1))) ((candidate z).center (labels11 i)) ≤ z 56 := by
    fin_cases i
    · change t 0 ≤ t 1 ∧ t 1-t 0 < π ∧ d (pt (t 0)) ((candidate z).center 0) ≤ z 56 ∧ d (pt (t 1)) ((candidate z).center 0) ≤ z 56
      have a := abs_le.mp (near 0)
      have b := abs_le.mp (near 1)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 0,ht 1]
      exact ⟨hit 0,hit 3⟩
    · change t 1 ≤ t 2 ∧ t 2-t 1 < π ∧ d (pt (t 1)) ((candidate z).center 1) ≤ z 56 ∧ d (pt (t 2)) ((candidate z).center 1) ≤ z 56
      have a := abs_le.mp (near 1)
      have b := abs_le.mp (near 2)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 1,ht 2]
      exact ⟨hit 2,hit 5⟩
    · change t 2 ≤ t 3 ∧ t 3-t 2 < π ∧ d (pt (t 2)) ((candidate z).center 4) ≤ z 56 ∧ d (pt (t 3)) ((candidate z).center 4) ≤ z 56
      have a := abs_le.mp (near 2)
      have b := abs_le.mp (near 3)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 2,ht 3]
      exact ⟨hit 4,hit 7⟩
    · change t 3 ≤ t 4 ∧ t 4-t 3 < π ∧ d (pt (t 3)) ((candidate z).center 5) ≤ z 56 ∧ d (pt (t 4)) ((candidate z).center 5) ≤ z 56
      have a := abs_le.mp (near 3)
      have b := abs_le.mp (near 4)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 3,ht 4]
      exact ⟨hit 6,hit 9⟩
    · change t 4 ≤ t 5 ∧ t 5-t 4 < π ∧ d (pt (t 4)) ((candidate z).center 8) ≤ z 56 ∧ d (pt (t 5)) ((candidate z).center 8) ≤ z 56
      have a := abs_le.mp (near 4)
      have b := abs_le.mp (near 5)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 4,ht 5]
      exact ⟨hit 8,hit 11⟩
    · change t 5 ≤ t 6 ∧ t 6-t 5 < π ∧ d (pt (t 5)) ((candidate z).center 9) ≤ z 56 ∧ d (pt (t 6)) ((candidate z).center 9) ≤ z 56
      have a := abs_le.mp (near 5)
      have b := abs_le.mp (near 6)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 5,ht 6]
      exact ⟨hit 10,hit 13⟩
    · change t 6 ≤ t 7 ∧ t 7-t 6 < π ∧ d (pt (t 6)) ((candidate z).center 10) ≤ z 56 ∧ d (pt (t 7)) ((candidate z).center 10) ≤ z 56
      have a := abs_le.mp (near 6)
      have b := abs_le.mp (near 7)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 6,ht 7]
      exact ⟨hit 12,hit 15⟩
    · change t 7 ≤ t 8 ∧ t 8-t 7 < π ∧ d (pt (t 7)) ((candidate z).center 7) ≤ z 56 ∧ d (pt (t 8)) ((candidate z).center 7) ≤ z 56
      have a := abs_le.mp (near 7)
      have b := abs_le.mp (near 8)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [ht 7,ht 8]
      exact ⟨hit 14,hit 17⟩
    · change t 8 ≤ t 0 + 2*π ∧ t 0 + 2*π-t 8 < π ∧ d (pt (t 8)) ((candidate z).center 3) ≤ z 56 ∧ d (pt (t 0 + 2*π)) ((candidate z).center 3) ≤ z 56
      have a := abs_le.mp (near 8)
      have b := abs_le.mp (near 0)
      norm_num [refAngle,unit] at a b
      refine ⟨by linarith [pi_pos],by linarith [pi_pos],?_⟩
      rw [wrap,ht 8,ht 0]
      exact ⟨hit 16,hit 1⟩
  constructor
  · refine ⟨9,by decide,labels11,θ,rfl,rfl,?_,?_,?_⟩
    · intro i hi j hj eq
      exact (by decide +kernel : ∀ i j : Fin 9, labels11 i = labels11 j → i.val = j.val) ⟨i,hi⟩ ⟨j,hj⟩ eq
    · intro x
      rw [(by decide +kernel : ∀ y, y ∈ targetRow.b ↔ ∃ i : Fin 9, y = (labels11 i,labels11 (i.val+1))) x]
      exact ⟨fun ⟨i,e⟩ => ⟨i,i.isLt,e⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
    intro i hi
    obtain ⟨a,b,c,d⟩ := arcs ⟨i,hi⟩
    exact ⟨a,arc_inside11 b cap c d⟩
  intro x hx
  obtain ⟨i,rfl⟩ := (by decide +kernel : ∀ y ∈ targetRow.f, ∃ i : Fin 11, y = triangles11 i) x hx
  refine ⟨faces11 z i,inDisk h.1 i,?_⟩
  fin_cases i
  · exact ⟨hit 18,hit 19,hit 20⟩
  · exact ⟨hit 21,hit 22,hit 23⟩
  · exact ⟨hit 24,hit 25,hit 26⟩
  · exact ⟨hit 27,hit 28,hit 29⟩
  · exact ⟨hit 30,hit 31,hit 32⟩
  · exact ⟨hit 33,hit 34,hit 35⟩
  · exact ⟨hit 36,hit 37,hit 38⟩
  · exact ⟨hit 39,hit 40,hit 41⟩
  · exact ⟨hit 42,hit 43,hit 44⟩
  · exact ⟨hit 45,hit 46,hit 47⟩
  · exact ⟨hit 48,hit 49,hit 50⟩
#print axioms candidate_witness
end DiskCover.Plantri.Grid
