import DiskCovering.N21.Upper.Mesh21
import DiskCovering.N21.Upper.Rods21
import DiskCovering.N21.Classification.Along21
import DiskCovering.N21.Upper.Slack21
import DiskCovering.N21.Exact.Candidate21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {x : Z}

def labels (i : ℕ) : Fin 21 := ([0, 1, 2, 3, 4, 5, 6, 20, 19, 7, 8, 9, 10, 0] : List (Fin 21))[i]?.getD 0
def triangles (i : Fin 27) : Face 21 := ([(0, 1, 15), (0, 15, 14), (0, 14, 10), (15, 1, 2), (15, 2, 16), (16, 2, 3), (16, 3, 4), (16, 4, 11), (11, 4, 5), (11, 5, 6), (11, 6, 18), (18, 6, 20), (10, 14, 13), (10, 13, 9), (9, 13, 8), (8, 13, 12), (8, 12, 7), (7, 12, 19), (16, 11, 17), (17, 11, 18), (15, 16, 17), (14, 15, 17), (13, 14, 17), (12, 13, 17), (12, 17, 18), (19, 12, 18), (19, 18, 20)] : List (Face 21))[i.val]?.getD (0,0,0)
def ref : Fin 13 → ℝ
  | 0 => 0*Grid.unit
  | 1 => 775537*Grid.unit
  | 2 => 1582266*Grid.unit
  | 3 => 2322115*Grid.unit
  | 4 => 3146349*Grid.unit
  | 5 => 3823668*Grid.unit
  | 6 => 4659170*Grid.unit
  | 7 => 5340830*Grid.unit
  | 8 => 6176332*Grid.unit
  | 9 => 6853651*Grid.unit
  | 10 => 7677885*Grid.unit
  | 11 => 8417734*Grid.unit
  | _ => 9224463*Grid.unit
theorem angle (h : Root x) (i : Fin 13) :
    ∃ t, Plantri.pt t = corners x i ∧ |t-ref i| ≤ 100000*Grid.unit := by
  apply close_angle
  · fin_cases i
    · change DiskCover.sq (1,0) = 1; norm_num [DiskCover.sq]
    · exact sphere1 h
    · exact sphere2 h
    · exact sphere3 h
    · exact sphere4 h
    · exact sphere5 h
    · exact sphere6 h
    · exact sphere7 h
    · exact sphere8 h
    · exact sphere9 h
    · exact sphere10 h
    · exact sphere11 h
    · exact sphere12 h
  fin_cases i
  · exact along0 h
  · exact along1 h
  · exact along2 h
  · exact along3 h
  · exact along4 h
  · exact along5 h
  · exact along6 h
  · exact along7 h
  · exact along8 h
  · exact along9 h
  · exact along10 h
  · exact along11 h
  · exact along12 h
set_option maxHeartbeats 30000000 in
theorem witness (h : Root x) : Witness target (centers x) (x 92) := by
  choose t ht near using angle h
  let θ : ℕ → ℝ := fun i => if hi : i < 13 then t ⟨i,hi⟩ else t 0 + 2*π
  have arcs (i : Fin 13) : θ i ≤ θ (i.val+1) ∧ θ (i.val+1)-θ i < π ∧
      d (Plantri.pt (θ i)) (centers x (labels i)) ≤ x 92 ∧
      d (Plantri.pt (θ (i.val+1))) (centers x (labels i)) ≤ x 92 := by
    fin_cases i
    · change t 0 ≤ t 1 ∧ t 1-t 0 < π ∧
          d (Plantri.pt (t 0)) (centers x 0) ≤ x 92 ∧
          d (Plantri.pt (t 1)) (centers x 0) ≤ x 92
      have a := abs_le.mp (near 0)
      have b := abs_le.mp (near 1)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 0,ht 1]
      exact ⟨(rod2 h).le,(rod0 h).le⟩
    · change t 1 ≤ t 2 ∧ t 2-t 1 < π ∧
          d (Plantri.pt (t 1)) (centers x 1) ≤ x 92 ∧
          d (Plantri.pt (t 2)) (centers x 1) ≤ x 92
      have a := abs_le.mp (near 1)
      have b := abs_le.mp (near 2)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 1,ht 2]
      exact ⟨(rod1 h).le,(rod4 h).le⟩
    · change t 2 ≤ t 3 ∧ t 3-t 2 < π ∧
          d (Plantri.pt (t 2)) (centers x 2) ≤ x 92 ∧
          d (Plantri.pt (t 3)) (centers x 2) ≤ x 92
      have a := abs_le.mp (near 2)
      have b := abs_le.mp (near 3)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 2,ht 3]
      exact ⟨(rod5 h).le,(rod6 h).le⟩
    · change t 3 ≤ t 4 ∧ t 4-t 3 < π ∧
          d (Plantri.pt (t 3)) (centers x 3) ≤ x 92 ∧
          d (Plantri.pt (t 4)) (centers x 3) ≤ x 92
      have a := abs_le.mp (near 3)
      have b := abs_le.mp (near 4)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 3,ht 4]
      exact ⟨(rod7 h).le,(rod8 h).le⟩
    · change t 4 ≤ t 5 ∧ t 5-t 4 < π ∧
          d (Plantri.pt (t 4)) (centers x 4) ≤ x 92 ∧
          d (Plantri.pt (t 5)) (centers x 4) ≤ x 92
      have a := abs_le.mp (near 4)
      have b := abs_le.mp (near 5)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 4,ht 5]
      exact ⟨(rod9 h).le,(rod10 h).le⟩
    · change t 5 ≤ t 6 ∧ t 6-t 5 < π ∧
          d (Plantri.pt (t 5)) (centers x 5) ≤ x 92 ∧
          d (Plantri.pt (t 6)) (centers x 5) ≤ x 92
      have a := abs_le.mp (near 5)
      have b := abs_le.mp (near 6)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 5,ht 6]
      exact ⟨(rod11 h).le,(rod12 h).le⟩
    · change t 6 ≤ t 7 ∧ t 7-t 6 < π ∧
          d (Plantri.pt (t 6)) (centers x 6) ≤ x 92 ∧
          d (Plantri.pt (t 7)) (centers x 6) ≤ x 92
      have a := abs_le.mp (near 6)
      have b := abs_le.mp (near 7)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 6,ht 7]
      exact ⟨(rod13 h).le,(rod14 h).le⟩
    · change t 7 ≤ t 8 ∧ t 8-t 7 < π ∧
          d (Plantri.pt (t 7)) (centers x 20) ≤ x 92 ∧
          d (Plantri.pt (t 8)) (centers x 20) ≤ x 92
      have a := abs_le.mp (near 7)
      have b := abs_le.mp (near 8)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 7,ht 8]
      exact ⟨(rod15 h).le,(rod25 h).le⟩
    · change t 8 ≤ t 9 ∧ t 9-t 8 < π ∧
          d (Plantri.pt (t 8)) (centers x 19) ≤ x 92 ∧
          d (Plantri.pt (t 9)) (centers x 19) ≤ x 92
      have a := abs_le.mp (near 8)
      have b := abs_le.mp (near 9)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 8,ht 9]
      exact ⟨(rod24 h).le,(rod19 h).le⟩
    · change t 9 ≤ t 10 ∧ t 10-t 9 < π ∧
          d (Plantri.pt (t 9)) (centers x 7) ≤ x 92 ∧
          d (Plantri.pt (t 10)) (centers x 7) ≤ x 92
      have a := abs_le.mp (near 9)
      have b := abs_le.mp (near 10)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 9,ht 10]
      exact ⟨(rod18 h).le,(rod16 h).le⟩
    · change t 10 ≤ t 11 ∧ t 11-t 10 < π ∧
          d (Plantri.pt (t 10)) (centers x 8) ≤ x 92 ∧
          d (Plantri.pt (t 11)) (centers x 8) ≤ x 92
      have a := abs_le.mp (near 10)
      have b := abs_le.mp (near 11)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 10,ht 11]
      exact ⟨(rod17 h).le,(rod20 h).le⟩
    · change t 11 ≤ t 12 ∧ t 12-t 11 < π ∧
          d (Plantri.pt (t 11)) (centers x 9) ≤ x 92 ∧
          d (Plantri.pt (t 12)) (centers x 9) ≤ x 92
      have a := abs_le.mp (near 11)
      have b := abs_le.mp (near 12)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 11,ht 12]
      exact ⟨(rod21 h).le,(rod22 h).le⟩
    · change t 12 ≤ t 0 + 2*π ∧ t 0 + 2*π-t 12 < π ∧
          d (Plantri.pt (t 12)) (centers x 10) ≤ x 92 ∧
          d (Plantri.pt (t 0 + 2*π)) (centers x 10) ≤ x 92
      have a := abs_le.mp (near 12)
      have b := abs_le.mp (near 0)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [Plantri.wrap,ht 12,ht 0]
      exact ⟨(rod23 h).le,(rod3 h).le⟩
  constructor
  · refine ⟨13,by decide,labels,θ,rfl,rfl,?_,?_,?_⟩
    · intro i hi j hj eq
      exact (by decide +kernel : ∀ i j : Fin 13, labels i = labels j → i.val = j.val) ⟨i,hi⟩ ⟨j,hj⟩ eq
    · intro p
      rw [(by decide +kernel : ∀ y, y ∈ target.b ↔ ∃ i : Fin 13, y = (labels i,labels (i.val+1))) p]
      exact ⟨fun ⟨i,e⟩ => ⟨i,i.isLt,e⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
    intro i hi
    obtain ⟨a,b,c,d⟩ := arcs ⟨i,hi⟩
    exact ⟨a,arc_inside b (rangeSq h).2 c d⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (by decide +kernel : ∀ y ∈ target.f, ∃ i : Fin 27, y = triangles i) p hp
  fin_cases i
  · exact ⟨(x 64, x 65),inside0 h,(rod26 h).le,(rod27 h).le,(rod28 h).le⟩
  · exact ⟨((5787861/10000000), (2154336/10000000)),inside2 h,slack2_0 h,slack2_15 h,slack2_14 h⟩
  · exact ⟨((6884318/10000000), (0/10000000)),inside1 h,slack1_0 h,slack1_14 h,slack1_10 h⟩
  · exact ⟨((4096807/10000000), (5831264/10000000)),inside3 h,slack3_15 h,slack3_1 h,slack3_2 h⟩
  · exact ⟨(x 68, x 69),inside5 h,(rod33 h).le,(rod32 h).le,(rod34 h).le⟩
  · exact ⟨(x 66, x 67),inside4 h,(rod31 h).le,(rod29 h).le,(rod30 h).le⟩
  · exact ⟨((-2187481/10000000), (6542302/10000000)),inside6 h,slack6_16 h,slack6_3 h,slack6_4 h⟩
  · exact ⟨(x 70, x 71),inside8 h,(rod37 h).le,(rod35 h).le,(rod36 h).le⟩
  · exact ⟨((-5594855/10000000), (4209104/10000000)),inside7 h,slack7_11 h,slack7_4 h,slack7_5 h⟩
  · exact ⟨(x 72, x 73),inside9 h,(rod40 h).le,(rod38 h).le,(rod39 h).le⟩
  · exact ⟨(x 74, x 75),inside10 h,(rod42 h).le,(rod41 h).le,(rod43 h).le⟩
  · exact ⟨(x 76, x 77),inside11 h,(rod45 h).le,(rod44 h).le,(rod46 h).le⟩
  · exact ⟨((5787861/10000000), (-2154336/10000000)),inside17 h,slack17_10 h,slack17_14 h,slack17_13 h⟩
  · exact ⟨(x 82, x 83),inside16 h,(rod54 h).le,(rod55 h).le,(rod53 h).le⟩
  · exact ⟨((4096807/10000000), (-5831264/10000000)),inside14 h,slack14_9 h,slack14_13 h,slack14_8 h⟩
  · exact ⟨(x 80, x 81),inside15 h,(rod50 h).le,(rod52 h).le,(rod51 h).le⟩
  · exact ⟨(x 78, x 79),inside12 h,(rod48 h).le,(rod49 h).le,(rod47 h).le⟩
  · exact ⟨((-2187481/10000000), (-6542302/10000000)),inside13 h,slack13_7 h,slack13_12 h,slack13_19 h⟩
  · exact ⟨((-1416546/10000000), (2089838/10000000)),inside18 h,slack18_16 h,slack18_11 h,slack18_17 h⟩
  · exact ⟨(x 84, x 85),inside19 h,(rod57 h).le,(rod56 h).le,(rod58 h).le⟩
  · exact ⟨(x 90, x 91),inside25 h,(rod65 h).le,(rod66 h).le,(rod67 h).le⟩
  · exact ⟨((2229168/10000000), (1327981/10000000)),inside24 h,slack24_14 h,slack24_15 h,slack24_17 h⟩
  · exact ⟨((2229168/10000000), (-1327981/10000000)),inside23 h,slack23_13 h,slack23_14 h,slack23_17 h⟩
  · exact ⟨(x 86, x 87),inside20 h,(rod59 h).le,(rod60 h).le,(rod61 h).le⟩
  · exact ⟨((-1416546/10000000), (-2089838/10000000)),inside21 h,slack21_12 h,slack21_17 h,slack21_18 h⟩
  · exact ⟨(x 88, x 89),inside22 h,(rod64 h).le,(rod62 h).le,(rod63 h).le⟩
  · exact ⟨((-5594855/10000000), (-4209104/10000000)),inside26 h,slack26_19 h,slack26_18 h,slack26_20 h⟩
theorem realized : Covers (centers solution) (candidate^2) := by
  have hs : 0 ≤ solution 92 := by linarith [(rangeSq root).1]
  rw [candidate,sq_sqrt hs]
  exact witness_covers disk (witness root)

#print axioms witness
#print axioms realized
end
end Cover21
