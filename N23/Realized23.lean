import Network23
import Rods23
import Along23
import Slack23
import Candidate23

namespace Cover23
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {x : Z}

def labels (i : ℕ) : Fin 23 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0] : List (Fin 23))[i]?.getD 0
def triangles (i : Fin 29) : Face 23 := ([(18, 22, 17), (19, 22, 18), (20, 22, 19), (21, 22, 20), (16, 17, 22), (15, 22, 21), (15, 16, 22), (7, 18, 17), (9, 19, 18), (11, 20, 19), (16, 5, 17), (13, 21, 20), (15, 3, 16), (0, 15, 21), (14, 0, 21), (13, 14, 21), (12, 13, 20), (11, 12, 20), (10, 11, 19), (9, 10, 19), (8, 9, 18), (7, 8, 18), (6, 7, 17), (5, 6, 17), (4, 5, 16), (3, 4, 16), (2, 3, 15), (1, 2, 15), (0, 1, 15)] : List (Face 23))[i.val]?.getD (0,0,0)
def ref : Fin 15 → ℝ
  | 0 => 0*Grid.unit
  | 1 => 426806*Grid.unit
  | 2 => 1148535*Grid.unit
  | 3 => 1870265*Grid.unit
  | 4 => 2297071*Grid.unit
  | 5 => 3072014*Grid.unit
  | 6 => 3657882*Grid.unit
  | 7 => 4436424*Grid.unit
  | 8 => 5054343*Grid.unit
  | 9 => 5832090*Grid.unit
  | 10 => 6464981*Grid.unit
  | 11 => 7242728*Grid.unit
  | 12 => 7860646*Grid.unit
  | 13 => 8639188*Grid.unit
  | _ => 9225056*Grid.unit
theorem angle (h : Root x) (i : Fin 15) :
    ∃ t, Plantri.pt t = corners x i ∧ |t-ref i| ≤ 100000*Grid.unit := by
  apply close_angle
  · fin_cases i
    · change DiskCover.sq (1,0) = 1; norm_num [DiskCover.sq]
    · exact sphere0 h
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
    · exact sphere13 h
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
  · exact along13 h
  · exact along14 h
set_option maxHeartbeats 30000000 in
theorem witness (h : Root x) : Witness Independent23.net (centers x) (x 120) := by
  choose t ht near using angle h
  let θ : ℕ → ℝ := fun i => if hi : i < 15 then t ⟨i,hi⟩ else t 0 + 2*π
  have arcs (i : Fin 15) : θ i ≤ θ (i.val+1) ∧ θ (i.val+1)-θ i < π ∧
      d (Plantri.pt (θ i)) (centers x (Independent23.rimSite i)) ≤ x 120 ∧
      d (Plantri.pt (θ (i.val+1))) (centers x (Independent23.rimSite i)) ≤ x 120 := by
    fin_cases i
    · change t 0 ≤ t 1 ∧ t 1-t 0 < π ∧
          d (Plantri.pt (t 0)) (centers x 0) ≤ x 120 ∧
          d (Plantri.pt (t 1)) (centers x 0) ≤ x 120
      have a := abs_le.mp (near 0)
      have b := abs_le.mp (near 1)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 0,ht 1]
      exact ⟨(rod2 h).le,(rod0 h).le⟩
    · change t 1 ≤ t 2 ∧ t 2-t 1 < π ∧
          d (Plantri.pt (t 1)) (centers x 1) ≤ x 120 ∧
          d (Plantri.pt (t 2)) (centers x 1) ≤ x 120
      have a := abs_le.mp (near 1)
      have b := abs_le.mp (near 2)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 1,ht 2]
      exact ⟨(rod1 h).le,(rod4 h).le⟩
    · change t 2 ≤ t 3 ∧ t 3-t 2 < π ∧
          d (Plantri.pt (t 2)) (centers x 2) ≤ x 120 ∧
          d (Plantri.pt (t 3)) (centers x 2) ≤ x 120
      have a := abs_le.mp (near 2)
      have b := abs_le.mp (near 3)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 2,ht 3]
      exact ⟨(rod5 h).le,(rod6 h).le⟩
    · change t 3 ≤ t 4 ∧ t 4-t 3 < π ∧
          d (Plantri.pt (t 3)) (centers x 3) ≤ x 120 ∧
          d (Plantri.pt (t 4)) (centers x 3) ≤ x 120
      have a := abs_le.mp (near 3)
      have b := abs_le.mp (near 4)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 3,ht 4]
      exact ⟨(rod7 h).le,(rod8 h).le⟩
    · change t 4 ≤ t 5 ∧ t 5-t 4 < π ∧
          d (Plantri.pt (t 4)) (centers x 4) ≤ x 120 ∧
          d (Plantri.pt (t 5)) (centers x 4) ≤ x 120
      have a := abs_le.mp (near 4)
      have b := abs_le.mp (near 5)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 4,ht 5]
      exact ⟨(rod9 h).le,(rod10 h).le⟩
    · change t 5 ≤ t 6 ∧ t 6-t 5 < π ∧
          d (Plantri.pt (t 5)) (centers x 5) ≤ x 120 ∧
          d (Plantri.pt (t 6)) (centers x 5) ≤ x 120
      have a := abs_le.mp (near 5)
      have b := abs_le.mp (near 6)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 5,ht 6]
      exact ⟨(rod11 h).le,(rod12 h).le⟩
    · change t 6 ≤ t 7 ∧ t 7-t 6 < π ∧
          d (Plantri.pt (t 6)) (centers x 6) ≤ x 120 ∧
          d (Plantri.pt (t 7)) (centers x 6) ≤ x 120
      have a := abs_le.mp (near 6)
      have b := abs_le.mp (near 7)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 6,ht 7]
      exact ⟨(rod13 h).le,(rod14 h).le⟩
    · change t 7 ≤ t 8 ∧ t 8-t 7 < π ∧
          d (Plantri.pt (t 7)) (centers x 7) ≤ x 120 ∧
          d (Plantri.pt (t 8)) (centers x 7) ≤ x 120
      have a := abs_le.mp (near 7)
      have b := abs_le.mp (near 8)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 7,ht 8]
      exact ⟨(rod15 h).le,(rod16 h).le⟩
    · change t 8 ≤ t 9 ∧ t 9-t 8 < π ∧
          d (Plantri.pt (t 8)) (centers x 8) ≤ x 120 ∧
          d (Plantri.pt (t 9)) (centers x 8) ≤ x 120
      have a := abs_le.mp (near 8)
      have b := abs_le.mp (near 9)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 8,ht 9]
      exact ⟨(rod17 h).le,(rod18 h).le⟩
    · change t 9 ≤ t 10 ∧ t 10-t 9 < π ∧
          d (Plantri.pt (t 9)) (centers x 9) ≤ x 120 ∧
          d (Plantri.pt (t 10)) (centers x 9) ≤ x 120
      have a := abs_le.mp (near 9)
      have b := abs_le.mp (near 10)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 9,ht 10]
      exact ⟨(rod19 h).le,(rod20 h).le⟩
    · change t 10 ≤ t 11 ∧ t 11-t 10 < π ∧
          d (Plantri.pt (t 10)) (centers x 10) ≤ x 120 ∧
          d (Plantri.pt (t 11)) (centers x 10) ≤ x 120
      have a := abs_le.mp (near 10)
      have b := abs_le.mp (near 11)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 10,ht 11]
      exact ⟨(rod21 h).le,(rod22 h).le⟩
    · change t 11 ≤ t 12 ∧ t 12-t 11 < π ∧
          d (Plantri.pt (t 11)) (centers x 11) ≤ x 120 ∧
          d (Plantri.pt (t 12)) (centers x 11) ≤ x 120
      have a := abs_le.mp (near 11)
      have b := abs_le.mp (near 12)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 11,ht 12]
      exact ⟨(rod23 h).le,(rod24 h).le⟩
    · change t 12 ≤ t 13 ∧ t 13-t 12 < π ∧
          d (Plantri.pt (t 12)) (centers x 12) ≤ x 120 ∧
          d (Plantri.pt (t 13)) (centers x 12) ≤ x 120
      have a := abs_le.mp (near 12)
      have b := abs_le.mp (near 13)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 12,ht 13]
      exact ⟨(rod25 h).le,(rod26 h).le⟩
    · change t 13 ≤ t 14 ∧ t 14-t 13 < π ∧
          d (Plantri.pt (t 13)) (centers x 13) ≤ x 120 ∧
          d (Plantri.pt (t 14)) (centers x 13) ≤ x 120
      have a := abs_le.mp (near 13)
      have b := abs_le.mp (near 14)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 13,ht 14]
      exact ⟨(rod27 h).le,(rod28 h).le⟩
    · change t 14 ≤ t 0 + 2*π ∧ t 0 + 2*π-t 14 < π ∧
          d (Plantri.pt (t 14)) (centers x 14) ≤ x 120 ∧
          d (Plantri.pt (t 0 + 2*π)) (centers x 14) ≤ x 120
      have a := abs_le.mp (near 14)
      have b := abs_le.mp (near 0)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [Plantri.wrap,ht 14,ht 0]
      exact ⟨(rod29 h).le,(rod3 h).le⟩
  constructor
  · refine ⟨15,by decide,Independent23.rimSite,θ,rfl,rfl,?_,?_,?_⟩
    · intro i hi j hj eq
      exact (by decide +kernel : ∀ i j : Fin 15, Independent23.rimSite i = Independent23.rimSite j → i.val = j.val) ⟨i,hi⟩ ⟨j,hj⟩ eq
    · exact Independent23.rimEq
    intro i hi
    obtain ⟨a,b,c,d⟩ := arcs ⟨i,hi⟩
    exact ⟨a,arc_inside b (rangeSq h).2 c d⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (by decide +kernel : ∀ y ∈ Independent23.faces, ∃ i : Fin 29, y = triangles i) p (List.mem_toFinset.mp hp)
  fin_cases i
  · exact ⟨(x 112, x 113),inside0 h,(rod88 h).le,(rod89 h).le,(rod87 h).le⟩
  · exact ⟨(x 114, x 115),inside1 h,(rod91 h).le,(rod92 h).le,(rod90 h).le⟩
  · exact ⟨(x 116, x 117),inside2 h,(rod94 h).le,(rod95 h).le,(rod93 h).le⟩
  · exact ⟨(x 118, x 119),inside3 h,(rod97 h).le,(rod98 h).le,(rod96 h).le⟩
  · exact ⟨(x 110, x 111),inside4 h,(rod84 h).le,(rod85 h).le,(rod86 h).le⟩
  · exact ⟨(x 108, x 109),inside5 h,(rod81 h).le,(rod83 h).le,(rod82 h).le⟩
  · exact ⟨(x 106, x 107),inside6 h,(rod78 h).le,(rod79 h).le,(rod80 h).le⟩
  · exact ⟨(x 88, x 89),inside7 h,(rod51 h).le,(rod53 h).le,(rod52 h).le⟩
  · exact ⟨(x 94, x 95),inside8 h,(rod60 h).le,(rod62 h).le,(rod61 h).le⟩
  · exact ⟨(x 100, x 101),inside9 h,(rod69 h).le,(rod71 h).le,(rod70 h).le⟩
  · exact ⟨(x 82, x 83),inside10 h,(rod43 h).le,(rod42 h).le,(rod44 h).le⟩
  · exact ⟨(x 104, x 105),inside11 h,(rod75 h).le,(rod77 h).le,(rod76 h).le⟩
  · exact ⟨(x 78, x 79),inside12 h,(rod37 h).le,(rod36 h).le,(rod38 h).le⟩
  · exact ⟨(x 74, x 75),inside13 h,(rod30 h).le,(rod31 h).le,(rod32 h).le⟩
  · exact ⟨((6735143/10000000), (-990201/10000000)),inside14 h,slack14_14 h,slack14_0 h,slack14_21 h⟩
  · exact ⟨(x 102, x 103),inside15 h,(rod72 h).le,(rod73 h).le,(rod74 h).le⟩
  · exact ⟨((3944133/10000000), (-5612799/10000000)),inside16 h,slack16_12 h,slack16_13 h,slack16_20 h⟩
  · exact ⟨(x 98, x 99),inside17 h,(rod66 h).le,(rod67 h).le,(rod68 h).le⟩
  · exact ⟨(x 96, x 97),inside18 h,(rod63 h).le,(rod64 h).le,(rod65 h).le⟩
  · exact ⟨(x 92, x 93),inside19 h,(rod57 h).le,(rod58 h).le,(rod59 h).le⟩
  · exact ⟨(x 90, x 91),inside20 h,(rod54 h).le,(rod55 h).le,(rod56 h).le⟩
  · exact ⟨(x 86, x 87),inside21 h,(rod48 h).le,(rod49 h).le,(rod50 h).le⟩
  · exact ⟨(x 84, x 85),inside22 h,(rod45 h).le,(rod46 h).le,(rod47 h).le⟩
  · exact ⟨((-5065704/10000000), (4625834/10000000)),inside23 h,slack23_5 h,slack23_6 h,slack23_17 h⟩
  · exact ⟨(x 80, x 81),inside24 h,(rod39 h).le,(rod40 h).le,(rod41 h).le⟩
  · exact ⟨((-125728/10000000), (6806382/10000000)),inside25 h,slack25_3 h,slack25_4 h,slack25_16 h⟩
  · exact ⟨((3220676/10000000), (5364462/10000000)),inside26 h,slack26_2 h,slack26_3 h,slack26_15 h⟩
  · exact ⟨(x 76, x 77),inside27 h,(rod33 h).le,(rod34 h).le,(rod35 h).le⟩
  · exact ⟨((5730454/10000000), (2512391/10000000)),inside28 h,slack28_0 h,slack28_1 h,slack28_15 h⟩
theorem realized : Covers (centers solution) (candidate^2) := by
  have hs : 0 ≤ solution 120 := by linarith [(rangeSq root).1]
  rw [candidate,sq_sqrt hs]
  exact TwentyOne.closed_covers Independent23.surface23 (witness root)

#print axioms witness
#print axioms realized
end
end Cover23
