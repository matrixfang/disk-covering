import Network24
import Rods24
import Along24
import Slack24
import Candidate24

namespace Cover24
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {x : Z}

def labels (i : ℕ) : Fin 24 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0] : List (Fin 24))[i]?.getD 0
def triangles (i : Fin 31) : Face 24 := ([(15, 16, 23), (16, 17, 23), (17, 18, 23), (18, 19, 23), (19, 20, 23), (20, 21, 23), (21, 22, 23), (22, 15, 23), (7, 8, 15), (8, 16, 15), (8, 9, 16), (9, 10, 16), (10, 17, 16), (10, 11, 17), (11, 12, 17), (12, 18, 17), (12, 13, 18), (13, 14, 18), (14, 19, 18), (14, 0, 19), (0, 20, 19), (0, 1, 20), (1, 2, 20), (2, 21, 20), (2, 3, 21), (3, 4, 21), (4, 22, 21), (4, 5, 22), (5, 6, 22), (6, 15, 22), (6, 7, 15)] : List (Face 24))[i.val]?.getD (0,0,0)
def ref : Fin 15 → ℝ
  | 0 => 0*Grid.unit
  | 1 => 672062*Grid.unit
  | 2 => 1381931*Grid.unit
  | 3 => 2004069*Grid.unit
  | 4 => 2731920*Grid.unit
  | 5 => 3303455*Grid.unit
  | 6 => 4058207*Grid.unit
  | 7 => 4630484*Grid.unit
  | 8 => 5369516*Grid.unit
  | 9 => 5941793*Grid.unit
  | 10 => 6696545*Grid.unit
  | 11 => 7268080*Grid.unit
  | 12 => 7995931*Grid.unit
  | 13 => 8618069*Grid.unit
  | _ => 9327938*Grid.unit
theorem angle (h : Root x) (i : Fin 15) :
    ∃ t, Plantri.pt t = corners x i ∧ |t-ref i| ≤ 100000*Grid.unit := by
  apply close_angle
  · fin_cases i
    · change DiskCover.sq (1,0) = 1; norm_num [DiskCover.sq]
    · exact sphere8 h
    · exact sphere9 h
    · exact sphere10 h
    · exact sphere11 h
    · exact sphere12 h
    · exact sphere13 h
    · exact sphere1 h
    · exact sphere0 h
    · exact sphere2 h
    · exact sphere3 h
    · exact sphere4 h
    · exact sphere5 h
    · exact sphere6 h
    · exact sphere7 h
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
theorem witness (h : Root x) : Witness Independent24.net (centers x) (x 114) := by
  choose t ht near using angle h
  let θ : ℕ → ℝ := fun i => if hi : i < 15 then t ⟨i,hi⟩ else t 0 + 2*π
  have arcs (i : Fin 15) : θ i ≤ θ (i.val+1) ∧ θ (i.val+1)-θ i < π ∧
      d (Plantri.pt (θ i)) (centers x (Independent24.rimSite i)) ≤ x 114 ∧
      d (Plantri.pt (θ (i.val+1))) (centers x (Independent24.rimSite i)) ≤ x 114 := by
    fin_cases i
    · change t 0 ≤ t 1 ∧ t 1-t 0 < π ∧
          d (Plantri.pt (t 0)) (centers x 0) ≤ x 114 ∧
          d (Plantri.pt (t 1)) (centers x 0) ≤ x 114
      have a := abs_le.mp (near 0)
      have b := abs_le.mp (near 1)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 0,ht 1]
      exact ⟨(rod17 h).le,(rod18 h).le⟩
    · change t 1 ≤ t 2 ∧ t 2-t 1 < π ∧
          d (Plantri.pt (t 1)) (centers x 1) ≤ x 114 ∧
          d (Plantri.pt (t 2)) (centers x 1) ≤ x 114
      have a := abs_le.mp (near 1)
      have b := abs_le.mp (near 2)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 1,ht 2]
      exact ⟨(rod19 h).le,(rod20 h).le⟩
    · change t 2 ≤ t 3 ∧ t 3-t 2 < π ∧
          d (Plantri.pt (t 2)) (centers x 2) ≤ x 114 ∧
          d (Plantri.pt (t 3)) (centers x 2) ≤ x 114
      have a := abs_le.mp (near 2)
      have b := abs_le.mp (near 3)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 2,ht 3]
      exact ⟨(rod21 h).le,(rod22 h).le⟩
    · change t 3 ≤ t 4 ∧ t 4-t 3 < π ∧
          d (Plantri.pt (t 3)) (centers x 3) ≤ x 114 ∧
          d (Plantri.pt (t 4)) (centers x 3) ≤ x 114
      have a := abs_le.mp (near 3)
      have b := abs_le.mp (near 4)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 3,ht 4]
      exact ⟨(rod23 h).le,(rod24 h).le⟩
    · change t 4 ≤ t 5 ∧ t 5-t 4 < π ∧
          d (Plantri.pt (t 4)) (centers x 4) ≤ x 114 ∧
          d (Plantri.pt (t 5)) (centers x 4) ≤ x 114
      have a := abs_le.mp (near 4)
      have b := abs_le.mp (near 5)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 4,ht 5]
      exact ⟨(rod25 h).le,(rod26 h).le⟩
    · change t 5 ≤ t 6 ∧ t 6-t 5 < π ∧
          d (Plantri.pt (t 5)) (centers x 5) ≤ x 114 ∧
          d (Plantri.pt (t 6)) (centers x 5) ≤ x 114
      have a := abs_le.mp (near 5)
      have b := abs_le.mp (near 6)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 5,ht 6]
      exact ⟨(rod27 h).le,(rod28 h).le⟩
    · change t 6 ≤ t 7 ∧ t 7-t 6 < π ∧
          d (Plantri.pt (t 6)) (centers x 6) ≤ x 114 ∧
          d (Plantri.pt (t 7)) (centers x 6) ≤ x 114
      have a := abs_le.mp (near 6)
      have b := abs_le.mp (near 7)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 6,ht 7]
      exact ⟨(rod29 h).le,(rod3 h).le⟩
    · change t 7 ≤ t 8 ∧ t 8-t 7 < π ∧
          d (Plantri.pt (t 7)) (centers x 7) ≤ x 114 ∧
          d (Plantri.pt (t 8)) (centers x 7) ≤ x 114
      have a := abs_le.mp (near 7)
      have b := abs_le.mp (near 8)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 7,ht 8]
      exact ⟨(rod2 h).le,(rod0 h).le⟩
    · change t 8 ≤ t 9 ∧ t 9-t 8 < π ∧
          d (Plantri.pt (t 8)) (centers x 8) ≤ x 114 ∧
          d (Plantri.pt (t 9)) (centers x 8) ≤ x 114
      have a := abs_le.mp (near 8)
      have b := abs_le.mp (near 9)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 8,ht 9]
      exact ⟨(rod1 h).le,(rod4 h).le⟩
    · change t 9 ≤ t 10 ∧ t 10-t 9 < π ∧
          d (Plantri.pt (t 9)) (centers x 9) ≤ x 114 ∧
          d (Plantri.pt (t 10)) (centers x 9) ≤ x 114
      have a := abs_le.mp (near 9)
      have b := abs_le.mp (near 10)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 9,ht 10]
      exact ⟨(rod5 h).le,(rod6 h).le⟩
    · change t 10 ≤ t 11 ∧ t 11-t 10 < π ∧
          d (Plantri.pt (t 10)) (centers x 10) ≤ x 114 ∧
          d (Plantri.pt (t 11)) (centers x 10) ≤ x 114
      have a := abs_le.mp (near 10)
      have b := abs_le.mp (near 11)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 10,ht 11]
      exact ⟨(rod7 h).le,(rod8 h).le⟩
    · change t 11 ≤ t 12 ∧ t 12-t 11 < π ∧
          d (Plantri.pt (t 11)) (centers x 11) ≤ x 114 ∧
          d (Plantri.pt (t 12)) (centers x 11) ≤ x 114
      have a := abs_le.mp (near 11)
      have b := abs_le.mp (near 12)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 11,ht 12]
      exact ⟨(rod9 h).le,(rod10 h).le⟩
    · change t 12 ≤ t 13 ∧ t 13-t 12 < π ∧
          d (Plantri.pt (t 12)) (centers x 12) ≤ x 114 ∧
          d (Plantri.pt (t 13)) (centers x 12) ≤ x 114
      have a := abs_le.mp (near 12)
      have b := abs_le.mp (near 13)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 12,ht 13]
      exact ⟨(rod11 h).le,(rod12 h).le⟩
    · change t 13 ≤ t 14 ∧ t 14-t 13 < π ∧
          d (Plantri.pt (t 13)) (centers x 13) ≤ x 114 ∧
          d (Plantri.pt (t 14)) (centers x 13) ≤ x 114
      have a := abs_le.mp (near 13)
      have b := abs_le.mp (near 14)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [ht 13,ht 14]
      exact ⟨(rod13 h).le,(rod14 h).le⟩
    · change t 14 ≤ t 0 + 2*π ∧ t 0 + 2*π-t 14 < π ∧
          d (Plantri.pt (t 14)) (centers x 14) ≤ x 114 ∧
          d (Plantri.pt (t 0 + 2*π)) (centers x 14) ≤ x 114
      have a := abs_le.mp (near 14)
      have b := abs_le.mp (near 0)
      norm_num [ref,Grid.unit] at a b
      refine ⟨by linarith only [a,b,pi_pos],by linarith only [a,b,pi_pos],?_⟩
      rw [Plantri.wrap,ht 14,ht 0]
      exact ⟨(rod15 h).le,(rod16 h).le⟩
  constructor
  · refine ⟨15,by decide,Independent24.rimSite,θ,rfl,rfl,?_,?_,?_⟩
    · intro i hi j hj eq
      exact (by decide +kernel : ∀ i j : Fin 15, Independent24.rimSite i = Independent24.rimSite j → i.val = j.val) ⟨i,hi⟩ ⟨j,hj⟩ eq
    · exact Independent24.rimEq
    intro i hi
    obtain ⟨a,b,c,d⟩ := arcs ⟨i,hi⟩
    exact ⟨a,arc_inside b (rangeSq h).2 c d⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (by decide +kernel : ∀ y ∈ Independent24.faces, ∃ i : Fin 31, y = triangles i) p (List.mem_toFinset.mp hp)
  fin_cases i
  · exact ⟨(x 102, x 103),inside0 h,(rod72 h).le,(rod73 h).le,(rod74 h).le⟩
  · exact ⟨(x 106, x 107),inside1 h,(rod78 h).le,(rod79 h).le,(rod80 h).le⟩
  · exact ⟨(x 108, x 109),inside2 h,(rod81 h).le,(rod82 h).le,(rod83 h).le⟩
  · exact ⟨((2260660/10000000), (-904206/10000000)),inside3 h,slack3_18 h,slack3_19 h,slack3_23 h⟩
  · exact ⟨((2260660/10000000), (904206/10000000)),inside4 h,slack4_19 h,slack4_20 h,slack4_23 h⟩
  · exact ⟨(x 110, x 111),inside5 h,(rod84 h).le,(rod85 h).le,(rod86 h).le⟩
  · exact ⟨(x 112, x 113),inside6 h,(rod87 h).le,(rod88 h).le,(rod89 h).le⟩
  · exact ⟨(x 104, x 105),inside7 h,(rod76 h).le,(rod75 h).le,(rod77 h).le⟩
  · exact ⟨(x 74, x 75),inside8 h,(rod30 h).le,(rod31 h).le,(rod32 h).le⟩
  · exact ⟨(x 80, x 81),inside9 h,(rod39 h).le,(rod41 h).le,(rod40 h).le⟩
  · exact ⟨(x 78, x 79),inside10 h,(rod36 h).le,(rod37 h).le,(rod38 h).le⟩
  · exact ⟨((-3868787/10000000), (-5647059/10000000)),inside11 h,slack11_9 h,slack11_10 h,slack11_16 h⟩
  · exact ⟨(x 82, x 83),inside12 h,(rod42 h).le,(rod44 h).le,(rod43 h).le⟩
  · exact ⟨((-432942/10000000), (-6631018/10000000)),inside13 h,slack13_10 h,slack13_11 h,slack13_17 h⟩
  · exact ⟨(x 84, x 85),inside14 h,(rod45 h).le,(rod46 h).le,(rod47 h).le⟩
  · exact ⟨(x 86, x 87),inside15 h,(rod48 h).le,(rod50 h).le,(rod49 h).le⟩
  · exact ⟨((4606850/10000000), (-4986518/10000000)),inside16 h,slack16_12 h,slack16_13 h,slack16_18 h⟩
  · exact ⟨(x 88, x 89),inside17 h,(rod51 h).le,(rod52 h).le,(rod53 h).le⟩
  · exact ⟨((5914290/10000000), (-1925757/10000000)),inside18 h,slack18_14 h,slack18_19 h,slack18_18 h⟩
  · exact ⟨((6808111/10000000), (0/10000000)),inside19 h,slack19_14 h,slack19_0 h,slack19_19 h⟩
  · exact ⟨((5914290/10000000), (1925757/10000000)),inside20 h,slack20_0 h,slack20_20 h,slack20_19 h⟩
  · exact ⟨(x 90, x 91),inside21 h,(rod54 h).le,(rod55 h).le,(rod56 h).le⟩
  · exact ⟨((4606850/10000000), (4986518/10000000)),inside22 h,slack22_1 h,slack22_2 h,slack22_20 h⟩
  · exact ⟨(x 94, x 95),inside23 h,(rod60 h).le,(rod62 h).le,(rod61 h).le⟩
  · exact ⟨(x 92, x 93),inside24 h,(rod57 h).le,(rod58 h).le,(rod59 h).le⟩
  · exact ⟨((-432942/10000000), (6631018/10000000)),inside25 h,slack25_3 h,slack25_4 h,slack25_21 h⟩
  · exact ⟨(x 96, x 97),inside26 h,(rod63 h).le,(rod65 h).le,(rod64 h).le⟩
  · exact ⟨((-3868787/10000000), (5647059/10000000)),inside27 h,slack27_4 h,slack27_5 h,slack27_22 h⟩
  · exact ⟨(x 98, x 99),inside28 h,(rod66 h).le,(rod67 h).le,(rod68 h).le⟩
  · exact ⟨(x 100, x 101),inside29 h,(rod69 h).le,(rod70 h).le,(rod71 h).le⟩
  · exact ⟨(x 76, x 77),inside30 h,(rod34 h).le,(rod33 h).le,(rod35 h).le⟩
theorem realized : Covers (centers solution) (candidate^2) := by
  have hs : 0 ≤ solution 114 := by linarith [(rangeSq root).1]
  rw [candidate,sq_sqrt hs]
  exact TwentyOne.closed_covers Independent24.surface24 (witness root)

end
end Cover24
