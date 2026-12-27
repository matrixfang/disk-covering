import DiskCovering.N21.Upper.Mesh21
import DiskCovering.N21.Upper.Rods21
import DiskCovering.N21.Classification.Along21
import DiskCovering.N21.Upper.Slack21
import DiskCovering.N21.Exact.Candidate21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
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

private def refIdx : Fin 13 → ℤ
  | 0 => 0
  | 1 => 775537
  | 2 => 1582266
  | 3 => 2322115
  | 4 => 3146349
  | 5 => 3823668
  | 6 => 4659170
  | 7 => 5340830
  | 8 => 6176332
  | 9 => 6853651
  | 10 => 7677885
  | 11 => 8417734
  | _ => 9224463

private theorem ref_eq (i : Fin 13) : ref i = (refIdx i : ℝ) * Grid.unit := by
  fin_cases i <;> norm_num [ref, refIdx]

private theorem arc_step {t1 t2 : ℝ} {i1 i2 : Fin 13}
    (h1 : |t1 - ref i1| ≤ 100000 * Grid.unit)
    (h2 : |t2 - ref i2| ≤ 100000 * Grid.unit)
    (ok : intLeBool (refIdx i1 + 200000) (refIdx i2) = true ∧
          intLtBool (refIdx i2 - refIdx i1 + 200000) 5000000 = true) :
    t1 ≤ t2 ∧ t2 - t1 < π := by
  rw [ref_eq] at h1 h2
  rw [intLeBool_iff] at ok
  have hle : (refIdx i1 : ℝ) + 200000 ≤ (refIdx i2 : ℝ) := by exact_mod_cast ok.1
  have hlt : (refIdx i2 : ℝ) - (refIdx i1 : ℝ) + 200000 < 5000000 := by
    exact_mod_cast (intLtBool_iff _ _).mp ok.2
  have hu : 0 < Grid.unit := by unfold Grid.unit; positivity
  have a := abs_le.mp h1
  have b := abs_le.mp h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hle hu.le]
  · have hpi : 5000000 * Grid.unit = π := by unfold Grid.unit; ring
    nlinarith [mul_lt_mul_of_pos_right hlt hu]

private theorem arc_wrap {t12 t0 : ℝ}
    (h12 : |t12 - ref 12| ≤ 100000 * Grid.unit)
    (h0 : |t0 - ref 0| ≤ 100000 * Grid.unit) :
    t12 ≤ t0 + 2 * π ∧ (t0 + 2 * π) - t12 < π := by
  have a := abs_le.mp h12
  have b := abs_le.mp h0
  norm_num [ref, Grid.unit] at a b
  exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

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

private theorem labels_inj : ∀ i j : Fin 13, labels i = labels j → i.val = j.val := by
  decide

private theorem targetB_eq :
    targetB = (List.finRange 13).map (fun i : Fin 13 => (labels i, labels (i.val + 1))) := rfl

private theorem targetF_eq :
    targetF = (List.finRange 27).map triangles := rfl

private theorem witness_arcs (h : Root x) (t : Fin 13 → ℝ)
    (ht : ∀ i, Plantri.pt (t i) = corners x i)
    (near : ∀ i, |t i - ref i| ≤ 100000 * Grid.unit) :
    let θ : ℕ → ℝ := fun i => if hi : i < 13 then t ⟨i, hi⟩ else t 0 + 2 * π
    ∀ i : Fin 13, θ i ≤ θ (i.val + 1) ∧ θ (i.val + 1) - θ i < π ∧
      d (Plantri.pt (θ i)) (centers x (labels i)) ≤ x 92 ∧
      d (Plantri.pt (θ (i.val + 1))) (centers x (labels i)) ≤ x 92 := by
  intro θ i
  fin_cases i
  · obtain ⟨u, v⟩ := arc_step (near 0) (near 1) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 0)) (centers x 0) ≤ x 92 ∧ d (Plantri.pt (t 1)) (centers x 0) ≤ x 92
    rw [ht 0, ht 1]; exact ⟨(rod2 h).le, (rod0 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 1) (near 2) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 1)) (centers x 1) ≤ x 92 ∧ d (Plantri.pt (t 2)) (centers x 1) ≤ x 92
    rw [ht 1, ht 2]; exact ⟨(rod1 h).le, (rod4 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 2) (near 3) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 2)) (centers x 2) ≤ x 92 ∧ d (Plantri.pt (t 3)) (centers x 2) ≤ x 92
    rw [ht 2, ht 3]; exact ⟨(rod5 h).le, (rod6 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 3) (near 4) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 3)) (centers x 3) ≤ x 92 ∧ d (Plantri.pt (t 4)) (centers x 3) ≤ x 92
    rw [ht 3, ht 4]; exact ⟨(rod7 h).le, (rod8 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 4) (near 5) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 4)) (centers x 4) ≤ x 92 ∧ d (Plantri.pt (t 5)) (centers x 4) ≤ x 92
    rw [ht 4, ht 5]; exact ⟨(rod9 h).le, (rod10 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 5) (near 6) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 5)) (centers x 5) ≤ x 92 ∧ d (Plantri.pt (t 6)) (centers x 5) ≤ x 92
    rw [ht 5, ht 6]; exact ⟨(rod11 h).le, (rod12 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 6) (near 7) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 6)) (centers x 6) ≤ x 92 ∧ d (Plantri.pt (t 7)) (centers x 6) ≤ x 92
    rw [ht 6, ht 7]; exact ⟨(rod13 h).le, (rod14 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 7) (near 8) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 7)) (centers x 20) ≤ x 92 ∧ d (Plantri.pt (t 8)) (centers x 20) ≤ x 92
    rw [ht 7, ht 8]; exact ⟨(rod15 h).le, (rod25 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 8) (near 9) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 8)) (centers x 19) ≤ x 92 ∧ d (Plantri.pt (t 9)) (centers x 19) ≤ x 92
    rw [ht 8, ht 9]; exact ⟨(rod24 h).le, (rod19 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 9) (near 10) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 9)) (centers x 7) ≤ x 92 ∧ d (Plantri.pt (t 10)) (centers x 7) ≤ x 92
    rw [ht 9, ht 10]; exact ⟨(rod18 h).le, (rod16 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 10) (near 11) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 10)) (centers x 8) ≤ x 92 ∧ d (Plantri.pt (t 11)) (centers x 8) ≤ x 92
    rw [ht 10, ht 11]; exact ⟨(rod17 h).le, (rod20 h).le⟩
  · obtain ⟨u, v⟩ := arc_step (near 11) (near 12) ⟨rfl, rfl⟩
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 11)) (centers x 9) ≤ x 92 ∧ d (Plantri.pt (t 12)) (centers x 9) ≤ x 92
    rw [ht 11, ht 12]; exact ⟨(rod21 h).le, (rod22 h).le⟩
  · obtain ⟨u, v⟩ := arc_wrap (near 12) (near 0)
    refine ⟨u, v, ?_⟩
    change d (Plantri.pt (t 12)) (centers x 10) ≤ x 92 ∧ d (Plantri.pt (t 0 + 2 * π)) (centers x 10) ≤ x 92
    rw [Plantri.wrap, ht 12, ht 0]; exact ⟨(rod23 h).le, (rod3 h).le⟩

private theorem witness_face (h : Root x) (i : Fin 27) :
    let p := triangles i
    ∃ q ∈ D, d q (centers x p.1) ≤ x 92 ∧
      d q (centers x p.2.1) ≤ x 92 ∧ d q (centers x p.2.2) ≤ x 92 := by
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

theorem witness (h : Root x) : Witness target (centers x) (x 92) := by
  choose t ht near using angle h
  let θ : ℕ → ℝ := fun i => if hi : i < 13 then t ⟨i,hi⟩ else t 0 + 2*π
  have arcs := witness_arcs h t ht near
  constructor
  · refine ⟨13,by decide,labels,θ,rfl,rfl,?_,?_,?_⟩
    · intro i hi j hj eq
      exact labels_inj ⟨i,hi⟩ ⟨j,hj⟩ eq
    · intro p
      change p ∈ targetB.toFinset ↔ _
      rw [List.mem_toFinset, targetB_eq, List.mem_map]
      constructor
      · rintro ⟨i, _, heq⟩; exact ⟨i.val, i.isLt, heq.symm⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    intro i hi
    obtain ⟨a,b,c,d⟩ := arcs ⟨i,hi⟩
    exact ⟨a,arc_inside b (rangeSq h).2 c d⟩
  intro p hp
  change p ∈ targetF.toFinset at hp
  rw [List.mem_toFinset, targetF_eq, List.mem_map] at hp
  obtain ⟨i, _, rfl⟩ := hp
  exact witness_face h i

theorem realized : Covers (centers solution) (candidate^2) := by
  have hs : 0 ≤ solution 92 := by linarith [(rangeSq root).1]
  rw [candidate,sq_sqrt hs]
  exact witness_covers disk (witness root)

end
end Cover21
