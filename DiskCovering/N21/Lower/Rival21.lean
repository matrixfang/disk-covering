import DiskCovering.N21.Classification.Last13
import DiskCovering.N21.Lower.ZoneResult
import DiskCovering.N21.Lower.Mechanics21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne
open DiskCover.FaceProjection DiskCover.AngleDag Real

def NearCase (t : ℝ) : Prop :=
  ∃ (z : Layout 21) (s : ℝ) (u : ℕ → Fin 21) (θ : ℕ → ℝ),
    s < t ∧ (∀ i<21, (u i).val=i) ∧ Arcs z s 13 u θ ∧ θ 13=θ 0+2*π ∧
    Meets z u s Tight13.faces ∧ ∀ e ∈ Tight13.zone, Holds θ e

theorem confined21 {t : ℝ} (le : t ≤ limit) (imp : Improvement 21 t) : NearCase t := by
  obtain ⟨z,s,u,θ,lt,seq,a,lap,m⟩ := cases_meet (necessary13 le imp)
  unfold wheel13 at m
  rw [sameFaces] at m
  exact ⟨z,s,u,θ,lt,seq,a,lap,m,Tight13.confined (lt.trans_le le) a lap m⟩

theorem sufficientNear (lower : ¬ NearCase (solution 92)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  goal_iff.mpr fun imp => lower (confined21 under_limit imp)

end Cover21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid DiskCover.AngleDag Real
set_option maxHeartbeats 1600000

theorem boundary_near {a b : ℝ} {p : P} (lo : d p (Plantri.pt b) ≤ 1/1000000)
    (h : |a-b| ≤ 76000*Grid.unit) : d p (Plantri.pt a) ≤ 1/400 := by
  have hab : |a-b| ≤ 49/1000 := by unfold Grid.unit at h; linarith [pi_lt_d2]
  have m := Real.abs_sin_le_abs (x:=(a-b)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at m
  have v := sq_le_sq.mpr (m.trans (by linarith : |a-b| / 2 ≤ |(49/2000:ℝ)|))
  have c := cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2) = a-b by ring] at c
  have l := chord_length b (a-b)
  rw [show b+(a-b) = a by ring] at l
  have u : d (Plantri.pt b) (Plantri.pt a) ≤ (49/1000:ℝ)^2 := by
    linarith [sin_sq_add_cos_sq ((a-b)/2)]
  unfold d at *
  linarith [sq_nonneg (49*(p.1-(Plantri.pt b).1)-((Plantri.pt b).1-(Plantri.pt a).1)),
    sq_nonneg (49*(p.2-(Plantri.pt b).2)-((Plantri.pt b).2-(Plantri.pt a).2))]

def angleIndex (i : Fin 13) : ℤ :=
  ([0,775537,1582266,2322115,3146349,3823668,4659170,5340830,6176332,6853651,
    7677885,8417734,9224463] : List ℤ)[i.val]?.getD 0

theorem reference (i : Fin 13) : ref i = (angleIndex i : ℝ)*Grid.unit := by
  fin_cases i <;> norm_num [ref,angleIndex]

def checks (i : Fin 13) : Bool :=
  i == 0 || ((Tight13.zone.any fun e => decide (e.src=0 ∧ e.dst=i.val ∧
    e.cost ≤ angleIndex i + 76000)) && (Tight13.zone.any fun e =>
    decide (e.src=i.val ∧ e.dst=0 ∧ e.cost ≤ 76000-angleIndex i)))

theorem confined_angle {θ : ℕ → ℝ} (zone : ∀ e ∈ Tight13.zone, Holds θ e)
    (i : Fin 13) : |θ i - θ 0 - ref i| ≤ 76000*Grid.unit := by
  have ok : ∀ j : Fin 13, checks j = true := by decide +kernel
  have a := ok i
  simp only [checks,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] at a
  rw [reference]
  have pos : 0 ≤ Grid.unit := by unfold Grid.unit; positivity
  rcases a with rfl|⟨⟨e,m,r,t,up⟩,⟨f,k,v,w,lo⟩⟩
  · change |θ 0 - θ 0 - ((0:ℤ):ℝ)*Grid.unit| ≤ 76000*Grid.unit
    norm_num; positivity
  have u := zone e m
  have l := zone f k
  unfold Holds B at u l
  rw [r,t] at u
  rw [v,w] at l
  have hu : (e.cost:ℝ) ≤ (angleIndex i:ℝ)+76000 := by exact_mod_cast up
  have hl : (f.cost:ℝ) ≤ 76000-(angleIndex i:ℝ) := by exact_mod_cast lo
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hu pos,mul_le_mul_of_nonneg_right hl pos]

theorem aligned21 {θ : ℕ → ℝ} (zone : ∀ e ∈ Tight13.zone, Holds θ e)
    (i : Fin 13) : d (corners solution i) (Plantri.pt (θ i - θ 0)) ≤ 1/400 := by
  apply boundary_near _ (confined_angle zone i)
  fin_cases i
  · exact along0 root
  · exact along1 root
  · exact along2 root
  · exact along3 root
  · exact along4 root
  · exact along5 root
  · exact along6 root
  · exact along7 root
  · exact along8 root
  · exact along9 root
  · exact along10 root
  · exact along11 root
  · exact along12 root

end Cover21

namespace Cover21
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
open Plantri Plantri.FixedRim Real
def comparison (z : Layout 21) (u : ℕ → Fin 21) (θ : ℕ → ℝ) (p : List ℕ → P) : Frame
  | 0 => Force.turn (θ 0) (z (u 0))
  | 1 => Force.turn (θ 0) (z (u 1))
  | 2 => Force.turn (θ 0) (z (u 2))
  | 3 => Force.turn (θ 0) (z (u 3))
  | 4 => Force.turn (θ 0) (z (u 4))
  | 5 => Force.turn (θ 0) (z (u 5))
  | 6 => Force.turn (θ 0) (z (u 6))
  | 7 => Force.turn (θ 0) (z (u 9))
  | 8 => Force.turn (θ 0) (z (u 10))
  | 9 => Force.turn (θ 0) (z (u 11))
  | 10 => Force.turn (θ 0) (z (u 12))
  | 11 => Force.turn (θ 0) (z (u 15))
  | 12 => Force.turn (θ 0) (z (u 17))
  | 13 => Force.turn (θ 0) (z (u 18))
  | 14 => Force.turn (θ 0) (z (u 13))
  | 15 => Force.turn (θ 0) (z (u 14))
  | 16 => Force.turn (θ 0) (z (u 20))
  | 17 => Force.turn (θ 0) (z (u 16))
  | 18 => Force.turn (θ 0) (z (u 8))
  | 19 => Force.turn (θ 0) (z (u 7))
  | 20 => Plantri.pt (θ 1 - θ 0)
  | 21 => Plantri.pt (θ 2 - θ 0)
  | 22 => Plantri.pt (θ 3 - θ 0)
  | 23 => Plantri.pt (θ 4 - θ 0)
  | 24 => Plantri.pt (θ 5 - θ 0)
  | 25 => Plantri.pt (θ 6 - θ 0)
  | 26 => Plantri.pt (θ 7 - θ 0)
  | 27 => Plantri.pt (θ 10 - θ 0)
  | 28 => Plantri.pt (θ 9 - θ 0)
  | 29 => Plantri.pt (θ 11 - θ 0)
  | 30 => Plantri.pt (θ 12 - θ 0)
  | 31 => Plantri.pt (θ 8 - θ 0)
  | 32 => Force.turn (θ 0) (p [0, 1, 13])
  | 33 => Force.turn (θ 0) (p [2, 3, 14])
  | 34 => Force.turn (θ 0) (p [13, 2, 14])
  | 35 => Force.turn (θ 0) (p [14, 4, 15])
  | 36 => Force.turn (θ 0) (p [5, 6, 15])
  | 37 => Force.turn (θ 0) (p [15, 6, 16])
  | 38 => Force.turn (θ 0) (p [6, 7, 16])
  | 39 => Force.turn (θ 0) (p [9, 10, 17])
  | 40 => Force.turn (θ 0) (p [17, 10, 18])
  | 41 => Force.turn (θ 0) (p [11, 12, 18])
  | 42 => Force.turn (θ 0) (p [15, 16, 20])
  | 43 => Force.turn (θ 0) (p [20, 17, 18])
  | 44 => Force.turn (θ 0) (p [16, 8, 17])
  | 45 => Force.turn (θ 0) (p [13, 14, 20])
  | _ => Plantri.pt (θ 0 - θ 0)
structure Rival (Y : Frame) : Prop where
  fixed : Y 46 = X 46
  unit : ∀ i, DiskCover.sq (arc Y i) = 1
  near : ∀ i, d (arc X i) (arc Y i) ≤ 1/400
  less : ∀ i, DiskCover.sq (vec Y i) < solution 92

theorem competitor (h : NearCase (solution 92)) : ∃ Y, Rival Y := by
  obtain ⟨z,s,u,θ,small,_,a,lap,m,zone⟩ := h
  have meet (f : List ℕ) : ∃ p : P, f ∈ Tight13.faces → ∀ i ∈ f, d p (z (u i)) ≤ s := by
    by_cases e : f ∈ Tight13.faces
    · obtain ⟨p,k⟩ := m f e
      exact ⟨p,fun _ => k⟩
    exact ⟨0,fun k => (e k).elim⟩
  choose p hp using meet
  let Y := comparison z u θ p
  have side (i j : ℕ) (hi : i < 13) (hj : j=i ∨ j=i+1 ∨ (i=12 ∧ j=0)) :
      d (Plantri.pt (θ j - θ 0)) (Force.turn (θ 0) (z (u i))) ≤ s := by
    rw [← Force.turn_pt,Force.turn_d]
    obtain ⟨l,r⟩ := a i hi
    rcases hj with rfl|rfl|⟨rfl,rfl⟩
    · exact r _ ⟨le_rfl,l⟩
    · exact r _ ⟨l,le_rfl⟩
    have e := r _ ⟨l,le_rfl⟩
    change d (Plantri.pt (θ 13)) _ ≤ _ at e
    rw [lap,Plantri.wrap] at e
    exact e
  have inside (f : List ℕ) (i : ℕ) (hf : f ∈ Tight13.faces) (hi : i ∈ f) :
      d (Force.turn (θ 0) (p f)) (Force.turn (θ 0) (z (u i))) ≤ s := by
    rw [Force.turn_d]
    exact hp _ hf i hi
  refine ⟨Y,?_,?_,?_,?_⟩
  · change Plantri.pt (θ 0 - θ 0) = (1,0)
    simp [Plantri.pt]
  · intro i
    fin_cases i
    · exact Plantri.onCircle (θ 1 - θ 0)
    · exact Plantri.onCircle (θ 2 - θ 0)
    · exact Plantri.onCircle (θ 3 - θ 0)
    · exact Plantri.onCircle (θ 4 - θ 0)
    · exact Plantri.onCircle (θ 5 - θ 0)
    · exact Plantri.onCircle (θ 6 - θ 0)
    · exact Plantri.onCircle (θ 7 - θ 0)
    · exact Plantri.onCircle (θ 10 - θ 0)
    · exact Plantri.onCircle (θ 9 - θ 0)
    · exact Plantri.onCircle (θ 11 - θ 0)
    · exact Plantri.onCircle (θ 12 - θ 0)
    · exact Plantri.onCircle (θ 8 - θ 0)
  · intro i
    fin_cases i
    · exact aligned21 zone 1
    · exact aligned21 zone 2
    · exact aligned21 zone 3
    · exact aligned21 zone 4
    · exact aligned21 zone 5
    · exact aligned21 zone 6
    · exact aligned21 zone 7
    · exact aligned21 zone 10
    · exact aligned21 zone 9
    · exact aligned21 zone 11
    · exact aligned21 zone 12
    · exact aligned21 zone 8
  intro i
  apply lt_of_le_of_lt _ small
  fin_cases i
  · exact side 0 1 (by decide) (by decide)
  · exact side 1 1 (by decide) (by decide)
  · exact side 0 0 (by decide) (by decide)
  · exact side 12 0 (by decide) (by decide)
  · exact side 1 2 (by decide) (by decide)
  · exact side 2 2 (by decide) (by decide)
  · exact side 2 3 (by decide) (by decide)
  · exact side 3 3 (by decide) (by decide)
  · exact side 3 4 (by decide) (by decide)
  · exact side 4 4 (by decide) (by decide)
  · exact side 4 5 (by decide) (by decide)
  · exact side 5 5 (by decide) (by decide)
  · exact side 5 6 (by decide) (by decide)
  · exact side 6 6 (by decide) (by decide)
  · exact side 6 7 (by decide) (by decide)
  · exact side 7 7 (by decide) (by decide)
  · exact side 9 10 (by decide) (by decide)
  · exact side 10 10 (by decide) (by decide)
  · exact side 9 9 (by decide) (by decide)
  · exact side 8 9 (by decide) (by decide)
  · exact side 10 11 (by decide) (by decide)
  · exact side 11 11 (by decide) (by decide)
  · exact side 11 12 (by decide) (by decide)
  · exact side 12 12 (by decide) (by decide)
  · exact side 8 8 (by decide) (by decide)
  · exact side 7 8 (by decide) (by decide)
  · exact inside [0, 1, 13] 0 (by decide +kernel) (by decide)
  · exact inside [0, 1, 13] 1 (by decide +kernel) (by decide)
  · exact inside [0, 1, 13] 13 (by decide +kernel) (by decide)
  · exact inside [2, 3, 14] 2 (by decide +kernel) (by decide)
  · exact inside [2, 3, 14] 3 (by decide +kernel) (by decide)
  · exact inside [2, 3, 14] 14 (by decide +kernel) (by decide)
  · exact inside [13, 2, 14] 2 (by decide +kernel) (by decide)
  · exact inside [13, 2, 14] 13 (by decide +kernel) (by decide)
  · exact inside [13, 2, 14] 14 (by decide +kernel) (by decide)
  · exact inside [14, 4, 15] 4 (by decide +kernel) (by decide)
  · exact inside [14, 4, 15] 15 (by decide +kernel) (by decide)
  · exact inside [14, 4, 15] 14 (by decide +kernel) (by decide)
  · exact inside [5, 6, 15] 5 (by decide +kernel) (by decide)
  · exact inside [5, 6, 15] 6 (by decide +kernel) (by decide)
  · exact inside [5, 6, 15] 15 (by decide +kernel) (by decide)
  · exact inside [15, 6, 16] 6 (by decide +kernel) (by decide)
  · exact inside [15, 6, 16] 15 (by decide +kernel) (by decide)
  · exact inside [15, 6, 16] 16 (by decide +kernel) (by decide)
  · exact inside [6, 7, 16] 6 (by decide +kernel) (by decide)
  · exact inside [6, 7, 16] 16 (by decide +kernel) (by decide)
  · exact inside [6, 7, 16] 7 (by decide +kernel) (by decide)
  · exact inside [9, 10, 17] 9 (by decide +kernel) (by decide)
  · exact inside [9, 10, 17] 10 (by decide +kernel) (by decide)
  · exact inside [9, 10, 17] 17 (by decide +kernel) (by decide)
  · exact inside [17, 10, 18] 10 (by decide +kernel) (by decide)
  · exact inside [17, 10, 18] 17 (by decide +kernel) (by decide)
  · exact inside [17, 10, 18] 18 (by decide +kernel) (by decide)
  · exact inside [11, 12, 18] 11 (by decide +kernel) (by decide)
  · exact inside [11, 12, 18] 12 (by decide +kernel) (by decide)
  · exact inside [11, 12, 18] 18 (by decide +kernel) (by decide)
  · exact inside [15, 16, 20] 15 (by decide +kernel) (by decide)
  · exact inside [15, 16, 20] 20 (by decide +kernel) (by decide)
  · exact inside [15, 16, 20] 16 (by decide +kernel) (by decide)
  · exact inside [20, 17, 18] 17 (by decide +kernel) (by decide)
  · exact inside [20, 17, 18] 18 (by decide +kernel) (by decide)
  · exact inside [20, 17, 18] 20 (by decide +kernel) (by decide)
  · exact inside [16, 8, 17] 17 (by decide +kernel) (by decide)
  · exact inside [16, 8, 17] 16 (by decide +kernel) (by decide)
  · exact inside [16, 8, 17] 8 (by decide +kernel) (by decide)
  · exact inside [13, 14, 20] 13 (by decide +kernel) (by decide)
  · exact inside [13, 14, 20] 14 (by decide +kernel) (by decide)
  · exact inside [13, 14, 20] 20 (by decide +kernel) (by decide)
end
end Cover21
