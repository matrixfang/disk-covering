import DiskCovering.N21.Lower.Mechanics21
import DiskCovering.N21.Lower.Aligned21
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
#print axioms competitor
end
end Cover21
