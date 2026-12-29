import Mechanics23
import Aligned23
namespace Cover23
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
open Plantri Plantri.FixedRim Real
def comparison (z : Layout 23) (u : ℕ → Fin 23) (θ : ℕ → ℝ) (p : List ℕ → P) : Frame
  | 0 => Force.turn (θ 0) (z (u 0))
  | 1 => Force.turn (θ 0) (z (u 1))
  | 2 => Force.turn (θ 0) (z (u 2))
  | 3 => Force.turn (θ 0) (z (u 3))
  | 4 => Force.turn (θ 0) (z (u 4))
  | 5 => Force.turn (θ 0) (z (u 5))
  | 6 => Force.turn (θ 0) (z (u 6))
  | 7 => Force.turn (θ 0) (z (u 7))
  | 8 => Force.turn (θ 0) (z (u 8))
  | 9 => Force.turn (θ 0) (z (u 9))
  | 10 => Force.turn (θ 0) (z (u 10))
  | 11 => Force.turn (θ 0) (z (u 11))
  | 12 => Force.turn (θ 0) (z (u 12))
  | 13 => Force.turn (θ 0) (z (u 13))
  | 14 => Force.turn (θ 0) (z (u 14))
  | 15 => Force.turn (θ 0) (z (u 15))
  | 16 => Force.turn (θ 0) (z (u 16))
  | 17 => Force.turn (θ 0) (z (u 17))
  | 18 => Force.turn (θ 0) (z (u 18))
  | 19 => Force.turn (θ 0) (z (u 19))
  | 20 => Force.turn (θ 0) (z (u 20))
  | 21 => Force.turn (θ 0) (z (u 21))
  | 22 => Force.turn (θ 0) (z (u 22))
  | 23 => Plantri.pt (θ 1 - θ 0)
  | 24 => Plantri.pt (θ 2 - θ 0)
  | 25 => Plantri.pt (θ 3 - θ 0)
  | 26 => Plantri.pt (θ 4 - θ 0)
  | 27 => Plantri.pt (θ 5 - θ 0)
  | 28 => Plantri.pt (θ 6 - θ 0)
  | 29 => Plantri.pt (θ 7 - θ 0)
  | 30 => Plantri.pt (θ 8 - θ 0)
  | 31 => Plantri.pt (θ 9 - θ 0)
  | 32 => Plantri.pt (θ 10 - θ 0)
  | 33 => Plantri.pt (θ 11 - θ 0)
  | 34 => Plantri.pt (θ 12 - θ 0)
  | 35 => Plantri.pt (θ 13 - θ 0)
  | 36 => Plantri.pt (θ 14 - θ 0)
  | 37 => Force.turn (θ 0) (p [0, 15, 21])
  | 38 => Force.turn (θ 0) (p [1, 2, 15])
  | 39 => Force.turn (θ 0) (p [15, 3, 16])
  | 40 => Force.turn (θ 0) (p [4, 5, 16])
  | 41 => Force.turn (θ 0) (p [16, 5, 17])
  | 42 => Force.turn (θ 0) (p [6, 7, 17])
  | 43 => Force.turn (θ 0) (p [7, 8, 18])
  | 44 => Force.turn (θ 0) (p [7, 18, 17])
  | 45 => Force.turn (θ 0) (p [8, 9, 18])
  | 46 => Force.turn (θ 0) (p [9, 10, 19])
  | 47 => Force.turn (θ 0) (p [9, 19, 18])
  | 48 => Force.turn (θ 0) (p [10, 11, 19])
  | 49 => Force.turn (θ 0) (p [11, 12, 20])
  | 50 => Force.turn (θ 0) (p [11, 20, 19])
  | 51 => Force.turn (θ 0) (p [13, 14, 21])
  | 52 => Force.turn (θ 0) (p [13, 21, 20])
  | 53 => Force.turn (θ 0) (p [15, 16, 22])
  | 54 => Force.turn (θ 0) (p [15, 22, 21])
  | 55 => Force.turn (θ 0) (p [16, 17, 22])
  | 56 => Force.turn (θ 0) (p [18, 22, 17])
  | 57 => Force.turn (θ 0) (p [19, 22, 18])
  | 58 => Force.turn (θ 0) (p [20, 22, 19])
  | 59 => Force.turn (θ 0) (p [21, 22, 20])
  | _ => Plantri.pt (θ 0 - θ 0)
structure Rival (Y : Frame) : Prop where
  fixed : Y 60 = X 60
  unit : ∀ i, DiskCover.sq (arc Y i) = 1
  near : ∀ i, d (arc X i) (arc Y i) ≤ (6/125:ℝ)^2
  less : ∀ i, DiskCover.sq (vec Y i) < solution 120

theorem competitor (h : NearCase (solution 120)) : ∃ Y, Rival Y := by
  obtain ⟨z,s,u,θ,small,_,a,lap,m,zone⟩ := h
  have meet (f : List ℕ) : ∃ p : P, f ∈ Tight23.faces → ∀ i ∈ f, d p (z (u i)) ≤ s := by
    by_cases e : f ∈ Tight23.faces
    · obtain ⟨p,k⟩ := m f e
      exact ⟨p,fun _ => k⟩
    exact ⟨0,fun k => (e k).elim⟩
  choose p hp using meet
  let Y := comparison z u θ p
  have side (i j : ℕ) (hi : i < 15) (hj : j=i ∨ j=i+1 ∨ (i=14 ∧ j=0)) :
      d (Plantri.pt (θ j - θ 0)) (Force.turn (θ 0) (z (u i))) ≤ s := by
    rw [← Force.turn_pt,Force.turn_d]
    obtain ⟨l,r⟩ := a i hi
    rcases hj with rfl|rfl|⟨rfl,rfl⟩
    · exact r _ ⟨le_rfl,l⟩
    · exact r _ ⟨l,le_rfl⟩
    have e := r _ ⟨l,le_rfl⟩
    change d (Plantri.pt (θ 15)) _ ≤ _ at e
    rw [lap,Plantri.wrap] at e
    exact e
  have inside (f : List ℕ) (i : ℕ) (hf : f ∈ Tight23.faces) (hi : i ∈ f) :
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
    · exact Plantri.onCircle (θ 8 - θ 0)
    · exact Plantri.onCircle (θ 9 - θ 0)
    · exact Plantri.onCircle (θ 10 - θ 0)
    · exact Plantri.onCircle (θ 11 - θ 0)
    · exact Plantri.onCircle (θ 12 - θ 0)
    · exact Plantri.onCircle (θ 13 - θ 0)
    · exact Plantri.onCircle (θ 14 - θ 0)
  · intro i
    fin_cases i
    · exact aligned23 zone 1
    · exact aligned23 zone 2
    · exact aligned23 zone 3
    · exact aligned23 zone 4
    · exact aligned23 zone 5
    · exact aligned23 zone 6
    · exact aligned23 zone 7
    · exact aligned23 zone 8
    · exact aligned23 zone 9
    · exact aligned23 zone 10
    · exact aligned23 zone 11
    · exact aligned23 zone 12
    · exact aligned23 zone 13
    · exact aligned23 zone 14
  intro i
  apply lt_of_le_of_lt _ small
  fin_cases i
  · exact side 0 1 (by decide) (by decide)
  · exact side 1 1 (by decide) (by decide)
  · exact side 0 0 (by decide) (by decide)
  · exact side 14 0 (by decide) (by decide)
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
  · exact side 7 8 (by decide) (by decide)
  · exact side 8 8 (by decide) (by decide)
  · exact side 8 9 (by decide) (by decide)
  · exact side 9 9 (by decide) (by decide)
  · exact side 9 10 (by decide) (by decide)
  · exact side 10 10 (by decide) (by decide)
  · exact side 10 11 (by decide) (by decide)
  · exact side 11 11 (by decide) (by decide)
  · exact side 11 12 (by decide) (by decide)
  · exact side 12 12 (by decide) (by decide)
  · exact side 12 13 (by decide) (by decide)
  · exact side 13 13 (by decide) (by decide)
  · exact side 13 14 (by decide) (by decide)
  · exact side 14 14 (by decide) (by decide)
  · exact inside [0, 15, 21] 0 (by decide +kernel) (by decide)
  · exact inside [0, 15, 21] 15 (by decide +kernel) (by decide)
  · exact inside [0, 15, 21] 21 (by decide +kernel) (by decide)
  · exact inside [1, 2, 15] 1 (by decide +kernel) (by decide)
  · exact inside [1, 2, 15] 2 (by decide +kernel) (by decide)
  · exact inside [1, 2, 15] 15 (by decide +kernel) (by decide)
  · exact inside [15, 3, 16] 3 (by decide +kernel) (by decide)
  · exact inside [15, 3, 16] 15 (by decide +kernel) (by decide)
  · exact inside [15, 3, 16] 16 (by decide +kernel) (by decide)
  · exact inside [4, 5, 16] 4 (by decide +kernel) (by decide)
  · exact inside [4, 5, 16] 5 (by decide +kernel) (by decide)
  · exact inside [4, 5, 16] 16 (by decide +kernel) (by decide)
  · exact inside [16, 5, 17] 5 (by decide +kernel) (by decide)
  · exact inside [16, 5, 17] 16 (by decide +kernel) (by decide)
  · exact inside [16, 5, 17] 17 (by decide +kernel) (by decide)
  · exact inside [6, 7, 17] 6 (by decide +kernel) (by decide)
  · exact inside [6, 7, 17] 7 (by decide +kernel) (by decide)
  · exact inside [6, 7, 17] 17 (by decide +kernel) (by decide)
  · exact inside [7, 8, 18] 7 (by decide +kernel) (by decide)
  · exact inside [7, 8, 18] 8 (by decide +kernel) (by decide)
  · exact inside [7, 8, 18] 18 (by decide +kernel) (by decide)
  · exact inside [7, 18, 17] 7 (by decide +kernel) (by decide)
  · exact inside [7, 18, 17] 17 (by decide +kernel) (by decide)
  · exact inside [7, 18, 17] 18 (by decide +kernel) (by decide)
  · exact inside [8, 9, 18] 8 (by decide +kernel) (by decide)
  · exact inside [8, 9, 18] 9 (by decide +kernel) (by decide)
  · exact inside [8, 9, 18] 18 (by decide +kernel) (by decide)
  · exact inside [9, 10, 19] 9 (by decide +kernel) (by decide)
  · exact inside [9, 10, 19] 10 (by decide +kernel) (by decide)
  · exact inside [9, 10, 19] 19 (by decide +kernel) (by decide)
  · exact inside [9, 19, 18] 9 (by decide +kernel) (by decide)
  · exact inside [9, 19, 18] 18 (by decide +kernel) (by decide)
  · exact inside [9, 19, 18] 19 (by decide +kernel) (by decide)
  · exact inside [10, 11, 19] 10 (by decide +kernel) (by decide)
  · exact inside [10, 11, 19] 11 (by decide +kernel) (by decide)
  · exact inside [10, 11, 19] 19 (by decide +kernel) (by decide)
  · exact inside [11, 12, 20] 11 (by decide +kernel) (by decide)
  · exact inside [11, 12, 20] 12 (by decide +kernel) (by decide)
  · exact inside [11, 12, 20] 20 (by decide +kernel) (by decide)
  · exact inside [11, 20, 19] 11 (by decide +kernel) (by decide)
  · exact inside [11, 20, 19] 19 (by decide +kernel) (by decide)
  · exact inside [11, 20, 19] 20 (by decide +kernel) (by decide)
  · exact inside [13, 14, 21] 13 (by decide +kernel) (by decide)
  · exact inside [13, 14, 21] 14 (by decide +kernel) (by decide)
  · exact inside [13, 14, 21] 21 (by decide +kernel) (by decide)
  · exact inside [13, 21, 20] 13 (by decide +kernel) (by decide)
  · exact inside [13, 21, 20] 20 (by decide +kernel) (by decide)
  · exact inside [13, 21, 20] 21 (by decide +kernel) (by decide)
  · exact inside [15, 16, 22] 15 (by decide +kernel) (by decide)
  · exact inside [15, 16, 22] 16 (by decide +kernel) (by decide)
  · exact inside [15, 16, 22] 22 (by decide +kernel) (by decide)
  · exact inside [15, 22, 21] 15 (by decide +kernel) (by decide)
  · exact inside [15, 22, 21] 21 (by decide +kernel) (by decide)
  · exact inside [15, 22, 21] 22 (by decide +kernel) (by decide)
  · exact inside [16, 17, 22] 16 (by decide +kernel) (by decide)
  · exact inside [16, 17, 22] 17 (by decide +kernel) (by decide)
  · exact inside [16, 17, 22] 22 (by decide +kernel) (by decide)
  · exact inside [18, 22, 17] 17 (by decide +kernel) (by decide)
  · exact inside [18, 22, 17] 18 (by decide +kernel) (by decide)
  · exact inside [18, 22, 17] 22 (by decide +kernel) (by decide)
  · exact inside [19, 22, 18] 18 (by decide +kernel) (by decide)
  · exact inside [19, 22, 18] 19 (by decide +kernel) (by decide)
  · exact inside [19, 22, 18] 22 (by decide +kernel) (by decide)
  · exact inside [20, 22, 19] 19 (by decide +kernel) (by decide)
  · exact inside [20, 22, 19] 20 (by decide +kernel) (by decide)
  · exact inside [20, 22, 19] 22 (by decide +kernel) (by decide)
  · exact inside [21, 22, 20] 20 (by decide +kernel) (by decide)
  · exact inside [21, 22, 20] 21 (by decide +kernel) (by decide)
  · exact inside [21, 22, 20] 22 (by decide +kernel) (by decide)
#print axioms competitor
end
end Cover23
