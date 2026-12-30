import Aligned24
namespace Cover24
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
open Plantri Plantri.FixedRim Real
def comparison (z : Layout 24) (u : ℕ → Fin 24) (θ : ℕ → ℝ) (p : List ℕ → P) : Frame
  | 0 => Force.turn (θ 0) (z (u 7))
  | 1 => Force.turn (θ 0) (z (u 8))
  | 2 => Force.turn (θ 0) (z (u 9))
  | 3 => Force.turn (θ 0) (z (u 10))
  | 4 => Force.turn (θ 0) (z (u 11))
  | 5 => Force.turn (θ 0) (z (u 12))
  | 6 => Force.turn (θ 0) (z (u 13))
  | 7 => Force.turn (θ 0) (z (u 14))
  | 8 => Force.turn (θ 0) (z (u 0))
  | 9 => Force.turn (θ 0) (z (u 1))
  | 10 => Force.turn (θ 0) (z (u 2))
  | 11 => Force.turn (θ 0) (z (u 3))
  | 12 => Force.turn (θ 0) (z (u 4))
  | 13 => Force.turn (θ 0) (z (u 5))
  | 14 => Force.turn (θ 0) (z (u 6))
  | 15 => Force.turn (θ 0) (z (u 15))
  | 16 => Force.turn (θ 0) (z (u 16))
  | 17 => Force.turn (θ 0) (z (u 17))
  | 18 => Force.turn (θ 0) (z (u 18))
  | 19 => Force.turn (θ 0) (z (u 20))
  | 20 => Force.turn (θ 0) (z (u 21))
  | 21 => Force.turn (θ 0) (z (u 22))
  | 22 => Force.turn (θ 0) (z (u 23))
  | 23 => Plantri.pt (θ 8 - θ 0)
  | 24 => Plantri.pt (θ 7 - θ 0)
  | 25 => Plantri.pt (θ 9 - θ 0)
  | 26 => Plantri.pt (θ 10 - θ 0)
  | 27 => Plantri.pt (θ 11 - θ 0)
  | 28 => Plantri.pt (θ 12 - θ 0)
  | 29 => Plantri.pt (θ 13 - θ 0)
  | 30 => Plantri.pt (θ 14 - θ 0)
  | 31 => Plantri.pt (θ 1 - θ 0)
  | 32 => Plantri.pt (θ 2 - θ 0)
  | 33 => Plantri.pt (θ 3 - θ 0)
  | 34 => Plantri.pt (θ 4 - θ 0)
  | 35 => Plantri.pt (θ 5 - θ 0)
  | 36 => Plantri.pt (θ 6 - θ 0)
  | 37 => Force.turn (θ 0) (p [7, 8, 15])
  | 38 => Force.turn (θ 0) (p [6, 7, 15])
  | 39 => Force.turn (θ 0) (p [8, 9, 16])
  | 40 => Force.turn (θ 0) (p [8, 15, 16])
  | 41 => Force.turn (θ 0) (p [10, 16, 17])
  | 42 => Force.turn (θ 0) (p [11, 12, 17])
  | 43 => Force.turn (θ 0) (p [12, 17, 18])
  | 44 => Force.turn (θ 0) (p [13, 14, 18])
  | 45 => Force.turn (θ 0) (p [0, 1, 20])
  | 46 => Force.turn (θ 0) (p [2, 3, 21])
  | 47 => Force.turn (θ 0) (p [2, 20, 21])
  | 48 => Force.turn (θ 0) (p [4, 21, 22])
  | 49 => Force.turn (θ 0) (p [5, 6, 22])
  | 50 => Force.turn (θ 0) (p [6, 15, 22])
  | 51 => Force.turn (θ 0) (p [15, 16, 23])
  | 52 => Force.turn (θ 0) (p [15, 22, 23])
  | 53 => Force.turn (θ 0) (p [16, 17, 23])
  | 54 => Force.turn (θ 0) (p [17, 18, 23])
  | 55 => Force.turn (θ 0) (p [20, 21, 23])
  | 56 => Force.turn (θ 0) (p [21, 22, 23])
  | _ => Plantri.pt (θ 0 - θ 0)
structure Rival (Y : Frame) : Prop where
  fixed : Y 57 = X 57
  unit : ∀ i, DiskCover.sq (arc Y i) = 1
  near : ∀ i, d (arc X i) (arc Y i) ≤ (6/125:ℝ)^2
  less : ∀ i, DiskCover.sq (vec Y i) < solution 114

theorem competitor (h : NearCase (solution 114)) : ∃ Y, Rival Y := by
  obtain ⟨z,s,u,θ,small,a,lap,m,zone⟩ := h
  have meet (f : List ℕ) : ∃ p : P, f ∈ activeFaces → ∀ i ∈ f, d p (z (u i)) ≤ s := by
    by_cases e : f ∈ activeFaces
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
  have inside (f : List ℕ) (i : ℕ) (hf : f ∈ activeFaces) (hi : i ∈ f) :
      d (Force.turn (θ 0) (p f)) (Force.turn (θ 0) (z (u i))) ≤ s := by
    rw [Force.turn_d]
    exact hp _ hf i hi
  refine ⟨Y,?_,?_,?_,?_⟩
  · change Plantri.pt (θ 0 - θ 0) = (1,0)
    simp [Plantri.pt]
  · intro i
    fin_cases i
    · exact Plantri.onCircle (θ 8 - θ 0)
    · exact Plantri.onCircle (θ 7 - θ 0)
    · exact Plantri.onCircle (θ 9 - θ 0)
    · exact Plantri.onCircle (θ 10 - θ 0)
    · exact Plantri.onCircle (θ 11 - θ 0)
    · exact Plantri.onCircle (θ 12 - θ 0)
    · exact Plantri.onCircle (θ 13 - θ 0)
    · exact Plantri.onCircle (θ 14 - θ 0)
    · exact Plantri.onCircle (θ 1 - θ 0)
    · exact Plantri.onCircle (θ 2 - θ 0)
    · exact Plantri.onCircle (θ 3 - θ 0)
    · exact Plantri.onCircle (θ 4 - θ 0)
    · exact Plantri.onCircle (θ 5 - θ 0)
    · exact Plantri.onCircle (θ 6 - θ 0)
  · intro i
    fin_cases i
    · exact aligned24 zone 8
    · exact aligned24 zone 7
    · exact aligned24 zone 9
    · exact aligned24 zone 10
    · exact aligned24 zone 11
    · exact aligned24 zone 12
    · exact aligned24 zone 13
    · exact aligned24 zone 14
    · exact aligned24 zone 1
    · exact aligned24 zone 2
    · exact aligned24 zone 3
    · exact aligned24 zone 4
    · exact aligned24 zone 5
    · exact aligned24 zone 6
  intro i
  apply lt_of_le_of_lt _ small
  fin_cases i
  · exact side 7 8 (by decide) (by decide)
  · exact side 8 8 (by decide) (by decide)
  · exact side 7 7 (by decide) (by decide)
  · exact side 6 7 (by decide) (by decide)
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
  · exact side 14 0 (by decide) (by decide)
  · exact side 0 0 (by decide) (by decide)
  · exact side 0 1 (by decide) (by decide)
  · exact side 1 1 (by decide) (by decide)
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
  · exact inside [7, 8, 15] 7 (by decide +kernel) (by decide)
  · exact inside [7, 8, 15] 8 (by decide +kernel) (by decide)
  · exact inside [7, 8, 15] 15 (by decide +kernel) (by decide)
  · exact inside [6, 7, 15] 7 (by decide +kernel) (by decide)
  · exact inside [6, 7, 15] 6 (by decide +kernel) (by decide)
  · exact inside [6, 7, 15] 15 (by decide +kernel) (by decide)
  · exact inside [8, 9, 16] 8 (by decide +kernel) (by decide)
  · exact inside [8, 9, 16] 9 (by decide +kernel) (by decide)
  · exact inside [8, 9, 16] 16 (by decide +kernel) (by decide)
  · exact inside [8, 15, 16] 8 (by decide +kernel) (by decide)
  · exact inside [8, 15, 16] 15 (by decide +kernel) (by decide)
  · exact inside [8, 15, 16] 16 (by decide +kernel) (by decide)
  · exact inside [10, 16, 17] 10 (by decide +kernel) (by decide)
  · exact inside [10, 16, 17] 16 (by decide +kernel) (by decide)
  · exact inside [10, 16, 17] 17 (by decide +kernel) (by decide)
  · exact inside [11, 12, 17] 11 (by decide +kernel) (by decide)
  · exact inside [11, 12, 17] 12 (by decide +kernel) (by decide)
  · exact inside [11, 12, 17] 17 (by decide +kernel) (by decide)
  · exact inside [12, 17, 18] 12 (by decide +kernel) (by decide)
  · exact inside [12, 17, 18] 17 (by decide +kernel) (by decide)
  · exact inside [12, 17, 18] 18 (by decide +kernel) (by decide)
  · exact inside [13, 14, 18] 13 (by decide +kernel) (by decide)
  · exact inside [13, 14, 18] 14 (by decide +kernel) (by decide)
  · exact inside [13, 14, 18] 18 (by decide +kernel) (by decide)
  · exact inside [0, 1, 20] 0 (by decide +kernel) (by decide)
  · exact inside [0, 1, 20] 1 (by decide +kernel) (by decide)
  · exact inside [0, 1, 20] 20 (by decide +kernel) (by decide)
  · exact inside [2, 3, 21] 2 (by decide +kernel) (by decide)
  · exact inside [2, 3, 21] 3 (by decide +kernel) (by decide)
  · exact inside [2, 3, 21] 21 (by decide +kernel) (by decide)
  · exact inside [2, 20, 21] 2 (by decide +kernel) (by decide)
  · exact inside [2, 20, 21] 20 (by decide +kernel) (by decide)
  · exact inside [2, 20, 21] 21 (by decide +kernel) (by decide)
  · exact inside [4, 21, 22] 4 (by decide +kernel) (by decide)
  · exact inside [4, 21, 22] 21 (by decide +kernel) (by decide)
  · exact inside [4, 21, 22] 22 (by decide +kernel) (by decide)
  · exact inside [5, 6, 22] 5 (by decide +kernel) (by decide)
  · exact inside [5, 6, 22] 6 (by decide +kernel) (by decide)
  · exact inside [5, 6, 22] 22 (by decide +kernel) (by decide)
  · exact inside [6, 15, 22] 6 (by decide +kernel) (by decide)
  · exact inside [6, 15, 22] 15 (by decide +kernel) (by decide)
  · exact inside [6, 15, 22] 22 (by decide +kernel) (by decide)
  · exact inside [15, 16, 23] 15 (by decide +kernel) (by decide)
  · exact inside [15, 16, 23] 16 (by decide +kernel) (by decide)
  · exact inside [15, 16, 23] 23 (by decide +kernel) (by decide)
  · exact inside [15, 22, 23] 15 (by decide +kernel) (by decide)
  · exact inside [15, 22, 23] 22 (by decide +kernel) (by decide)
  · exact inside [15, 22, 23] 23 (by decide +kernel) (by decide)
  · exact inside [16, 17, 23] 16 (by decide +kernel) (by decide)
  · exact inside [16, 17, 23] 17 (by decide +kernel) (by decide)
  · exact inside [16, 17, 23] 23 (by decide +kernel) (by decide)
  · exact inside [17, 18, 23] 17 (by decide +kernel) (by decide)
  · exact inside [17, 18, 23] 18 (by decide +kernel) (by decide)
  · exact inside [17, 18, 23] 23 (by decide +kernel) (by decide)
  · exact inside [20, 21, 23] 20 (by decide +kernel) (by decide)
  · exact inside [20, 21, 23] 21 (by decide +kernel) (by decide)
  · exact inside [20, 21, 23] 23 (by decide +kernel) (by decide)
  · exact inside [21, 22, 23] 21 (by decide +kernel) (by decide)
  · exact inside [21, 22, 23] 22 (by decide +kernel) (by decide)
  · exact inside [21, 22, 23] 23 (by decide +kernel) (by decide)
theorem excludeNear : ¬ NearCase (solution 114) := by
  intro h
  obtain ⟨Y,c⟩ := competitor h
  exact noNearer Y c.fixed c.unit c.near c.less
end
end Cover24
