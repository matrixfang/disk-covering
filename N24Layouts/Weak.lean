import Frame
import Rival24
import Replacement
namespace Cover24
open DiskCover Plantri Plantri.FixedRim Real AngleDag
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

def ExactFrame (z : Layout 24) (u : ℕ → Fin 24) (θ : ℕ → ℝ) : Prop :=
  ∃ p : List ℕ → P, ∀ i : Fin 58, comparison z u θ p i.val = X i.val

variable {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
theorem competitorEq (small : s ≤ solution 114) (a : Arcs z s 15 u θ)
    (lap : θ 15 = θ 0 + 2*π) (m : FaceProjection.Meets z u s activeFaces)
    (zone : ∀ i : Fin 15, |θ i - θ 0 - ref i| ≤ 74000*Grid.unit) :
    ExactFrame z u θ := by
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
  refine ⟨p,equalityFrame Y ?_ ?_ ?_ ?_⟩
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
  apply le_trans _ small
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

theorem frameCenters (e : ExactFrame z u θ) (i : Fin 24) (hi : i ≠ 19) :
    Force.turn (θ 0) (z (u i.val)) = centers solution i := by
  obtain ⟨p,h⟩ := e
  fin_cases i
  · exact h 8
  · exact h 9
  · exact h 10
  · exact h 11
  · exact h 12
  · exact h 13
  · exact h 14
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7
  · exact h 15
  · exact h 16
  · exact h 17
  · exact h 18
  · exact (hi rfl).elim
  · exact h 19
  · exact h 20
  · exact h 21
  · exact h 22

theorem pullFrame (τ : Fin 24 → Fin 24) (e : ExactFrame (z ∘ τ) u θ) :
    ExactFrame z (τ ∘ u) θ := by
  obtain ⟨p,hp⟩ := e
  refine ⟨p,?_⟩
  intro i
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3
  · exact hp 4
  · exact hp 5
  · exact hp 6
  · exact hp 7
  · exact hp 8
  · exact hp 9
  · exact hp 10
  · exact hp 11
  · exact hp 12
  · exact hp 13
  · exact hp 14
  · exact hp 15
  · exact hp 16
  · exact hp 17
  · exact hp 18
  · exact hp 19
  · exact hp 20
  · exact hp 21
  · exact hp 22
  · exact hp 23
  · exact hp 24
  · exact hp 25
  · exact hp 26
  · exact hp 27
  · exact hp 28
  · exact hp 29
  · exact hp 30
  · exact hp 31
  · exact hp 32
  · exact hp 33
  · exact hp 34
  · exact hp 35
  · exact hp 36
  · exact hp 37
  · exact hp 38
  · exact hp 39
  · exact hp 40
  · exact hp 41
  · exact hp 42
  · exact hp 43
  · exact hp 44
  · exact hp 45
  · exact hp 46
  · exact hp 47
  · exact hp 48
  · exact hp 49
  · exact hp 50
  · exact hp 51
  · exact hp 52
  · exact hp 53
  · exact hp 54
  · exact hp 55
  · exact hp 56
  · exact hp 57

#print axioms frameCenters
#print axioms pullFrame

theorem normalOfFrame {y : Layout 24} (cov : Covers y (solution 114))
    (e : ∃ v φ, ExactFrame y v φ) :
    Gap24.Normal (centers solution) y (solution 114) := by
  obtain ⟨v,φ,h⟩ := e
  exact (Gap24.classify refBox refS coverRef (fun _ =>
    ⟨φ 0,fun i => v i.val,fun i hi => frameCenters h i hi⟩)).mp cov

#print axioms competitorEq
#print axioms normalOfFrame
end Cover24
