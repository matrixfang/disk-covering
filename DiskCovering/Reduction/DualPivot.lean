import DiskCovering.Reduction.DualLinks

-- Resolve a many-way tie by a fan. The pivot at a boundary junction is the incoming site.
namespace DiskCover.Plantri
open Finset

variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)}

def ValidFace (c : Layout n) (v : Finset (Fin n)) (f : Face n) : Prop :=
  f.1 ∈ v ∧ f.2.1 ∈ v ∧ f.2.2 ∈ v ∧ f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 ∧ Common c v f

theorem Cycle.touch (w : Cycle c v) {k : ℕ} (hk : k < w.l) :
    Touch c v (w.u k) (w.u (k+1)) :=
  ⟨_,unitD _,(w.runs k hk).last,w.atEnd hk⟩

-- Each pair either has a second contact or is confined to one event.
-- At a boundary junction the incoming site is the pivot. Else use the least tied label.
noncomputable section
open Classical
def centre (c : Layout n) (v : Finset (Fin n)) (ne : v.Nonempty) (p : P) : Fin n :=
  let u := v.filter (fun a => Near c v a p)
  u.min' (by
    obtain ⟨i,hi,h⟩ := exists_min_image v (fun i => d p (c i)) ne
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)

theorem centre_mem (c : Layout n) (v : Finset (Fin n)) (ne : v.Nonempty) (p : P) :
    centre c v ne p ∈ v ∧ Near c v (centre c v ne p) p :=
  mem_filter.mp (min'_mem _ _)

def RimEdge (w : Cycle c v) (i j : Fin n) : Prop :=
  ∃ k < w.l, (w.u k = i ∧ w.u (k+1) = j) ∨ (w.u k = j ∧ w.u (k+1) = i)

def Fixed (c : Layout n) (v : Finset (Fin n)) (i j : Fin n) (p : P) : Prop :=
  p ∈ D ∧ Near c v i p ∧ Near c v j p ∧
  ∀ q ∈ D, Near c v i q → Near c v j q → q = p

def Cut (w : Cycle c v) (i j : Fin n) := ¬ RimEdge w i j ∧ ∃ p, Fixed c v i j p

theorem cut_swap {w : Cycle c v} {i j : Fin n} (h : Cut w i j) : Cut w j i := by
  obtain ⟨no,p,hp,a,b,unique⟩ := h
  refine ⟨?_,p,hp,b,a,fun q hq x y => unique q hq y x⟩
  rintro ⟨k,hk,e⟩
  exact no ⟨k,hk,e.symm⟩

theorem Cycle.nonempty (w : Cycle c v) : v.Nonempty :=
  ⟨_,(w.runs 0 (by have := w.big; omega)).mem⟩

def Junction (w : Cycle c v) (p : P) (k : ℕ) := k < w.l ∧ pt (w.θ (k+1)) = p

def pivot (w : Cycle c v) (p : P) : Fin n :=
  if h : ∃ k, Junction w p k then w.u h.choose else centre c v w.nonempty p

theorem pivot_mem (w : Cycle c v) (p : P) : pivot w p ∈ v ∧ Near c v (pivot w p) p := by
  unfold pivot
  split
  next h =>
    have z := h.choose_spec
    exact ⟨(w.runs _ z.1).mem,(congrArg (Near c v (w.u h.choose)) z.2).mp (w.runs _ z.1).last⟩
  exact centre_mem c v w.nonempty p

theorem pivot_end (w : Cycle c v) {k : ℕ} (hk : k < w.l) :
    pivot w (pt (w.θ (k+1))) = w.u k := by
  have h : ∃ j, Junction w (pt (w.θ (k+1))) j := ⟨k,hk,rfl⟩
  have mono (a b : ℕ) (ab : a < b) (le : b ≤ w.l) : w.θ a < w.θ b := by
    induction b with
    | zero => omega
    | succ b ih =>
      have step := (w.runs b (by omega)).inc
      rcases (show a ≤ b by omega).eq_or_lt with rfl|lt
      · exact step
      exact (ih lt (by omega)).trans step
  have sep (a b : ℕ) (ab : a < b) (le : b < w.l) :
      pt (w.θ (a+1)) ≠ pt (w.θ (b+1)) := by
    have high : w.θ (b+1) ≤ w.θ w.l := by
      rcases (show b+1 ≤ w.l from le).eq_or_lt with e|lt
      · rw [e]
      exact (mono _ _ lt le_rfl).le
    apply pt_ne (mono _ _ (by omega) (by omega))
    linarith only [high,mono 0 (a+1) (by omega) (by omega),w.turn]
  rw [pivot,dite_eq_left h]
  have h' := h.choose_spec
  rcases lt_trichotomy h.choose k with lt|eq|gt
  · exact (sep _ _ lt hk h'.2).elim
  · rw [eq]
  exact (sep _ _ gt h'.1 h'.2.symm).elim

def FanFace (w : Cycle c v) (f : Face n) : Prop :=
  ValidFace c v f ∧ ¬ Cut w f.1 f.2.1 ∧
  ∃ p ∈ D, Near c v f.1 p ∧ Near c v f.2.1 p ∧ f.2.2 = pivot w p

end
end DiskCover.Plantri
#print axioms DiskCover.Plantri.pivot_end
