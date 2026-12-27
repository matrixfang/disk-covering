import DiskCovering.Reduction.UniqueSides
import DiskCovering.Reduction.Collapse
import DiskCovering.N11.Classification.Grid
import DiskCovering.N11.Classification.Target

namespace DiskCover.Plantri.FixedRim.Eleven
open Finset Grid
abbrev F := Face 11
abbrev I := Fin 11
abbrev Edge := Pair 11
abbrev R (b : ℕ) := cycle 11 b
abbrev M (b : ℕ) (T : Pack 11) := mesh (R b) T

structure State (b : ℕ) (t : ℝ) where
  T : Pack 11
  fit : Fits (R b) (pool (permitted 11 b 5)) T
  uniq : UniqueSides T
  back : ∀ i j, has (M b T) i j → (i,j) ∈ R b ∨ has (M b T) j i
  budget : T.card ≤ 20-b
  feas : FeasibleBelow t (M b T)
  lt : t ≤ limit

theorem normalized {t : ℝ} (le : t ≤ limit) (imp : Improvement 11 t) :
    Nonempty (State 9 t) ∨ Nonempty (State 10 t) := by
  obtain ⟨c,s,h,cov⟩ := imp
  have lt := h.trans_le le
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans (by norm_num [limit]))
  have v : FeasibleBelow limit g := ⟨z,s,lt,w⟩
  obtain ⟨a,b⟩ := rim_bounds (m:=8) d (by norm_num [limit]) span.pos
    (by norm_num; exact capacity.le) span.arc v
  obtain ⟨y,m,σ,_,_,_,_,e,_⟩ := generate_ordered d v span (by omega) b.le
  obtain ⟨T,p,rfl⟩ := mem_image.mp m
  have fit := (fill_fits (empty_subset _) p).2
  have st : Nonempty (State g.b.card t) := by
    refine ⟨⟨T,fit,unique_map e d fit.1,?_,?_,⟨_,s,h,transfer e w⟩,le⟩⟩
    · intro i j q
      obtain ⟨u,rfl⟩ := σ.surjective i
      obtain ⟨v,rfl⟩ := σ.surjective j
      rcases paired d _ _ ((has_map e u v).mp q) with r|r
      · exact .inl (List.mem_toFinset.mp ((e.1 _ _).mpr r))
      exact .inr ((has_map e _ _).mpr r)
    have r : T.card ≤ g.f.card := face_le e fit.1
    have c := card_le_univ g.v
    rw [Fintype.card_fin] at c
    have := face_budget d
    omega
  rcases (show g.b.card=9 ∨ g.b.card=10 by omega) with p|p
  · left; rwa [p] at st
  right; rwa [p] at st

variable {b : ℕ} {t : ℝ}

def Pick (s : State b t) (x : F) := x ∈ s.T
def Need (s : State b t) (e : Edge) := has (M b s.T) e.1 e.2

theorem rim (s : State b t) (e : Edge) (ok : e ∈ R b := by decide +kernel) : Need s e := s.fit.2 e ok

theorem rev {s : State b t} {x : F} (hx : Pick s x) (e : Edge)
    (ok : sideOf e.swap x ∧ e.swap ∉ R b := by decide +kernel) : Need s e :=
  (s.back _ _ ⟨x,hx,ok.1⟩).resolve_left ok.2

theorem clash {s : State b t} {x y : F} (hx : Pick s x) (hy : Pick s y)
    (e : Edge) (ok : sideOf e x ∧ sideOf e y ∧ x ≠ y := by decide +kernel) : False :=
  ok.2.2 (s.uniq _ hx _ hy _ ok.1 ok.2.1)

def All (s : State b t) : List F → Prop
  | [] => True
  | x::xs => Pick s x ∧ All s xs

theorem subset {s : State b t} {L : List F} (h : All s L) : L.toFinset ⊆ s.T := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [List.toFinset_cons]; exact insert_subset h.1 (ih h.2)

theorem over (s : State b t) (L : List F) (big : 20-b < L.toFinset.card)
    (p : All s L) : False := big.not_ge ((card_le_card (subset p)).trans s.budget)

theorem block (s : State b t) (L : List F) (p : All s L)
    {h : Mesh 11} (bad : ¬FeasibleBelow t h)
    (σ : Equiv.Perm I) (f : I → I) (e : Copies (M b L.toFinset) h σ f) : False :=
  bad ((Copies.dominates e).below ((Dominates.of_subset (g:=M b s.T) (h:=M b L.toFinset) rfl (subset p)).below s.feas))

theorem flip {h : Mesh 11} (bad : ¬FeasibleBelow t h) : ¬FeasibleBelow t (mirror h) := by
  rintro ⟨z,s,lt,w⟩
  exact bad ⟨_,s,lt,reflect_witness w⟩

def Options (s : State b t) : List F → Prop
  | [] => False
  | x::xs => Pick s x ∨ Options s xs

theorem branch {s : State b t} {e : Edge} (h : Need s e) (L : List F)
    (all : ∀ x ∈ pool (permitted 11 b 5), sideOf e x → x ∈ L) : Options s L := by
  obtain ⟨x,m,q⟩ := h
  have a := all x (s.fit.1 m) q
  clear all
  induction L with
  | nil => simp at a
  | cons y ys ih =>
    rcases List.mem_cons.mp a with rfl|p
    · exact .inl m
    exact .inr (ih p)
end DiskCover.Plantri.FixedRim.Eleven

namespace DiskCover.Plantri.FixedRim.Eleven
open Finset

def canon (i j k : I) : F :=
  if i < j ∧ i < k then (i,j,k) else if j < k then (j,k,i) else (k,i,j)
theorem choices {b t} {s : State b t} {e : Edge} (h : Need s e) (L : List F)
    (ok : ∀ k : I, e.1 ≠ k → e.2 ≠ k → permitted 11 b 5 e.2 k = true →
      permitted 11 b 5 k e.1 = true → canon e.1 e.2 k ∈ L) : Options s L := by
  apply branch h L
  rintro ⟨i,j,k⟩ m q
  simp only [pool,mem_filter] at m
  have ij : i < j := m.2.1
  have ik : i < k := m.2.2.1
  rcases q with rfl|rfl|rfl
  · have a := ok k (by simp;omega) (by simp;omega) m.2.2.2.2.2.1 m.2.2.2.2.2.2
    simpa [canon,m.2.1,m.2.2.1] using a
  · have a := ok i (by simp;omega) (by simp;omega) m.2.2.2.2.2.2 m.2.2.2.2.1
    simpa [canon,not_lt.mpr ij.le,not_lt.mpr ik.le] using a
  have a := ok j (by simp;omega) (by simp;omega) m.2.2.2.2.1 m.2.2.2.2.2.1
  simpa [canon,not_lt.mpr ik.le,ij] using a
end DiskCover.Plantri.FixedRim.Eleven

namespace DiskCover.Plantri.FixedRim.Eleven
theorem chordOf {b t} {s : State b t} {x : F} (m : Pick s x) (i j : I)
    (ok : i ∈ [x.1,x.2.1,x.2.2] ∧ j ∈ [x.1,x.2.1,x.2.2] := by decide +kernel) : edge (M b s.T) i j :=
  ⟨x,m,ok⟩
end DiskCover.Plantri.FixedRim.Eleven
