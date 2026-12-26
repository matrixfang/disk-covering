import DiskCovering.N21.Classification.Hops21
import DiskCovering.Reduction.BranchPrune

namespace DiskCover.TwentyOne
open Plantri Real
variable {n l : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

-- Crossing the seam subtracts a whole revolution from the edge weight.
def Cost (θ : ℕ → ℝ) (i j : ℕ) (k : ℤ) := θ j - θ i ≤ k*Grid.unit

theorem Cost.join {i j m : ℕ} {k r : ℤ} (a : Cost θ i j k) (b : Cost θ j m r) :
    Cost θ i m (k+r) := by
  unfold Cost at *
  rw [Int.cast_add]
  linarith

theorem Cost.nonnegative {i : ℕ} {k : ℤ} (a : Cost θ i i k) : 0 ≤ k := by
  have p : 0 < Grid.unit := by unfold Grid.unit; positivity
  have q : (0:ℝ) ≤ k := le_of_mul_le_mul_right (by
    rw [zero_mul]; simpa [Cost] using a : (0:ℝ)*Grid.unit ≤ k*Grid.unit) p
  exact_mod_cast q

theorem Cost.step (a : Arcs z s l u θ) (lt : s < limit) {i : ℕ} (hi : i < l) :
    Cost θ i (i+1) 847000 := by
  have e := span_sum span lt a (Nat.le_succ i) hi
  simpa [Cost,cap] using e

private theorem chord_cap {p q : ℝ} (len : q-p ≤ 4*cap)
    (small : d (Plantri.pt p) (Plantri.pt q) ≤ 16*s) (lt : s < limit) :
    q-p ≤ 1770000*Grid.unit := by
  by_contra! far
  have a : 0 ≤ 1770000*Grid.unit := by unfold Grid.unit; positivity
  have b : q-p ≤ π := by unfold cap Grid.unit at len; linarith [pi_pos]
  have co := upperCos 1770000 (by decide) 44300 (by decide +kernel)
  norm_num at co
  have e := chord_length p (q-p)
  rw [add_sub_cancel] at e
  unfold limit at lt
  linarith [cos_le_cos_of_nonneg_of_le_pi a b far.le]

theorem Cost.direct (w : Witness h z s) (lt : s < limit) (a : Arcs z s l u θ)
    {i j : ℕ} (ij : i ≤ j) (jl : j < l) (len : j+1 ≤ i+4)
    (e : edge h (u i) (u j)) : Cost θ i (j+1) 1770000 := by
  obtain ⟨o,p⟩ := a i (by omega)
  obtain ⟨r,q⟩ := a j jl
  have f := anchor_distance w e (p _ ⟨le_rfl,o⟩) (q _ ⟨r,le_rfl⟩)
  have t := span_sum span lt a (show i ≤ j+1 by omega) jl
  have k : ((j+1:ℕ):ℝ) - i ≤ 4 := by
    have : ((j+1:ℕ):ℝ) ≤ i+4 := by exact_mod_cast len
    linarith
  have b := chord_cap (t.trans (mul_le_mul_of_nonneg_right k span.pos.le)) f lt
  simpa [Cost] using b

theorem Cost.seam (w : Witness h z s) (lt : s < limit) (a : Arcs z s l u θ)
    (lap : θ l = θ 0 + 2*π) {i j : ℕ} (il : i < l) (jl : j < l)
    (len : l+j+1 ≤ i+4) (e : edge h (u i) (u j)) :
    Cost θ i (j+1) (-8230000) := by
  obtain ⟨o,p⟩ := a i il
  obtain ⟨r,q⟩ := a j jl
  have f := anchor_distance w e (p _ ⟨le_rfl,o⟩) (q _ ⟨r,le_rfl⟩)
  rw [← Plantri.wrap (θ (j+1))] at f
  have t := span_sum span lt a il.le le_rfl
  have v := span_sum span lt a (Nat.zero_le _) jl
  have k : (l:ℝ)+j+1 ≤ i+4 := by exact_mod_cast len
  have len' : θ (j+1)+2*π-θ i ≤ 4*cap := by
    rw [Nat.cast_zero,Nat.cast_succ] at v
    linarith [mul_le_mul_of_nonneg_right k span.pos.le]
  have b := chord_cap len' f lt
  norm_num [Cost,Grid.unit]
  unfold Grid.unit at b
  linarith

theorem Cost.close (lap : θ l = θ 0 + 2*π) : Cost θ l 0 (-10000000) := by
  norm_num [Cost,Grid.unit]; linarith

#print axioms Cost.direct
#print axioms Cost.seam
#print axioms Cost.nonnegative
end DiskCover.TwentyOne

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim
variable {n l : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

-- Only chord shortcuts of width at most four are needed in this pass.
def arcEdge (A : Pack n) (i j : ℕ) : Bool :=
  if hi : i < n then
    if hj : j < n then decide (edge (mesh [] A) ⟨i,hi⟩ ⟨j,hj⟩) else false
  else false

def jumps (l : ℕ) (A : Pack n) (i : ℕ) : List (ℕ × ℤ) :=
  if i < l then
    (i+1,847000) :: (List.range l).filterMap fun j =>
      if arcEdge A i j then
        if i ≤ j ∧ j+1 ≤ i+4 then some (j+1,1770000)
        else if l+j+1 ≤ i+4 then some (j+1,-8230000) else none
      else none
  else if i = l then [(0,-10000000)] else []

theorem jumps_sound (w : Witness h z s) (lt : s < limit) (a : Arcs z s l u θ)
    (lap : θ l = θ 0 + 2*Real.pi) (seq : ∀ i < l, (u i).val = i)
    (A : Pack n) (sub : A ⊆ h.f) (i : ℕ) (v : ℕ × ℤ) (m : v ∈ jumps l A i) :
    Cost θ i v.1 v.2 := by
  unfold jumps at m
  split at m
  · rename_i hi
    rcases List.mem_cons.mp m with rfl|m
    · exact Cost.step a lt hi
    obtain ⟨j,m,e⟩ := List.mem_filterMap.mp m
    have hj := List.mem_range.mp m
    split at e
    · rename_i adj
      have ed : edge h (u i) (u j) := by
        unfold arcEdge at adj
        split at adj
        · split at adj
          · obtain ⟨x,m,p⟩ := of_decide_eq_true adj
            refine ⟨x,sub m,?_⟩
            rw [show u i = ⟨i,by omega⟩ from Fin.ext (seq i hi),
              show u j = ⟨j,by omega⟩ from Fin.ext (seq j hj)]
            exact p
          contradiction
        contradiction
      split at e
      · rename_i d
        cases e
        exact Cost.direct w lt a d.1 hj d.2 ed
      split at e
      · rename_i d
        cases e
        exact Cost.seam w lt a lap hi hj d ed
      contradiction
    contradiction
  split at m
  · rename_i eq
    subst i
    obtain rfl := List.mem_singleton.mp m
    exact Cost.close lap
  contradiction

def safePaths (E : ℕ → List (ℕ × ℤ)) (root : ℕ) : ℕ → ℕ → ℤ → Bool
  | 0,i,d => decide (i = root → 0 ≤ d)
  | fuel+1,i,d => decide (i = root → 0 ≤ d) &&
      (E i).all fun p => safePaths E root fuel p.1 (d+p.2)

theorem paths_ok {E : ℕ → List (ℕ × ℤ)}
    (ok : ∀ i, ∀ v ∈ E i, Cost θ i v.1 v.2)
    (root fuel i : ℕ) (d : ℤ) (p : Cost θ root i d) : safePaths E root fuel i d = true := by
  have q : i = root → 0 ≤ d := by rintro rfl; exact p.nonnegative
  induction fuel generalizing i d with
  | zero => rw [safePaths,decide_eq_true_eq]; exact q
  | succ f ih =>
    rw [safePaths,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨q,fun v m => ?_⟩
    exact ih _ _ (p.join (ok i v m)) (by rintro e; exact (e ▸ p.join (ok i v m) : Cost θ root root _).nonnegative)

def solvent (l : ℕ) (A : Pack n) : Bool :=
  (List.range l).all fun i => safePaths (jumps l A) i (l+1) i 0

theorem solvent_ok (w : Witness h z s) (lt : s < limit) (a : Arcs z s l u θ)
    (lap : θ l = θ 0 + 2*Real.pi) (seq : ∀ i < l, (u i).val = i)
    (A : Pack n) (sub : A ⊆ h.f) : solvent l A = true := by
  apply List.all_eq_true.mpr
  intro i _
  exact paths_ok (jumps_sound w lt a lap seq A sub) i _ i 0 (by simp [Cost])

#print axioms solvent_ok
end DiskCover.TwentyOne
