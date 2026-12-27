import DiskCovering.N21.Classification.AngleDag
import DiskCovering.Optimization.LocalProjection
namespace DiskCover.AngleDag
open Plantri.Grid ProofDag LocalProjection

def asks (j : ℕ) : Row → List Bound
  | .rod .. => []
  | .arc i l h .. => [⟨i,j,l⟩,⟨j,i,h⟩]

def pathCheck (input : List Bound) (steps : List (Node Bound ℕ)) (j : ℕ) (rs : List Row) :=
  match execute (verify input) [] steps with
  | none => false
  | some db => (rs.flatMap (asks j)).all fun e => decide (e ∈ db)

def checkAll : List (List Bound × List (Node Bound ℕ) × ℕ) → List (List Row) → Bool
  | [], [] => true
  | (input,steps,j)::ts,rs::db => pathCheck input steps j rs && checkAll ts db
  | _, _ => false

theorem checked_pair {ts : List (List Bound × List (Node Bound ℕ) × ℕ)}
    {db : List (List Row)} (ok : checkAll ts db = true) {n : ℕ} {input steps j rs}
    (t : ts[n]? = some (input,steps,j)) (d : db[n]? = some rs) :
    pathCheck input steps j rs = true := by
  induction ts generalizing db n with
  | nil => simp at t
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    cases db with
    | nil => simp at d
    | cons y ys =>
      rw [checkAll,Bool.and_eq_true] at ok
      cases n with
      | zero =>
        simp at t d
        obtain ⟨rfl,rfl,rfl⟩ := t
        subst rs
        exact ok.1
      | succ n => exact ih ok.2 t d

def incidence (p : ℕ → P) (θ : ℕ → ℝ) (j : ℕ) (s : ℝ) : Row → Prop
  | .rod i k .. => d (p i) (p k) ≤ s
  | .arc i .. => p i = Plantri.pt (θ i-θ j)

theorem reject_paths {input : List Bound} {steps : List (Node Bound ℕ)}
    {j a b : ℕ} {rs : List Row} {θ : ℕ → ℝ} {s : ℝ} {p : ℕ → P}
    (projections : check a b rs = true) (paths : pathCheck input steps j rs = true)
    (valid : ∀ e ∈ input, Holds θ e) (small : s ≤ ((a:ℝ)/b)^2)
    (hit : ∀ r ∈ rs, incidence p θ j s r) : False := by
  unfold pathCheck at paths
  cases h : execute (verify input) [] steps with
  | none => simp [h] at paths
  | some db =>
    rw [h] at paths
    have get (r) (m : r ∈ rs) (e) (k : e ∈ asks j r) : Holds θ e :=
      bounds valid h _ (of_decide_eq_true (List.all_eq_true.mp paths e
        (List.mem_flatMap.mpr ⟨r,m,k⟩)))
    apply reject projections small p
    intro r m
    cases r with
    | rod => exact hit _ m
    | arc i l u x y g =>
      refine ⟨θ i-θ j,hit _ m,?_,?_⟩
      · have t := get _ m ⟨i,j,l⟩ (by simp [asks])
        unfold Holds B at t
        unfold B
        dsimp at t
        linarith
      · simpa [B,Holds] using get _ m ⟨j,i,u⟩ (by simp [asks])

theorem reject_paths_uninflated {input : List Bound} {steps : List (Node Bound ℕ)}
    {j a b : ℕ} {rs : List Row} {θ : ℕ → ℝ} {s : ℝ} {p : ℕ → P}
    (projections : checkUninflated a b rs = true) (paths : pathCheck input steps j rs = true)
    (valid : ∀ e ∈ input, Holds θ e) (small : s ≤ ((a:ℝ)/b)^2)
    (hit : ∀ r ∈ rs, incidence p θ j s r) : False := by
  unfold pathCheck at paths
  cases h : execute (verify input) [] steps with
  | none => simp [h] at paths
  | some db =>
    rw [h] at paths
    have get (r) (m : r ∈ rs) (e) (k : e ∈ asks j r) : Holds θ e :=
      bounds valid h _ (of_decide_eq_true (List.all_eq_true.mp paths e
        (List.mem_flatMap.mpr ⟨r,m,k⟩)))
    apply reject_uninflated projections small p
    intro r m
    cases r with
    | rod => exact hit _ m
    | arc i l u x y g =>
      refine ⟨θ i-θ j,hit _ m,?_,?_⟩
      · have t := get _ m ⟨i,j,l⟩ (by simp [asks])
        unfold Holds B at t
        unfold B
        dsimp at t
        linarith
      · simpa [B,Holds] using get _ m ⟨j,i,u⟩ (by simp [asks])

end DiskCover.AngleDag
