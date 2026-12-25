import DiskCovering.Geometry.Rim.ForceBounds
namespace DiskCover.Plantri.Force
open Real Finset FixedRim.Ten
variable {n : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}
set_option maxHeartbeats 1800000

theorem order {l : ℕ} (w : Witness g z s) (lt : s < R^2) (v : ℕ → Fin n)
    (card : g.b.card = l) (start : (v 0,v 1) ∈ g.b)
    (succ : ∀ i : Fin l, ∀ j : Fin n, (v i.val,j) ∈ g.b → j = v (i.val+1)) :
    ∃ t : ℕ → ℝ, t l = t 0 + 2*π ∧ ∀ i < l, t (i+1)-t i ≤ α ∧
      d (pt (t i)) (z (v i)) ≤ s ∧ d (pt (t (i+1))) (z (v i)) ≤ s := by
  obtain ⟨m,hm,u,θ,close,lap,inj,edges,arcs⟩ := w.1
  have eq : m = g.b.card := by
    rw [← card_range m]
    apply card_bij (fun i _ => (u i,u (i+1)))
    · exact fun i h => (edges _).mpr ⟨i,mem_range.mp h,rfl⟩
    · exact fun i h j p e => inj i (mem_range.mp h) j (mem_range.mp p) (congrArg Prod.fst e)
    intro x h
    obtain ⟨i,hi,rfl⟩ := (edges _).mp h
    exact ⟨i,mem_range.mpr hi,rfl⟩
  have e := eq.trans card
  clear eq
  subst m
  obtain ⟨a,ha,h⟩ := (edges _).mp start
  let U (i : ℕ) := if i < l then u i else u (i-l)
  let T (i : ℕ) := if i < l then θ i else θ (i-l)+2*π
  have next (i : ℕ) (hi : i < l+l) :
      (U i,U (i+1)) ∈ g.b ∧ T (i+1)-T i ≤ α ∧
      d (pt (T i)) (z (U i)) ≤ s ∧ d (pt (T (i+1))) (z (U i)) ≤ s := by
    have one (j : ℕ) (hj : j < l) :
        (u j,u (j+1)) ∈ g.b ∧ θ (j+1)-θ j ≤ α ∧
        d (pt (θ j)) (z (u j)) ≤ s ∧ d (pt (θ (j+1))) (z (u j)) ≤ s := by
      obtain ⟨p,q⟩ := arcs j hj
      exact ⟨(edges _).mpr ⟨j,hj,rfl⟩,arc lt p q,q _ ⟨le_rfl,p⟩,q _ ⟨p,le_rfl⟩⟩
    by_cases p : i < l
    · have r : U (i+1) = u (i+1) ∧ T (i+1) = θ (i+1) := by
        rcases Nat.eq_or_lt_of_le (show i+1 ≤ l from p) with e|e
        · rw [e]; simp [U,T,close,lap]
        simp [U,T,e]
      rw [r.1,r.2]
      simpa only [U,T,ite_eq_left p] using one i p
    simp only [U,T,ite_eq_right p,ite_eq_right (show ¬i+1 < l by omega),wrap,
      show i+1-l=i-l+1 by omega,add_sub_add_right_eq_sub]
    exact one (i-l) (by omega)
  have labels (i : ℕ) (hi : i ≤ l) : U (a+i) = v i := by
    induction i with
    | zero => simpa [U,ha] using (congrArg Prod.fst h).symm
    | succ i ih =>
      have q := (next (a+i) (by omega)).1
      rw [ih (by omega)] at q
      exact succ ⟨i,hi⟩ _ q
  refine ⟨fun i => T (a+i),by simp [T,ha],?_⟩
  intro i hi
  rw [← labels i hi.le]
  exact (next (a+i) (by omega)).2

theorem rotated {p q : P} (a : ℝ) (h : d p q ≤ s) : d (turn a p) (turn a q) ≤ s := by
  rwa [turn_d]

theorem ends {p : P} {a b : ℝ} (h : d (pt b) p ≤ s) :
    d (pt (b-a)) (turn a p) ≤ s := by rw [← turn_pt]; exact rotated a h

#print axioms order
end DiskCover.Plantri.Force
