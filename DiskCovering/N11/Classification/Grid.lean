import DiskCovering.N11.Classification.Setup
import DiskCovering.Optimization.AngleGrid
import DiskCovering.Geometry.Rim.ForceOrder
namespace DiskCover.Plantri.Grid
open Real Finset FixedRim.Eleven
noncomputable section
set_option maxHeartbeats 1400000

theorem arc {s a b : ℝ} {p : P} (lt : s < limit) (ord : a ≤ b)
    (hit : ∀ x ∈ Set.Icc a b, d (pt x) p ≤ s) : b-a ≤ 1240761*unit := by
  by_contra! h
  have t := diameter_sq (hit _ ⟨le_rfl,ord⟩)
    (hit (a+1240761*unit) ⟨by unfold unit; linarith [pi_pos],by linarith⟩)
  rw [chord_length] at t
  have c := cosUpper 1240761 (by decide) 7112 (by decide +kernel)
  norm_num at c
  norm_num [limit] at lt
  linarith

theorem shortcut {g : Mesh 11} {z s i j a b} (w : Witness g z s) (lt : s < limit)
    (e : edge g i j) (p : d (pt a) (z i) ≤ s) (q : d (pt b) (z j) ≤ s)
    (hi : b-a ≤ 4*(1240761*unit)) : b-a ≤ 2748011*unit := by
  have c := cosUpper 2748011 (by decide) (-1552) (by decide +kernel)
  norm_num at c
  apply anchor_angle w lt e p q (by unfold unit; positivity)
  · norm_num [limit]; linarith
  unfold unit at *
  linarith [pi_pos]

theorem rod {p q : P} {s : ℝ} (x y k : ℤ) (h : 0 ≤ k ∧ 361*(x^2+y^2) ≤ k^2)
    (lt : s < limit) (hit : d p q ≤ s) :
    (50*x:ℝ)*(p.1-q.1)+(50*y:ℝ)*(p.2-q.2) ≤ k := by
  have c : 361*((x:ℝ)^2+(y:ℝ)^2) ≤ (k:ℝ)^2 := by exact_mod_cast h.2
  have u := Cuts.projection (v:=(50*x,50*y)) (cost:=k) (hit.trans lt.le)
    (by exact_mod_cast h.1) (by norm_num [sq,limit]; linarith)
  simp only [dot] at u
  linarith only [u]

variable {n : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}
theorem order {l : ℕ} (w : Witness g z s) (lt : s < limit) (v : ℕ → Fin n)
    (card : g.b.card = l) (start : (v 0,v 1) ∈ g.b)
    (succ : ∀ i : Fin l, ∀ j : Fin n, (v i.val,j) ∈ g.b → j = v (i.val+1)) :
    ∃ t : ℕ → ℝ, t l = t 0 + 2*π ∧ ∀ i < l, t (i+1)-t i ≤ 1240761*unit ∧ t i ≤ t (i+1) ∧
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
      (U i,U (i+1)) ∈ g.b ∧ T (i+1)-T i ≤ 1240761*unit ∧ T i ≤ T (i+1) ∧
      d (pt (T i)) (z (U i)) ≤ s ∧ d (pt (T (i+1))) (z (U i)) ≤ s := by
    have one (j : ℕ) (hj : j < l) :
        (u j,u (j+1)) ∈ g.b ∧ θ (j+1)-θ j ≤ 1240761*unit ∧ θ j ≤ θ (j+1) ∧
        d (pt (θ j)) (z (u j)) ≤ s ∧ d (pt (θ (j+1))) (z (u j)) ≤ s := by
      obtain ⟨p,q⟩ := arcs j hj
      exact ⟨(edges _).mpr ⟨j,hj,rfl⟩,arc lt p q,p,q _ ⟨le_rfl,p⟩,q _ ⟨p,le_rfl⟩⟩
    by_cases p : i < l
    · have r : U (i+1) = u (i+1) ∧ T (i+1) = θ (i+1) := by
        rcases Nat.eq_or_lt_of_le (show i+1 ≤ l from p) with e|e
        · rw [e]; simp [U,T,close,lap]
        simp [U,T,e]
      rw [r.1,r.2]
      simpa only [U,T,ite_eq_left p] using one i p
    simp only [U,T,ite_eq_right p,ite_eq_right (show ¬i+1 < l by omega),wrap,
      show i+1-l=i-l+1 by omega,add_sub_add_right_eq_sub,add_le_add_iff_right]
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

end
end DiskCover.Plantri.Grid
