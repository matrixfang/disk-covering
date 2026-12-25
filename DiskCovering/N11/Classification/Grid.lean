import DiskCovering.N11.Classification.Setup
import DiskCovering.Optimization.CosineBounds
import DiskCovering.Optimization.Projection
import DiskCovering.Geometry.Rim.ForceOrder
namespace DiskCover.Plantri.Grid
open Real Finset FixedRim.Eleven
noncomputable section
set_option maxHeartbeats 1400000

theorem cosUpper (n : ℤ) (hn : |n| ≤ 15000000) (a : ℤ)
    (chk : (C n + E)*10000 ≤ a*S) : cos (n*unit) ≤ a/10000 := by
  have h := (abs_le.mp (approx n hn)).1
  have c : ((C n:ℝ)+E)*10000 ≤ a*(S:ℝ) := by exact_mod_cast chk
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S])
  linarith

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

def EndOK (n x y k : ℤ) : Prop :=
  |n| ≤ 15000000 ∧ |2500000-n| ≤ 15000000 ∧
  k*S ≤ x*C n+y*C (2500000-n)-(|x|+|y|)*E
instance (n x y k : ℤ) : Decidable (EndOK n x y k) := by unfold EndOK; infer_instance

theorem endPt {n x y k : ℤ} (h : EndOK n x y k) :
    (k:ℝ) ≤ x*cos (n*unit)+y*sin (n*unit) := by
  have one (a w : ℤ) (m : |a| ≤ 15000000) :
      w*(C a:ℝ)-|(w:ℝ)| * E ≤ w*(S*cos (a*unit)) := by
    have z := mul_le_mul_of_nonneg_left (approx a m) (abs_nonneg (w:ℝ))
    rw [← abs_mul] at z
    linarith only [(abs_le.mp z).2]
  have z := one (2500000-n) y h.2.1
  rw [show ((2500000-n:ℤ):ℝ)*unit = π/2 - n*unit by push_cast; unfold unit; ring,cos_pi_div_two_sub] at z
  have r : (k:ℝ)*S ≤ x*(C n:ℝ)+y*(C (2500000-n):ℝ)-(|(x:ℝ)|+|(y:ℝ)|)*E := by
    exact_mod_cast h.2.2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S])
  linarith only [r,z,one n x h.1]

def B (a b : ℝ) (n : ℤ) := b-a ≤ n*unit
theorem link {a b c : ℝ} {m n : ℤ} (p : B a b m) (q : B b c n) : B a c (m+n) := by
  unfold B at *
  push_cast
  linarith

theorem support {a b : ℝ} {u v : ℤ} (x y k : ℤ)
    (lo : B b a u) (hi : B a b v)
    (h : u+v < 5000000 ∧ 0 ≤ k ∧ EndOK (-u) x y k ∧ EndOK v x y k) :
    (k:ℝ) ≤ x*(pt (b-a)).1+y*(pt (b-a)).2 := by
  apply Force.sector _ _ _ _ _ _ _ (endPt h.2.2.1) (endPt h.2.2.2)
  · unfold B at lo; push_cast; linarith
  · exact hi
  · have t : (u:ℝ)+v < 5000000 := by exact_mod_cast h.1
    push_cast
    unfold unit
    nlinarith [mul_lt_mul_of_pos_right t pi_pos]
  exact_mod_cast h.2.1

theorem fallback (x y k : ℤ) (a : ℝ)
    (h : k ≤ 0 ∧ x^2+y^2 ≤ k^2) :
    (k:ℝ) ≤ x*(pt a).1+y*(pt a).2 := by
  have p : (k:ℝ) ≤ 0 := by exact_mod_cast h.1
  have c : (x:ℝ)^2+(y:ℝ)^2 ≤ (k:ℝ)^2 := by exact_mod_cast h.2
  have e := congrArg (fun z => ((x:ℝ)^2+(y:ℝ)^2)*z) (sin_sq_add_cos_sq a)
  simp only [pt]
  nlinarith only [p,c,e,sq_nonneg ((x:ℝ)*sin a-y*cos a)]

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


#print axioms order
#print axioms support
end
end DiskCover.Plantri.Grid

namespace DiskCover.Plantri.Grid
theorem cut {a b : ℝ} (k : ℤ) (h : B a b k → False) : B b a (-k) := by
  unfold B at *
  push_cast
  by_contra! q; apply h; linarith
theorem zero (a : ℝ) : B a a 0 := by simp [B]
theorem wrapB {a b c : ℝ} (k : ℤ) (e : c = b+2*Real.pi)
    (h : B a c k) : B a b (k-10000000) := by
  unfold B unit at *
  push_cast
  linarith
end DiskCover.Plantri.Grid
