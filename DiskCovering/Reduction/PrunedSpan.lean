import DiskCovering.Reduction.PrunedRim

namespace DiskCover.Plantri
open Finset Real
variable {n k l : ℕ} {g : Mesh n} {z : Layout n} {s t α : ℝ}

theorem edge_distance (w : Witness g z s) {i j : Fin n} (e : edge g i j) :
    d (z i) (z j) ≤ 4*s := by
  obtain ⟨⟨a,b,c⟩,m,hi,hj⟩ := e
  obtain ⟨p,_,x,y,v⟩ := w.2 _ m
  have hit (u : Fin n) (h : u ∈ [a,b,c]) : d (z u) p ≤ s := by
    have eq : d (z u) p = d p (z u) := by unfold d; ring
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact x
    · exact y
    · exact v
  exact diameter_sq (hit i hi) (hit j hj)

theorem anchor_distance (w : Witness g z s) {i j : Fin n} (e : edge g i j)
    {p q : P} (a : d p (z i) ≤ s) (b : d q (z j) ≤ s) : d p q ≤ 16*s := by
  have h := edge_distance w e
  unfold d at *
  nlinarith only [a,b,h,
    sq_nonneg (p.1-(z i).1+q.1-(z j).1),sq_nonneg (p.2-(z i).2+q.2-(z j).2),
    sq_nonneg (p.1-q.1-2*((z i).1-(z j).1)),sq_nonneg (p.2-q.2-2*((z i).2-(z j).2))]

-- Each arc spans at most α. Two anchors of adjacent sites cannot have
-- both circular separations at most kα.
structure SpanBound (t α : ℝ) (k : ℕ) : Prop where
  pos : 0 < α
  arc : 4*t ≤ 2 - 2*cos α
  cap : k*α ≤ 2*π
  gap : 16*t ≤ 2 - 2*cos (k*α)

def Arcs (z : Layout n) (s : ℝ) (l : ℕ) (u : ℕ → Fin n) (θ : ℕ → ℝ) :=
  ∀ i < l, θ i ≤ θ (i+1) ∧ ∀ a ∈ Set.Icc (θ i) (θ (i+1)), d (pt a) (z (u i)) ≤ s

variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem span_sum (bound : SpanBound t α k) (lt : s < t) (arcs : Arcs z s l u θ)
    {a b : ℕ} (ab : a ≤ b) (bl : b ≤ l) :
    θ b - θ a ≤ ((b:ℝ) - a)*α := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨ord,hit⟩ := arcs i bl
    have one : θ (i+1) < θ i + α := by
      by_contra! no
      have h : d (pt (θ i)) (pt (θ i+α)) ≤ 4*s :=
        diameter_sq (hit _ ⟨le_rfl,ord⟩) (hit _ ⟨by linarith [bound.pos],no⟩)
      rw [chord_length] at h
      linarith [bound.arc]
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

private theorem cos_bound {x y : ℝ} (cap : y ≤ 2*π) (lo : 2*π-y ≤ x) (hi : x ≤ y) :
    cos x ≤ cos y := by
  have h : 0 ≤ 2*π-y := by linarith
  by_cases p : x ≤ π
  · simpa only [cos_two_pi_sub] using cos_le_cos_of_nonneg_of_le_pi h p lo
  simpa only [cos_two_pi_sub] using cos_le_cos_of_nonneg_of_le_pi h (by linarith : 2*π-x ≤ π) (by linarith)

theorem edge_span (bound : SpanBound t α k) (lt : s < t) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j a b : ℕ} (e : edge g (u i) (u j))
    (p : d (pt (θ a)) (z (u i)) ≤ s) (q : d (pt (θ b)) (z (u j)) ≤ s)
    (ab : a ≤ b) (bl : b ≤ l) : k < b-a ∨ k < l-(b-a) := by
  by_contra! no
  have left : (b:ℝ) ≤ k + (a:ℝ) := by exact_mod_cast (show b ≤ k+a by omega)
  have right : (l:ℝ) + a ≤ (k:ℝ) + b := by exact_mod_cast (show l+a ≤ k+b by omega)
  have hi : θ b - θ a ≤ k*α := by
    linarith [span_sum bound lt arcs ab bl,mul_le_mul_of_nonneg_right left bound.pos.le]
  have lo : 2*π-k*α ≤ θ b - θ a := by
    have x := span_sum bound lt arcs (Nat.zero_le a) (ab.trans bl)
    rw [Nat.cast_zero] at x
    linarith [span_sum bound lt arcs bl le_rfl,mul_le_mul_of_nonneg_right right bound.pos.le]
  have h := anchor_distance w e p q
  have eq := chord_length (θ a) (θ b - θ a)
  rw [add_sub_cancel] at eq
  linarith [cos_bound bound.cap lo hi,bound.gap]

-- The shorter cyclic index distance d satisfies d + k + 2 ≤ l.
-- At an even antipodal split, use two initial anchors as well.
theorem diagonal_span (bound : SpanBound t α k) (lt : s < t) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j : ℕ} (ij : i < j) (jl : j < l) (e : edge g (u i) (u j))
    (size : l ≤ 2*k) : min (j-i) (l-(j-i)) + k + 2 ≤ l := by
  obtain ⟨oi,ci⟩ := arcs i (by omega)
  obtain ⟨oj,cj⟩ := arcs j jl
  have f := edge_span bound lt w arcs lap (a := i) (b := j+1) e
    (ci _ ⟨le_rfl,oi⟩) (cj _ ⟨oj,le_rfl⟩) (by omega) jl
  have r := edge_span bound lt w arcs lap (a := i+1) (b := j) e
    (ci _ ⟨oi,le_rfl⟩) (cj _ ⟨le_rfl,oj⟩) ij jl.le
  have m := edge_span bound lt w arcs lap (a := i) (b := j) e
    (ci _ ⟨le_rfl,oi⟩) (cj _ ⟨le_rfl,oj⟩) ij.le jl.le
  omega

def NoDiagonal (g : Mesh n) : Prop :=
  ∀ x ∈ g.b, ∀ y ∈ g.b, x.1 = y.1 ∨ x.2 = y.1 ∨ y.2 = x.1 ∨ ¬ edge g x.1 y.1

instance (g : Mesh n) : Decidable (NoDiagonal g) := by unfold NoDiagonal; infer_instance

theorem no_diagonal (bound : SpanBound t α k) (big : 3 ≤ k)
    (size : g.b.card ≤ k+3) (feas : FeasibleBelow t g) : NoDiagonal g := by
  obtain ⟨z,s,lt,w⟩ := feas
  obtain ⟨l,_,u,θ,close,lap,inj,edges,arcs⟩ := w.1
  have len : l ≤ k+3 := by
    apply le_trans _ size
    conv_lhs => rw [← card_range l]
    apply card_le_card_of_injOn (fun i => (u i,u (i+1)))
    · exact fun i hi => (edges _).mpr ⟨i,mem_range.mp hi,rfl⟩
    exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
  have ordered (i j : ℕ) (ij : i < j) (jl : j < l) (p : u (i+1) ≠ u j)
      (q : u (j+1) ≠ u i) (e : edge g (u i) (u j)) : False := by
    have sep : i+1 ≠ j := fun eq => p (congrArg u eq)
    have wrap : j+1 = l → i ≠ 0 := by
      intro eq hi
      exact q (by rw [eq,hi,close])
    have a : Arcs z s l u θ := arcs
    have h := diagonal_span bound lt w a lap ij jl e (by omega)
    omega
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := (edges _).mp hx
  obtain ⟨j,hj,rfl⟩ := (edges _).mp hy
  by_contra! h
  obtain ⟨ne,p,q,e⟩ := h
  rcases lt_trichotomy i j with ij|ij|ij
  · exact ordered i j ij hj p q e
  · exact ne (congrArg u ij)
  obtain ⟨x,m,a,b⟩ := e
  exact ordered j i ij hi q p ⟨x,m,b,a⟩

-- Only require the test on feasible representatives, so the stored face
-- order need not itself come from the inductive construction.
theorem PrunedSafe.restrict_test {cat : Finset (Mesh n)} {a b c : Fin n} {T : ℝ}
    (root : PrunedSafe cat T (seedTri a b c)) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (le : t ≤ T) (test : Mesh n → Prop) [DecidablePred test]
    (needed : ∀ h ∈ cat, FeasibleBelow t h → test h) :
    PrunedSafe (cat.filter test) t (seedTri a b c) := by
  apply (pruned_iff ab bc ca).mpr
  rintro g d full ⟨z,s,lt,w⟩
  obtain ⟨h,m,σ,e⟩ := pruned_complete ab bc ca root g d full ⟨z,s,lt.trans_le le,w⟩
  refine ⟨h,mem_filter.mpr ⟨m,needed h m ?_⟩,σ,e⟩
  rcases e with e|e
  · exact ⟨_,s,lt,transfer e w⟩
  exact ⟨_,s,lt,reflect_witness (transfer e w)⟩

theorem PrunedSafe.restrict_span {cat : Finset (Mesh n)} {a b c : Fin n} {T : ℝ}
    (root : PrunedSafe cat T (seedTri a b c)) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (le : t ≤ T) (bound : SpanBound t α k) (big : 3 ≤ k) :
    PrunedSafe (cat.filter fun h => k+3 < h.b.card ∨ NoDiagonal h) t (seedTri a b c) := by
  apply root.restrict_test ab bc ca le
  intro h _ w
  exact or_iff_not_imp_left.mpr fun small => no_diagonal bound big (le_of_not_gt small) w

#print axioms edge_distance
#print axioms anchor_distance
#print axioms edge_span
#print axioms diagonal_span
#print axioms no_diagonal
#print axioms PrunedSafe.restrict_test
#print axioms PrunedSafe.restrict_span
end DiskCover.Plantri
