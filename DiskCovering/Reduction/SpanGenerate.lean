import DiskCovering.Reduction.PrunedSpan
import DiskCovering.Reduction.FixedRim
import DiskCovering.Reduction.Improvement

namespace DiskCover.Plantri.FixedRim
open Finset Real
variable {n k m : ℕ} {α t : ℝ}

def permitted (n l k : ℕ) (i j : Fin n) := decide (
  l ≤ i.val ∨ l ≤ j.val ∨
  ((j,i) ∉ cycle n l ∧
    (let h := max i.val j.val - min i.val j.val
     min h (l-h) + k + 2 ≤ l)))

def layer (n l k : ℕ) := generate (cycle n l) (permitted n l k)

theorem generate_ordered {g : Mesh n} (d : Disk g) (w : FeasibleBelow t g)
    (bound : SpanBound t α k) (size : g.b.card ≤ 2*k) (hn : g.b.card ≤ n) :
    ∃ h ∈ layer n g.b.card k, ∃ (σ : Equiv.Perm (Fin n)) (u : ℕ → Fin n)
        (θ : ℕ → ℝ) (z : Layout n) (s : ℝ), Relabel g h σ ∧
        (∀ i, i < g.b.card → (σ (u i)).val = i) ∧ s < t ∧ Witness g z s ∧
        Arcs z s g.b.card u θ ∧ θ g.b.card = θ 0 + 2*π := by
  obtain ⟨z,s,lt,w⟩ := w
  obtain ⟨l,_,u,θ,close,lap,inj,edges,arcs⟩ := w.1
  have card : l = g.b.card := by
    rw [← card_range l]
    apply card_bij (fun i _ => (u i,u (i+1)))
    · exact fun i h => (edges _).mpr ⟨i,mem_range.mp h,rfl⟩
    · exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
    intro x m
    obtain ⟨i,h,rfl⟩ := (edges _).mp m
    exact ⟨i,mem_range.mpr h,rfl⟩
  rw [← card] at size hn ⊢
  obtain ⟨σ,seq,b⟩ := normalize hn close inj edges
  have ok : ∀ i j, has g i j → permitted n l k (σ i) (σ j) = true := by
    intro i j h
    rw [permitted,decide_eq_true_eq]
    by_cases x : l ≤ (σ i).val
    · exact .inl x
    by_cases y : l ≤ (σ j).val
    · exact .inr (.inl y)
    refine .inr (.inr ⟨fun p => ((good d).2 j i ((b j i).mp p)).2 h,?_⟩)
    have neq : (σ i).val ≠ (σ j).val := by
      intro e
      obtain rfl := σ.injective (Fin.ext e)
      exact (good d).1 _ h
    have p : u (σ i).val = i := σ.injective (Fin.ext (seq _ (by omega)))
    have q : u (σ j).val = j := σ.injective (Fin.ext (seq _ (by omega)))
    have a : Arcs z s l u θ := arcs
    rcases lt_or_gt_of_ne neq with r|r
    · simp only [max_eq_right r.le,min_eq_left r.le]
      exact diagonal_span bound lt w a lap r (by omega) (by rw [p,q]; exact (linked h).1) size
    simp only [max_eq_left r.le,min_eq_right r.le]
    exact diagonal_span bound lt w a lap r (by omega) (by rw [p,q]; exact (linked h).2) size
  obtain ⟨h,m,e⟩ := generated d σ b ok
  exact ⟨h,m,σ,u,θ,z,s,e,seq,lt,w,arcs,lap⟩

theorem generate_span {g : Mesh n} (d : Disk g) (w : FeasibleBelow t g)
    (bound : SpanBound t α k) (size : g.b.card ≤ 2*k) (hn : g.b.card ≤ n) :
    ∃ h ∈ layer n g.b.card k, Same g h := by
  obtain ⟨h,m,σ,_,_,_,_,e,_⟩ := generate_ordered d w bound size hn
  exact ⟨h,m,σ,.inl e⟩

theorem layers_complete (bound : SpanBound t α k) (le : t ≤ 1/4)
    (total : (m : ℝ)*α ≤ 2*π) (size : n ≤ 2*k+1)
    {cat : Finset (Mesh n)} (inside : ∀ l, m < l → l < n → layer n l k ⊆ cat) :
    CompleteBelow cat t := by
  intro g d _ w
  obtain ⟨a,b⟩ := rim_bounds d le bound.pos total bound.arc w
  obtain ⟨h,u,e⟩ := generate_span d w bound (by omega) b.le
  exact ⟨h,inside _ a b u,e⟩

end DiskCover.Plantri.FixedRim
namespace DiskCover.Plantri

-- A path of m edges costs at most 2mr.
inductive Walk {n : ℕ} (g : Mesh n) : ℕ → Fin n → Fin n → Prop
  | nil (i) : Walk g 0 i i
  | cons {i j a l} : edge g i j → Walk g l j a → Walk g (l+1) i a

theorem walk_distance {n m : ℕ} {g : Mesh n} {i j : Fin n} {z : Layout n} {s : ℝ}
    (w : Witness g z s) (path : Walk g m i j) :
    d (z i) (z j) ≤ 4*(m:ℝ)^2*s := by
  induction path with
  | nil => simp [d]
  | @cons i j a l e _ ih =>
    have h := edge_distance w e
    unfold d at h ih ⊢
    rw [Nat.cast_succ]
    by_cases hl : l = 0
    · subst l
      norm_num at ih ⊢
      have x : (z j).1 = (z a).1 := by nlinarith [sq_nonneg ((z j).2-(z a).2)]
      have y : (z j).2 = (z a).2 := by nlinarith [sq_nonneg ((z j).1-(z a).1)]
      rwa [← x,← y]
    have p : (0:ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl
    apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (l:ℝ)*(l+1) by positivity),
      mul_le_mul_of_nonneg_left ih (show 0 ≤ (l:ℝ)+1 by positivity),
      sq_nonneg (l*((z i).1-(z j).1)-((z j).1-(z a).1)),
      sq_nonneg (l*((z i).2-(z j).2)-((z j).2-(z a).2))]

#print axioms FixedRim.generate_span
#print axioms FixedRim.layers_complete
#print axioms walk_distance
end DiskCover.Plantri
