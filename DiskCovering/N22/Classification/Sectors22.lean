import DiskCovering.N22.Classification.RimData22

namespace DiskCover.TwentyTwo.Polar
open Real Finset
noncomputable section
set_option maxHeartbeats 1200000

namespace Sweep
variable {S : Finset Label} {φ : Label → ℝ} (A : Sweep S φ)

def left (i : Fin 6) := A.a i
def right (i : Fin 6) := A.a (i.val+1)
def gap (i : Fin 6) := A.right i - A.left i
def inside (i : Fin 6) (j : Label) := A.left i < φ j ∧ φ j < A.right i

def used (B : Finset Label) (i : Fin 6) :=
  B.filter (fun j => A.left i < φ j ∧ φ j < A.right i)

theorem used_iff {B : Finset Label} {i : Fin 6} {j : Label} :
    j ∈ A.used B i ↔ j ∈ B ∧ A.inside i j := mem_filter

theorem unique {i k : Fin 6} {j : Label} (a : A.inside i j) (b : A.inside k j) : i = k := by
  unfold inside left right at *
  rcases lt_trichotomy i.val k.val with h|h|h
  · linarith [A.mono _ _ h (by omega)]
  · exact Fin.ext h
  · linarith [A.mono _ _ h (by omega)]

theorem disj (B : Finset Label) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin 6))) (A.used B) := by
  intro i _ k _ ne
  apply Finset.disjoint_left.mpr
  intro j m n
  exact ne (A.unique (A.used_iff.mp m).2 (A.used_iff.mp n).2)

theorem length (i : Fin 6) : A.left i ≤ A.right i ∧ A.gap i ≤ 2*π := by
  unfold gap left right
  exact ⟨A.mono _ _ (Nat.le_succ _) (by omega),by
    linarith [A.lap,A.mono 0 i.val (by omega) (by omega),A.mono (i.val+1) 6 (by omega) le_rfl]⟩

theorem bounds (i : Fin 6) (j : Label) :
    A.right i-2*π ≤ φ j ∧ φ j ≤ A.left i+2*π := by
  unfold left right
  constructor <;> linarith [A.all j,A.lap,A.mono 0 i.val (by omega) (by omega),
    A.mono (i.val+1) 6 (by omega) le_rfl]

theorem sumGap : ∑ i, A.gap i = 2*π := by
  change ∑ i : Fin 6, (A.a (i.val+1)-A.a i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => A.a (i+1)-A.a i),sum_range_sub,A.lap]
  ring

theorem cost (B : Finset Label) (loss : Label → ℝ) (p : ∀ j ∈ B, 0 ≤ loss j) :
    ∑ i, ∑ j ∈ A.used B i, loss j ≤ ∑ j ∈ B, loss j := by
  rw [← sum_biUnion (A.disj B)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j hj _ => p j hj)
  intro j m
  obtain ⟨i,_,h⟩ := mem_biUnion.mp m
  exact (A.used_iff.mp h).1

theorem outsideHit {t d x r : ℝ} {j : Label} {i : Fin 6}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (h : Hit t d (x-φ j)) (m : j ∈ S)
    (l : A.left i+r ≤ x) (u : x ≤ A.right i-r) (p : 0 ≤ r) : Hit t d r :=
  widen ht hd h (outside l u (A.bounds i j).1 (A.bounds i j).2 p
    (A.empty _ i.isLt j m))

theorem arcCharge {R : ℝ} (D : Data R) (i : Fin 6) (t r : ℝ)
    (hr : π/8 ≤ r) (ht : 0 ≤ t)
    (outer : ∀ j ∈ D.B, 2.948 ≤ D.r j)
    (cover : ∀ x, ∃ j, Hit t (D.r j) (x-φ j))
    (excl : ∀ j, j ∉ D.B → j ∉ S → ∀ y, ¬ Hit t (D.r j) y)
    (block : ∀ d, 0 ≤ d → ¬ Hit t d r)
    (fee : Label → ℝ) (pos : ∀ j ∈ D.B, 0 ≤ fee j)
    (price : ∀ j ∈ D.B, ∀ x, x ≤ π → Hit t (D.r j) x → x ≤ fee j) :
    A.gap i - 2*r ≤ 2 * ∑ j ∈ A.used D.B i, fee j := by
  have a := intervals (A.used D.B i) φ fee (fun j m => pos j (A.used_iff.mp m).1)
    (A.left i+r) (A.right i-r) (by
      intro x l u
      obtain ⟨j,hj⟩ := cover x
      have m : j ∈ D.B := by
        by_contra out
        by_cases e : j ∈ S
        · exact block _ (D.pos j) (A.outsideHit ht (D.pos j) hj e l.le u.le (by linarith [pi_pos]))
        exact excl j out e _ hj
      obtain ⟨a,b,c⟩ := tight (a:=A.left i) (b:=A.right i) (by linarith) (by linarith)
        (A.bounds i j).1 (A.bounds i j).2 (outerClose ht (outer j m) hj)
      exact ⟨j,A.used_iff.mpr ⟨m,a,b⟩,price j m _ (by linarith [pi_pos])
        (by simpa only [Hit,cos_abs] using hj)⟩)
  unfold gap
  linarith

end Sweep
end
end DiskCover.TwentyTwo.Polar
