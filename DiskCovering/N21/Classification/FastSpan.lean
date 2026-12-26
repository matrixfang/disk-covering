import DiskCovering.N21.Classification.FastBudget
import DiskCovering.N21.Classification.Hops21
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {i j v : Fin n} {L : List (Face n)}
variable {σ : Equiv.Perm (Fin n)} {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

def touch (x : Face n) (i : Fin n) := i == x.1 || i == x.2.1 || i == x.2.2

def linkAt (L : List (Face n)) (t : ℕ) (i j : Fin n) :=
  match L[t]? with
  | some x => touch x i && touch x j
  | none => false

theorem edge_at {t : ℕ} (ok : ∀ f ∈ L.toFinset, seen g σ f)
    (h : linkAt L t i j) : edge g (σ i) (σ j) := by
  unfold linkAt at h
  cases e : L[t]? with
  | none => simp [e] at h
  | some x =>
    obtain ⟨y,m,c⟩ := passes (ok _ (List.mem_toFinset.mpr (List.mem_of_getElem? e)))
    simp [e,touch,or_assoc] at h
    exact ⟨y,m,by simpa using c _ h.1,by simpa using c _ h.2⟩

theorem fixed_owner (seq : Aligned R u) (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2)
    (hi : i.val < 14) : σ i = u i.val := by
  obtain ⟨a,e,m,h⟩ := seq i.val hi
  have q : e.1=i := h.trans (Fin.ext a)
  exact (congrArg σ q.symm).trans ((rim e m).1.trans h)

def far (L : List (Face n)) (i j v : Fin n) (a b : ℕ) :=
  decide (i.val < j.val ∧ j.val < 14 ∧ 4 < min (j.val-i.val) (14-(j.val-i.val))) &&
    linkAt L a i v && linkAt L b v j

theorem far_ok {a b} (seq : Aligned R u) (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) (h : far L i j v a b) :
    ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  simp only [far,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ij,jl,d⟩,x⟩,y⟩ := h
  have p := edge_at ok x
  have q := edge_at ok y
  rw [fixed_owner seq rim (ij.trans jl)] at p
  rw [fixed_owner seq rim jl] at q
  have := shared lt w arcs lap ij jl p q (by decide)
  omega

#print axioms far_ok
#print axioms edge_at
end DiskCover.Frontier
