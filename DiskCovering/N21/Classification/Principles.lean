import DiskCovering.N21.Classification.SubdiskTransfer
import DiskCovering.Reduction.Improvement

namespace DiskCover.Sieve
open Finset Plantri
variable {α β ι : Type} {n m k : ℕ}

-- Every rejection rules out the same extension predicate, not just one representative.
theorem joint {D : List α} {feasible : α → Prop} {P : Prop}
    (necessary : P → ∃ x ∈ D, feasible x)
    (rules : List (α → Bool))
    (safe : ∀ r ∈ rules, ∀ x ∈ D, r x → ¬ feasible x) :
    P → ∃ x ∈ D.filter (fun x => !(rules.any (· x))), feasible x := by
  intro p
  obtain ⟨x,h,q⟩ := necessary p
  refine ⟨x,List.mem_filter.mpr ⟨h,?_⟩,q⟩
  simp only [Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  rintro ⟨r,a,b⟩
  exact safe r a x h b q

theorem force {D : List α} {f : α → Prop} {a : α} {P : Prop}
    (next : P → ∃ x ∈ D, f x) (unique : D = [a]) : P → f a := by
  simpa [unique] using next

-- A pair must be realized simultaneously by a common extension.
theorem pair_support {D : List α} {E : List β} {p : ι → Prop}
    (left : ι → α) (right : ι → β) (compatible : α → β → Bool)
    (both : ∀ w, p w → left w ∈ D ∧ right w ∈ E ∧ compatible (left w) (right w))
    (w : ι) (h : p w) :
    left w ∈ D.filter (fun x => E.any (compatible x)) := by
  obtain ⟨a,b,c⟩ := both w h
  exact List.mem_filter.mpr ⟨a,List.any_eq_true.mpr ⟨_,b,c⟩⟩

theorem transferCore {a b : ℝ} {weak : ℝ → α → Prop} {strong : ℝ → β → Prop}
    (project : β → α) (le : b ≤ a)
    (preserve : ∀ y, strong b y → weak b (project y))
    (mono : ∀ x, weak b x → b ≤ a → weak a x)
    (ban : ∀ x, ¬ weak a x) (y : β) : ¬ strong b y :=
  fun hy => ban _ (mono _ (preserve y hy) le)

theorem replaceInterface {cat dst : Finset (Mesh n)} {t : ℝ}
    (prior : ImprovementPreserved cat t) (port : Mesh n → α)
    (replace : ∀ g ∈ cat, FeasibleBelow t g →
      ∃ h ∈ dst, port h = port g ∧ FeasibleBelow t h) :
    ImprovementPreserved dst t := by
  intro u
  obtain ⟨g,m,p⟩ := prior u
  obtain ⟨h,r,_,q⟩ := replace g m p
  exact ⟨h,r,q⟩

-- Nonnegative integral multiplicities, with arbitrary real resource bounds.
theorem dual (rows : Finset ι) (weight : ι → ℕ) (lhs rhs : ι → ℝ)
    (gap : ∑ i ∈ rows, (weight i : ℝ) * rhs i < ∑ i ∈ rows, (weight i : ℝ) * lhs i)
    (ok : ∀ i ∈ rows, lhs i ≤ rhs i) : False :=
  gap.not_ge (sum_le_sum fun i h => mul_le_mul_of_nonneg_left (ok i h) (by positivity))

def shortage (a b overlap n : ℕ) := decide (n+overlap < a+b)
theorem resource {S T : Finset (Fin n)} {a b : ℕ} (sa : a ≤ S.card) (tb : b ≤ T.card)
    (ov : (S ∩ T).card ≤ k) (chk : shortage a b k n) : False := by
  have h := card_union_add_card_inter S T
  have h' : (S ∪ T).card ≤ n := by simpa using card_le_univ (S ∪ T)
  simp [shortage] at chk
  omega

theorem twoDisks {s L R r u : ℝ} {z : Layout n} {a b : P}
    {S T : Finset (Fin n)} {j : ℕ} (left : RadiusBound m L) (right : RadiusBound j R)
    (pr : 0 < r) (pu : 0 < u) (sl : s < r^2*L^2) (sr : s < u^2*R^2)
    (covS : ∀ p, d p a ≤ r^2 → ∃ i ∈ S, d p (z i) ≤ s)
    (covT : ∀ p, d p b ≤ u^2 → ∃ i ∈ T, d p (z i) ≤ s)
    (ov : (S ∩ T).card ≤ k) (chk : shortage (m+1) (j+1) k n) : False :=
  resource (subdisk_transfer left pr sl S covS) (subdisk_transfer right pu sr T covT) ov chk
#print axioms joint
#print axioms pair_support
#print axioms replaceInterface
#print axioms dual
#print axioms twoDisks
end DiskCover.Sieve
