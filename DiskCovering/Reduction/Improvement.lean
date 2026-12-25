import DiskCovering.Reduction.PrunedSafe

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {g h k : Mesh n} {t : ℝ} {cat : Finset (Mesh n)}

def ImprovementPreserved (cat : Finset (Mesh n)) (t : ℝ) : Prop :=
  Improvement n t → ∃ g ∈ cat, FeasibleBelow t g

theorem ImprovementPreserved.exclude (ok : ImprovementPreserved cat t)
    (out : ∀ g ∈ cat, ¬ FeasibleBelow t g) : ¬ Improvement n t := by
  intro better
  obtain ⟨g,m,p⟩ := ok better
  exact out g m p

theorem CompleteBelow.preserves (ok : CompleteBelow cat t) (le : t ≤ 1) :
    ImprovementPreserved cat t := by
  rintro ⟨z,s,lt,cov⟩
  obtain ⟨g,y,d,full,w⟩ := same_radius cov (lt.trans_le le)
  obtain ⟨h,m,σ,e|e⟩ := ok g d full ⟨y,s,lt,w⟩
  · exact ⟨h,m,_,s,lt,transfer e w⟩
  exact ⟨h,m,_,s,lt,reflect_witness (transfer e w)⟩

theorem PrunedSafe.preserves {a b c : Fin n} (ok : PrunedSafe cat t (seedTri a b c))
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (le : t ≤ 1) :
    ImprovementPreserved cat t :=
  pruned_target ab bc ca ok le

-- The first argument replaces the second. The radius is squared.
def Dominates (h g : Mesh n) : Prop :=
  ∀ (z : Layout n) (s : ℝ), Witness g z s →
    ∃ (y : Layout n) (u : ℝ), u ≤ s ∧ Witness h y u

def DominatesBelow (t : ℝ) (h g : Mesh n) : Prop :=
  FeasibleBelow t g → FeasibleBelow t h

theorem Dominates.trans (a : Dominates k h) (b : Dominates h g) : Dominates k g := by
  intro z s w
  obtain ⟨y,u,p,q⟩ := b z s w
  obtain ⟨x,v,r,o⟩ := a y u q
  exact ⟨x,v,r.trans p,o⟩

theorem Dominates.below (p : Dominates h g) : DominatesBelow t h g := by
  rintro ⟨z,s,lt,w⟩
  obtain ⟨y,u,le,q⟩ := p z s w
  exact ⟨y,u,le.trans_lt lt,q⟩

theorem Same.dominates (p : Same g h) : Dominates h g := by
  intro z s w
  obtain ⟨σ,e|e⟩ := p
  · exact ⟨_,s,le_rfl,transfer e w⟩
  exact ⟨_,s,le_rfl,reflect_witness (transfer e w)⟩

-- Any executable test may be used, provided each successful comparison
-- preserves the existential predicate. Equal ranks never discard one another.
namespace Reduction
variable {A : Type} {P : A → Prop}

structure Rule (A : Type) where
  rank : A → ℕ
  beats : A → A → Bool

def Sound (r : Rule A) (P : A → Prop) : Prop :=
  ∀ h g, r.beats h g = true → P g → P h

def trim (r : Rule A) (S : Finset A) : Finset A :=
  S.filter fun g => ¬ ∃ h ∈ S, r.rank h < r.rank g ∧ r.beats h g = true

theorem subset (r : Rule A) (S : Finset A) : trim r S ⊆ S := filter_subset _ _

theorem retain {r : Rule A} (safe : Sound r P) {S : Finset A}
    (found : ∃ g ∈ S, P g) : ∃ h ∈ trim r S, P h := by
  classical
  obtain ⟨g,m,w⟩ := found
  obtain ⟨h,p,minimal⟩ := exists_min_image (S.filter P) r.rank ⟨g,mem_filter.mpr ⟨m,w⟩⟩
  obtain ⟨u,v⟩ := mem_filter.mp p
  refine ⟨h,mem_filter.mpr ⟨u,?_⟩,v⟩
  rintro ⟨k,a,b,c⟩
  exact b.not_ge (minimal k (mem_filter.mpr ⟨a,safe k h c v⟩))

def skip (A : Type) : Rule A := ⟨fun _ => 0,fun _ _ => false⟩
theorem skip_sound : Sound (skip A) P := by simp [Sound,skip]

def merge (rank : A → ℕ) (r q : Rule A) : Rule A :=
  ⟨rank,fun h g => r.beats h g || q.beats h g⟩

theorem merge_sound {r q : Rule A} (rank : A → ℕ) (a : Sound r P) (b : Sound q P) :
    Sound (merge rank r q) P := by
  intro h g e
  rcases Bool.or_eq_true_iff.mp e with u|v
  · exact a h g u
  exact b h g v

def dedup (rank : Mesh n → ℕ) : Rule (Mesh n) := ⟨rank,fun h g => decide (Same g h)⟩

theorem dedup_sound (rank : Mesh n → ℕ) : Sound (dedup rank) (FeasibleBelow t) :=
  fun _ _ e => (Same.dominates (of_decide_eq_true e)).below

end Reduction

theorem ImprovementPreserved.trim {r : Reduction.Rule (Mesh n)}
    (ok : ImprovementPreserved cat t) (safe : Reduction.Sound r (FeasibleBelow t)) :
    ImprovementPreserved (Reduction.trim r cat) t :=
  fun better => Reduction.retain safe (ok better)

-- Witness is monotone when face obligations are removed on the same rim.
-- Both representatives must already be present in the current catalogue.
theorem Dominates.of_subset (b : h.b = g.b) (f : h.f ⊆ g.f) : Dominates h g := by
  rintro z s ⟨rim,meets⟩
  refine ⟨z,s,le_rfl,?_,fun x m => meets x (f m)⟩
  simpa only [boundary,b] using rim

def Reduction.weaker (n : ℕ) : Reduction.Rule (Mesh n) :=
  ⟨fun g => g.f.card,fun h g => decide (h.b = g.b ∧ h.f ⊆ g.f)⟩

theorem Reduction.weaker_sound : Reduction.Sound (Reduction.weaker n) (FeasibleBelow t) := by
  intro h g e
  obtain ⟨b,f⟩ := (of_decide_eq_true e : h.b = g.b ∧ h.f ⊆ g.f)
  exact (Dominates.of_subset b f).below

#print axioms ImprovementPreserved.exclude
#print axioms CompleteBelow.preserves
#print axioms PrunedSafe.preserves
#print axioms Same.dominates
#print axioms Reduction.retain
#print axioms Reduction.dedup_sound
#print axioms Reduction.weaker_sound
#print axioms ImprovementPreserved.trim
end DiskCover.Plantri
