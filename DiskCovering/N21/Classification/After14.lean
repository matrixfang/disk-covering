import DiskCovering.N21.Classification.Goal21
namespace Cover21
set_option maxRecDepth 8192
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne Finset

-- An exclusion at a looser threshold is enough. The input witness keeps
-- its original bound when passed on to the remaining cases.
def Eliminated (n B : ℕ) (t : ℝ) :=
  ∀ {g : Mesh n}, Disk g → FeasibleBelow t g → g.b.card=B → False

theorem Eliminated.lower {n B : ℕ} {s t : ℝ} (ban : Eliminated n B t)
    (le : s ≤ t) : Eliminated n B s := by
  rintro g d ⟨z,r,lt,w⟩ h
  exact ban d ⟨z,r,lt.trans_le le,w⟩ h

theorem under_limit : solution 92 ≤ limit := by
  rw [← square]
  unfold limit
  nlinarith only [interval.2,nonneg]

theorem onlyTwo (ban : Eliminated 21 14 limit) {t : ℝ} (le : t ≤ limit)
    (imp : Improvement 21 t) :
    ∃ g : Mesh 21, Disk g ∧ FeasibleBelow t g ∧ (g.b.card=12 ∨ g.b.card=13) := by
  obtain ⟨c,s,lt,cov⟩ := imp
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [limit])))
  obtain ⟨hb,e⟩ := rimOwners w
  have b := rim_range (witness_covers d w) hb (lt.trans_le le)
  rw [e] at b
  have f : FeasibleBelow t g := ⟨z,s,lt,w⟩
  have h : g.b.card ≠ 14 := ban.lower le d f
  have a : g.b.card=12 ∨ g.b.card=13 := by omega
  exact ⟨g,d,f,a⟩

noncomputable def twoLayers := (Icc 12 13).biUnion (fun l => layer 21 l 9)

private theorem inside {l} {h : Mesh 21} (a : l=12 ∨ l=13) (m : h ∈ layer 21 l 9) :
    h ∈ twoLayers := by
  unfold twoLayers
  rw [mem_biUnion]
  exact ⟨l,mem_Icc.mpr (by omega),m⟩

attribute [local irreducible] twoLayers FixedRim.layer

theorem preserveTwo (ban : Eliminated 21 14 limit) {t : ℝ} (le : t ≤ limit) :
    ImprovementPreserved twoLayers t := by
  intro imp
  obtain ⟨g,d,f,a⟩ := onlyTwo ban le imp
  obtain ⟨z,s,lt,w⟩ := f
  obtain ⟨h,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le le,w⟩ span (by omega) (by omega)
  exact ⟨h,inside a m,eq.dominates.below ⟨z,s,lt,w⟩⟩

theorem sufficientTwo (ban : Eliminated 21 14 limit)
    (b12 : Eliminated 21 12 (solution 92)) (b13 : Eliminated 21 13 (solution 92)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate := by
  apply goal_iff.mpr
  intro imp
  obtain ⟨g,d,f,h⟩ := onlyTwo ban under_limit imp
  exact h.elim (b12 d f) (b13 d f)

#print axioms onlyTwo
#print axioms preserveTwo
#print axioms sufficientTwo
end Cover21
