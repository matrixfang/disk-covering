import DiskCovering.N21.Classification.Goal21
import DiskCovering.N21.Classification.Six21
namespace Cover21
set_option maxRecDepth 8192
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne Finset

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

end Cover21
