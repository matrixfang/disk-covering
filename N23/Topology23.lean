import Minimum23
import After13
import Reduction14
import Fixed15
import Cert14_038
import Cert15_029

namespace DiskCover.Independent23
open Plantri

theorem no14 : Ban23 14 cutoff := by
  intro g d size h
  obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ := reduce14 Tree14.Cert14_038.done d size h
  unfold Tree14.terminal at e
  contradiction

theorem necessary {s : ℝ} {c : Layout 23} (cov : Covers c s) (lt : s < cutoff) :
    ∃ z θ, network z s θ := by
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans (by norm_num [cutoff]))
  have r := range23 d w lt
  have f : FeasibleBelow cutoff g := ⟨z,s,lt,w⟩
  have e : g.b.card = 15 := by
    have a : g.b.card ≠ 13 := fun eq => no13 d eq f
    have b : g.b.card ≠ 14 := fun eq => no14 d eq f
    omega
  obtain ⟨y,u,θ,L,le,seq,ar,lap,eq,m⟩ := fixed15 Tree15.Cert15_029.done d e lt w
  have h := asNetwork le seq ar lap eq m
  exact ⟨y,θ,h⟩

theorem exactReduction : ∃ r, IsLeast finiteRadii r ∧ IsLeast radii r :=
  reduceMinimum necessary

theorem optimal_iff {r : ℝ} : IsLeast radii r ↔ IsLeast finiteRadii r := by
  obtain ⟨v,h,g⟩ := exactReduction
  exact ⟨fun a => a.unique g ▸ h,fun a => a.unique h ▸ g⟩

#print axioms exactReduction
#print axioms optimal_iff
#print axioms no14
#print axioms necessary
end DiskCover.Independent23
