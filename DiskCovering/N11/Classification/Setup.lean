import DiskCovering.N11.Upper.RationalBound
import DiskCovering.Geometry.Rim.NineTen
import DiskCovering.Combinatorics.FaceClosure
import DiskCovering.Geometry.Rim.AngleCycles
namespace DiskCover.Plantri.FixedRim.Eleven
open Finset Real
noncomputable section
def limit : ℝ := (19/50:ℝ)^2
def angle := arccos (889/1250)

theorem span : SpanBound limit angle 5 := by
  unfold angle
  apply five_span <;> norm_num [limit]

theorem capacity : 8*angle < 2*π := by
  have u : cos (π/4) < 889/1250 := by
    rw [cos_pi_div_four]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have e := arccos_lt_arccos (neg_one_le_cos _) u (by norm_num)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at e
  unfold angle
  linarith

def family (b : ℕ) := compact (cycle 11 b) (permitted 11 b 5) (fun _ => true) (20-b)
def both := family 9 ∪ family 10

theorem fixed {c : Layout 11} {s : ℝ} (cov : Covers c s) (lt : s < limit) :
    ∃ g ∈ both, ∃ z, Witness g z s := by
  obtain ⟨g,y,d,_,w⟩ := same_radius cov (lt.trans (by norm_num [limit]))
  have v : FeasibleBelow limit g := ⟨y,s,lt,w⟩
  obtain ⟨a,b⟩ := rim_bounds (m:=8) d (by norm_num [limit]) span.pos
    (by norm_num; exact capacity.le) span.arc v
  obtain ⟨h,m,σ,_,_,_,_,e,_⟩ := generate_ordered d v span (by omega) b.le
  obtain ⟨k,hk,dom⟩ := compact_hit (fuel:=20-g.b.card) (keep:=fun _ => true)
    d e m (by omega) (fun _ _ => rfl)
  have mem : k ∈ family g.b.card := hk
  refine ⟨k,?_,?_⟩
  · rcases (show g.b.card=9 ∨ g.b.card=10 by omega) with p|p
    · rw [p] at mem; exact mem_union_left _ mem
    rw [p] at mem; exact mem_union_right _ mem
  obtain ⟨z,u,le,hz⟩ := dom y s w
  obtain ⟨⟨l,m,v,t,p,q,r,h,i⟩,faces⟩ := hz
  refine ⟨z,⟨l,m,v,t,p,q,r,h,fun j hj => ⟨(i j hj).1,fun x hx => ((i j hj).2 x hx).trans le⟩⟩,?_⟩
  intro x hx
  obtain ⟨p,hp,f,g,k⟩ := faces x hx
  exact ⟨p,hp,f.trans le,g.trans le,k.trans le⟩

open DiskCover.Eleven in
theorem optimum_witness {c : Layout 11} {s : ℝ} (cov : Covers c s)
    (best : ∀ y : Layout 11, ∀ t, Covers y t → s ≤ t) :
    ∃ g ∈ both, ∃ z, Witness g z s := by
  apply fixed cov
  refine lt_of_le_of_lt (best _ _ upper) ?_
  norm_num [limit,bound]

theorem preserves : ImprovementPreserved both limit := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,h,z,w⟩ := fixed cov lt
  exact ⟨g,h,z,s,lt,w⟩
#print axioms fixed
#print axioms optimum_witness
#print axioms preserves
end
end DiskCover.Plantri.FixedRim.Eleven
