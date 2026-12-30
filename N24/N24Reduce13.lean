import N24Tree13
namespace DiskCover.TwentyFour
open Plantri Plantri.FixedRim TwentyOne Frontier Tree13
set_option maxHeartbeats 1600000

theorem no13_of_closed (root : Closed []) {g : Mesh 24} (d : Disk g)
    (size : g.b.card = 13) (feas : FeasibleBelow cutoff g) : False := by
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,rot⟩ :=
    generate_best d feas Project24B13.tightSpan (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap rot
  have a : Arcs (y ∘ σ.symm) r 13 (σ ∘ u) θ := by simpa [Arcs] using arcs
  have wh := transfer iso f
  have origin : ∃ v, DiskCover.d (0,0) ((y ∘ σ.symm) v) ≤ r := by
    obtain ⟨v,hv⟩ := witness_covers d f (0,0) (by norm_num [D,sq])
    exact ⟨σ v,by simpa using hv⟩
  have safe : avoids 13 h (σ ∘ u) := by
    intro F l j hj rev v same
    exact orbit (book_ok _ F l) small wh a lap hj rev v same
  have good : Tree13.Good h (y ∘ σ.symm) r (σ ∘ u) θ :=
    ⟨surf,bd,p,Tree13.align13 seq,a,lap,wh,small,origin,rot _ (by exact fun _ v => v),safe⟩
  exact root good ⟨Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩


#print axioms no13_of_closed
end DiskCover.TwentyFour
