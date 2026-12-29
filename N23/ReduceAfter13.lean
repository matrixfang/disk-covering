import Tree13
namespace DiskCover.Independent23
open Plantri Plantri.FixedRim TwentyOne Frontier Tree13
set_option maxHeartbeats 1600000

theorem no13_of_closed (root : Closed []) {g : Mesh 23} (d : Disk g)
    (size : g.b.card = 13) (feas : FeasibleBelow cutoff g) : False := by
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,rot⟩ :=
    generate_best d feas span23 (by omega) (by omega)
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

def Ban23 (b : ℕ) (t : ℝ) := ∀ {g : Mesh 23}, Disk g → g.b.card = b → FeasibleBelow t g → False

theorem onlyTwo_of_ban (no13 : Ban23 13 cutoff) {t : ℝ} (le : t ≤ cutoff)
    (imp : Improvement 23 t) :
    ∃ g : Mesh 23, Disk g ∧ g.v = Finset.univ ∧ (g.b.card = 14 ∨ g.b.card = 15) ∧ FeasibleBelow t g := by
  obtain ⟨c,s,lt,cov⟩ := imp
  obtain ⟨g,z,d,full,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [cutoff])))
  have b := range23 d w (lt.trans_le le)
  have ex : g.b.card ≠ 13 := fun e => no13 d e ⟨z,s,lt.trans_le le,w⟩
  exact ⟨g,d,full,by omega,z,s,lt,w⟩

#print axioms no13_of_closed
#print axioms onlyTwo_of_ban
end DiskCover.Independent23
