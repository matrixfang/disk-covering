import DiskCovering.Reduction.UniqueSides
import DiskCovering.N21.Classification.Debt21

namespace DiskCover.TwentyTwo
open Plantri Plantri.FixedRim TwentyOne Finset
set_option maxHeartbeats 1200000
variable {n : ℕ} {g : Mesh n}

/-- Cancellation on the abstract disk. The boundary terms may have corrections. -/
theorem flux (disk : Disk g) (F : Pair n → ℝ)
    (neg : ∀ i j, (i,j) ∉ g.b → (j,i) ∉ g.b → F (i,j) = - F (j,i)) :
    ∑ x ∈ g.f, (F (x.1,x.2.1)+F (x.2.1,x.2.2)+F (x.2.2,x.1)) =
    ∑ e ∈ g.b, F e := by
  let E := g.f.biUnion sides
  have mem (i j : Fin n) : (i,j) ∈ E ↔ has g i j := by
    simp only [E,mem_biUnion,sides_mem,has]
  have sub : g.b ⊆ E := fun ⟨i,j⟩ m => (mem i j).mpr (((good disk).2 i j m).1)
  have dis : (↑g.f : Set (Face n)).PairwiseDisjoint sides := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun e a b => ne
      (unique_sides disk x hx y hy e (sides_mem.mp a) (sides_mem.mp b))
  have rev (e : Pair n) (m : e ∈ E \ g.b) : e.swap ∈ E \ g.b := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    have h := (mem e.1 e.2).mp a
    exact mem_sdiff.mpr ⟨(mem _ _).mpr ((paired disk _ _ h).resolve_left b),
      fun p => ((good disk).2 _ _ p).2 h⟩
  have zero : ∑ e ∈ E \ g.b, F e = -(∑ e ∈ E \ g.b, F e) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun e _ => e.swap) rev ?_ ?_ ?_
    · intro e _ f _ eq
      simpa using congrArg Prod.swap eq
    · exact fun e m => ⟨_,rev e m,Prod.swap_swap e⟩
    exact fun e m => neg _ _ (mem_sdiff.mp m).2 (mem_sdiff.mp (rev e m)).2
  have eq : ∑ e ∈ E, F e = ∑ e ∈ g.b, F e := by
    linarith only [zero,sum_sdiff sub (f:=F)]
  unfold E at eq
  rw [sum_biUnion dis] at eq
  refine Eq.trans (sum_congr rfl ?_) eq
  rintro ⟨i,j,k⟩ m
  have a : i ≠ j := by rintro rfl; exact (good disk).1 _ ⟨_,m,Or.inl rfl⟩
  have b : j ≠ k := by rintro rfl; exact (good disk).1 _ ⟨_,m,Or.inr (Or.inl rfl)⟩
  have c : k ≠ i := by rintro rfl; exact (good disk).1 _ ⟨_,m,Or.inr (Or.inr rfl)⟩
  simp [sides,a,b,c,Ne.symm c,add_assoc]

end DiskCover.TwentyTwo
