import DiskCovering.N22.Classification.Labels14
import DiskCovering.N22.Direct22

namespace DiskCover.TwentyTwo.Direct
open Real Plantri Annulus Annulus.Band Annulus.Band.Ring
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

theorem geometric14 : Recognize14 := by
  intro g c s disk w le b
  obtain ⟨A⟩ := bandExists disk w (le.trans_lt candCutStrict) b
  obtain ⟨T⟩ := A.ringExists
  obtain ⟨θ,a,l⟩ := T.moveArcs
  refine ⟨T.perm,seq,θ,?_,a,l,?_⟩
  · intro i hi
    exact Nat.mod_eq_of_lt (by omega)
  have mixed (i : I) : cyclic g (T.v (2*i.val)) (T.q (i+1)) (T.q i) := by
    rw [T.evenOwner]
    exact (T.face i).face
  intro f m
  suffices cyclic g (T.perm f.1) (T.perm f.2.1) (T.perm f.2.2) from by
    have h := Annulus.near w this
    exact h
  simp only [pattern,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (T.fromEven 0)
  · exact (T.fromOdd 0)
  · exact (T.fromEven 1)
  · exact (T.fromOdd 1)
  · exact (T.fromEven 2)
  · exact (T.fromOdd 2)
  · exact (T.fromEven 3)
  · exact (T.fromOdd 3)
  · exact (T.fromEven 4)
  · exact (T.fromOdd 4)
  · exact (T.fromEven 5)
  · exact (T.fromOdd 5)
  · exact (T.fromEven 6)
  · exact (T.fromOdd 6)
  · exact (mixed 0)
  · exact (mixed 6)
  · exact (mixed 5)
  · exact (mixed 4)
  · exact (mixed 3)
  · exact (mixed 2)
  · exact (mixed 1)
  · exact (rot (T.fan 1))
  · exact (rot (T.fan 2))
  · exact (rot (T.fan 3))
  · exact (rot (T.fan 4))
  · exact (rot (rot (T.fan 0)))
  · exact (rot (rot (T.fan 6)))
  · exact (rot (rot (T.fan 5)))

end DiskCover.TwentyTwo.Direct
