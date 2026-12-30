import Orbit24
import Core13Part0
import Core13Part1
import Core13Part2
import Core13Part3
import Core13Part4
import Core13Part5
import Core13Part6
import Core13Part7
import Core13Part8
import Core13Part9
import Core13Part10
import Core13Part11
import Core13Part12
import Core13Part13
import Core13Part14
import Core13Part15
import Core13Part16
import Core13Part17
namespace DiskCover.TwentyFour
open Plantri Plantri.FixedRim TwentyOne Real Project24B13
noncomputable def book (l : ℕ) : List Pattern := match l with
  | 13 => Core13Part0.patterns ++ Core13Part1.patterns ++ Core13Part2.patterns ++ Core13Part3.patterns ++ Core13Part4.patterns ++ Core13Part5.patterns ++ Core13Part6.patterns ++ Core13Part7.patterns ++ Core13Part8.patterns ++ Core13Part9.patterns ++ Core13Part10.patterns ++ Core13Part11.patterns ++ Core13Part12.patterns ++ Core13Part13.patterns ++ Core13Part14.patterns ++ Core13Part15.patterns ++ Core13Part16.patterns ++ Core13Part17.patterns
  | _ => []

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem book_ok (l : ℕ) : ∀ F ∈ book l, forbids l F := by
  unfold book
  split
  · intro F m
    simp only [List.mem_append] at m
    rcases m with (((((((((((((((((m|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)|m)
    · exact excludeAll Core13Part0.verified F m
    · exact excludeAll Core13Part1.verified F m
    · exact excludeAll Core13Part2.verified F m
    · exact excludeAll Core13Part3.verified F m
    · exact excludeAll Core13Part4.verified F m
    · exact excludeAll Core13Part5.verified F m
    · exact excludeAll Core13Part6.verified F m
    · exact excludeAll Core13Part7.verified F m
    · exact excludeAll Core13Part8.verified F m
    · exact excludeAll Core13Part9.verified F m
    · exact excludeAll Core13Part10.verified F m
    · exact excludeAll Core13Part11.verified F m
    · exact excludeAll Core13Part12.verified F m
    · exact excludeAll Core13Part13.verified F m
    · exact excludeAll Core13Part14.verified F m
    · exact excludeAll Core13Part15.verified F m
    · exact excludeAll Core13Part16.verified F m
    · exact excludeAll Core13Part17.verified F m
  · simp
#print axioms book_ok

def avoids (l : ℕ) (g : Mesh 24) (u : ℕ → Fin 24) :=
  ∀ F ∈ book l, ∀ j < l, ∀ rev : Bool, ∀ f : ℕ → Fin 24,
    (∀ i < l, f i = u (index24 l j rev i)) → ¬ Occurs g f F

end DiskCover.TwentyFour
