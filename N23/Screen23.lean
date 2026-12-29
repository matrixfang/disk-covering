import Orbit23
import Core13Part0
import Core13Part1
import Core13Part2
import Core13Part3
import Core13Part4
import Core13Part5
import Core13Part6
import Core13Part7
import Core13Part8
import Rim14Part0
import Rim15Part0
import Rim15Part1
import Rim15Part2
import Rim15Part3
import Rim15Part4
import Rim15Part5
import Rim15Part6
namespace DiskCover.Independent23
open Plantri Plantri.FixedRim TwentyOne Real Project23B13
noncomputable def book (l : ℕ) : List Pattern := match l with
  | 13 => Project23B13.Core13Part0.patterns ++ Project23B13.Core13Part1.patterns ++ Project23B13.Core13Part2.patterns ++ Project23B13.Core13Part3.patterns ++ Project23B13.Core13Part4.patterns ++ Project23B13.Core13Part5.patterns ++ Project23B13.Core13Part6.patterns ++ Project23B13.Core13Part7.patterns ++ Project23B13.Core13Part8.patterns
  | 14 => Project23B14.Rim14Part0.patterns
  | 15 => Project23B15.Rim15Part0.patterns ++ Project23B15.Rim15Part1.patterns ++ Project23B15.Rim15Part2.patterns ++ Project23B15.Rim15Part3.patterns ++ Project23B15.Rim15Part4.patterns ++ Project23B15.Rim15Part5.patterns ++ Project23B15.Rim15Part6.patterns
  | _ => []

theorem book_ok (l : ℕ) : ∀ F ∈ book l, forbids l F := by
  unfold book
  split
  · intro F m
    simp only [List.mem_append] at m
    rcases m with (((((((m|m)|m)|m)|m)|m)|m)|m)|m
    · exact Project23B13.excludeAll Project23B13.Core13Part0.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part1.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part2.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part3.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part4.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part5.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part6.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part7.verified F m
    · exact Project23B13.excludeAll Project23B13.Core13Part8.verified F m
  · intro F m
    · exact Project23B14.excludeAll Project23B14.Rim14Part0.verified F m
  · intro F m
    simp only [List.mem_append] at m
    rcases m with (((((m|m)|m)|m)|m)|m)|m
    · exact Project23B15.excludeAll Project23B15.Rim15Part0.verified F m
    · exact Project23B15.excludeAll Project23B15.Rim15Part1.verified F m
    · exact Project23B15.excludeAll Project23B15.Rim15Part2.verified F m
    · exact Project23B15.excludeAll Project23B15.Rim15Part3.verified F m
    · exact Project23B15.excludeAll Project23B15.Rim15Part4.verified F m
    · exact Project23B15.excludeAll Project23B15.Rim15Part5.verified F m
    · exact Project23B15.excludeAll Project23B15.Rim15Part6.verified F m
  · simp

def avoids (l : ℕ) (g : Mesh 23) (u : ℕ → Fin 23) :=
  ∀ F ∈ book l, ∀ j < l, ∀ rev : Bool, ∀ f : ℕ → Fin 23,
    (∀ i < l, f i = u (index23 l j rev i)) → ¬ Occurs g f F

end DiskCover.Independent23
