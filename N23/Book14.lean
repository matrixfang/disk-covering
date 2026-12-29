import Table14
import Rim14Part0
import Inner14D16Part0
import Inner14D16Part1
import Inner14D16Part2
import Inner14D18Part0
import Inner14D18Part1
import Inner14D18Part2
import Inner14D20Part0
import Inner14D20Part1
import Inner14D20Part2
import Inner14D20Part3
import Inner14D22Part0
import Inner14D22Part1
import Inner14D22Part2
import Inner14D22Part3
import Inner14D24Part0
import Inner14D24Part1
import Inner14D24Part10
import Inner14D24Part2
import Inner14D24Part3
import Inner14D24Part4
import Inner14D24Part5
import Inner14D24Part6
import Inner14D24Part7
import Inner14D24Part8
import Inner14D24Part9
import Inner14D26Part0
import Inner14D26Part1
import Inner14D26Part10
import Inner14D26Part11
import Inner14D26Part12
import Inner14D26Part13
import Inner14D26Part14
import Inner14D26Part15
import Inner14D26Part16
import Inner14D26Part17
import Inner14D26Part18
import Inner14D26Part2
import Inner14D26Part3
import Inner14D26Part4
import Inner14D26Part5
import Inner14D26Part6
import Inner14D26Part7
import Inner14D26Part8
import Inner14D26Part9
import Inner14D28Part0
import Inner14D28Part1
import Inner14D28Part10
import Inner14D28Part11
import Inner14D28Part12
import Inner14D28Part2
import Inner14D28Part3
import Inner14D28Part4
import Inner14D28Part5
import Inner14D28Part6
import Inner14D28Part7
import Inner14D28Part8
import Inner14D28Part9
import Inner14D30Part0
import Cut23B14_000
import Cut23B14_001
import Cut23B14_004
import Cut23B14_005
import Cut23B14_006
import Cut23B14_007
import Cut23B14_008
import Cut23B14_010
import Cut23B14_011
import Cut23B14_012
import Cut23B14_013
import Cut23B14_014
import Cut23B14_015
import Cut23B14_016
import Cut23B14_017
import Cut23B14_018
import Cut23B14_019
import Cut23B14_020
import Cut23B14_021
import Cut23B14_022
import Cut23B14_023
import Cut23B14_024
import Cut23B14_025
import Cut23B14_026
import Cut23B14_027
import Cut23B14_028
import Cut23B14_029
import Cut23B14_030
import Cut23B14_031
namespace DiskCover.Independent23.Tree14
open Project23B14
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem book : ∀ G ∈ groups, ∀ F ∈ G, Excluded F := by
  unfold groups
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim14Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D16Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D16Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D16Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D18Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D18Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D18Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D20Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D20Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D20Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D20Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D22Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D22Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D22Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D22Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part10.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D24Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part10.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part11.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part12.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part13.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part14.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part15.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part16.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part17.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part18.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D26Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part10.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part11.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part12.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D28Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Inner14D30Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_000.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_001.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_004.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_005.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_006.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_007.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_008.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_010.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_011.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_012.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_013.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_014.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_015.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_016.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_017.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_018.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_019.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_020.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_021.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_022.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_023.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_024.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_025.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_026.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_027.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_028.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_029.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_030.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut23B14_031.checked,?_⟩
  simp
#print axioms book
end DiskCover.Independent23.Tree14
