import DiskCovering.N22.Classification.Tables.Table14
import DiskCovering.N22.Classification.Tables.BatchProj14_003
import DiskCovering.N22.Classification.Tables.BatchProj14_000
import DiskCovering.N22.Classification.Tables.BatchProj14_002
import DiskCovering.N22.Classification.Tables.BatchProj14_001
import DiskCovering.N22.Classification.Tables.Cut22B14_000
import DiskCovering.N22.Classification.Tables.Cut22B14_001
import DiskCovering.N22.Classification.Tables.Cut22B14_002

namespace DiskCover.TwentyTwo.Tree14
open Project22B14
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem book : ∀ G ∈ groups, ∀ F ∈ G, Excluded F := by
  unfold groups
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim14Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep14Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next14Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next14Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next14Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next14Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next14Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next14Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next14Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid14Part10.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More14Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More14Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More14Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More14Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More14Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More14Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final14Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final14Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut22B14_000.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut22B14_001.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut22B14_002.checked,?_⟩
  simp
end DiskCover.TwentyTwo.Tree14
