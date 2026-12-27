import DiskCovering.N22.Classification.Tables.Table15
import DiskCovering.N22.Classification.Tables.BatchProj15_007
import DiskCovering.N22.Classification.Tables.BatchProj15_000
import DiskCovering.N22.Classification.Tables.BatchProj15_001
import DiskCovering.N22.Classification.Tables.BatchProj15_002
import DiskCovering.N22.Classification.Tables.BatchProj15_005
import DiskCovering.N22.Classification.Tables.BatchProj15_006
import DiskCovering.N22.Classification.Tables.BatchProj15_003
import DiskCovering.N22.Classification.Tables.BatchProj15_004
import DiskCovering.N22.Classification.Tables.Cut22B15_000
import DiskCovering.N22.Classification.Tables.Cut22B15_001

namespace DiskCover.TwentyTwo.Tree15
open Project22B15
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem book : ∀ G ∈ groups, ∀ F ∈ G, Excluded F := by
  unfold groups
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Rim15Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part10.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part11.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part12.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part13.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part14.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part15.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part16.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part17.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part18.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part19.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part20.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part21.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part22.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part23.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part24.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part25.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part26.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part27.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part28.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part29.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Deep15Part30.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part10.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part11.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part12.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part13.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part14.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part15.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part16.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part17.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part18.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part19.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Next15Part20.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid15Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid15Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid15Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid15Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid15Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid15Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Mid15Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part8.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part9.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part10.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part11.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part12.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part13.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part14.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part15.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part16.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part17.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part18.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part19.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll More15Part20.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part0.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part1.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part2.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part3.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part4.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part5.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part6.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨excludeAll Final15Part7.verified,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut22B15_000.checked,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨Cut22B15_001.checked,?_⟩
  simp
end DiskCover.TwentyTwo.Tree15
