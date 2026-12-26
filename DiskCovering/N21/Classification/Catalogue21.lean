import DiskCovering.N21.Classification.Goal21
import DiskCovering.N21.Classification.Tables.Geo0
import DiskCovering.N21.Classification.Tables.Geo16
import DiskCovering.N21.Classification.Tables.Geo32
import DiskCovering.N21.Classification.Tables.Geo48
import DiskCovering.N21.Classification.Tables.Geo64
import DiskCovering.N21.Classification.Tables.Geo80
import DiskCovering.N21.Classification.Tables.Geo96
import DiskCovering.N21.Classification.Tables.Geo112
import DiskCovering.N21.Classification.Tables.Geo128
import DiskCovering.N21.Classification.Tables.Geo144
import DiskCovering.N21.Classification.Tables.Geo160
import DiskCovering.N21.Classification.Tables.Geo176
import DiskCovering.N21.Classification.Tables.Geo192
import DiskCovering.N21.Classification.Tables.Geo208
import DiskCovering.N21.Classification.Tables.Geo224
import DiskCovering.N21.Classification.Tables.Geo240
import DiskCovering.N21.Classification.Tables.Geo256
import DiskCovering.N21.Classification.Tables.Geo272
import DiskCovering.N21.Classification.Tables.Geo288
import DiskCovering.N21.Classification.Tables.Geo304
import DiskCovering.N21.Classification.Tables.Geo320
import DiskCovering.N21.Classification.Tables.Geo336
import DiskCovering.N21.Classification.Tables.Geo352
import DiskCovering.N21.Classification.Tables.Geo368
import DiskCovering.N21.Classification.Tables.Geo384
import DiskCovering.N21.Classification.Tables.Geo400
import DiskCovering.N21.Classification.Tables.Geo416
import DiskCovering.N21.Classification.Tables.Geo432
import DiskCovering.N21.Classification.Tables.Geo448
import DiskCovering.N21.Classification.Tables.Geo464
import DiskCovering.N21.Classification.Tables.Geo480
import DiskCovering.N21.Classification.Tables.Geo496
import DiskCovering.N21.Classification.Tables.Geo512
import DiskCovering.N21.Classification.Tables.SplitGroup0
import DiskCovering.N21.Classification.Tables.SplitGroup1
import DiskCovering.N21.Classification.Tables.SplitGroup2
import DiskCovering.N21.Classification.Tables.SplitGroup3
import DiskCovering.N21.Classification.Tables.SplitGroup4
import DiskCovering.N21.Classification.Tables.SplitGroup5
import DiskCovering.N21.Classification.Tables.SplitGroup6
import DiskCovering.N21.Classification.Tables.SplitGroup7
import DiskCovering.N21.Classification.Tables.SplitGroup8
import DiskCovering.N21.Classification.Tables.SplitGroup10
import DiskCovering.N21.Classification.Tables.SplitGroup11
import DiskCovering.N21.Classification.Tables.SplitGroup12
import DiskCovering.N21.Classification.Tables.SplitGroup13
import DiskCovering.N21.Classification.Tables.SplitGroup14
import DiskCovering.N21.Classification.Tables.SplitGroup15
import DiskCovering.N21.Classification.Tables.SplitGroup16
import DiskCovering.N21.Classification.Tables.SplitGroup17
import DiskCovering.N21.Classification.Tables.SplitGroup18
import DiskCovering.N21.Classification.Tables.SplitGroup19
import DiskCovering.N21.Classification.Tables.SplitGroup20
import DiskCovering.N21.Classification.Tables.SplitGroup21
import DiskCovering.N21.Classification.Tables.SplitGroup22
import DiskCovering.N21.Classification.Tables.SplitGroup23
import DiskCovering.N21.Classification.Tables.SplitGroup24
import DiskCovering.N21.Classification.Tables.SplitGroup25
import DiskCovering.N21.Classification.Tables.SplitGroup28
import DiskCovering.N21.Classification.Tables.SplitGroup29

namespace Cover21
open DiskCover DiskCover.FaceProjection DiskCover.TwentyOne DiskCover.Plantri
def library : Book := (merge (merge (merge (merge (merge ⟨Geo0.fs, excludeAll Geo0.verified⟩ (merge ⟨Geo16.fs, excludeAll Geo16.verified⟩ ⟨Geo32.fs, excludeAll Geo32.verified⟩)) (merge (merge ⟨Geo48.fs, excludeAll Geo48.verified⟩ ⟨Geo64.fs, excludeAll Geo64.verified⟩) (merge ⟨Geo80.fs, excludeAll Geo80.verified⟩ ⟨Geo96.fs, excludeAll Geo96.verified⟩))) (merge (merge (merge ⟨Geo112.fs, excludeAll Geo112.verified⟩ ⟨Geo128.fs, excludeAll Geo128.verified⟩) (merge ⟨Geo144.fs, excludeAll Geo144.verified⟩ ⟨Geo160.fs, excludeAll Geo160.verified⟩)) (merge (merge ⟨Geo176.fs, excludeAll Geo176.verified⟩ ⟨Geo192.fs, excludeAll Geo192.verified⟩) (merge ⟨Geo208.fs, excludeAll Geo208.verified⟩ ⟨Geo224.fs, excludeAll Geo224.verified⟩)))) (merge (merge (merge ⟨Geo240.fs, excludeAll Geo240.verified⟩ (merge ⟨Geo256.fs, excludeAll Geo256.verified⟩ ⟨Geo272.fs, excludeAll Geo272.verified⟩)) (merge (merge ⟨Geo288.fs, excludeAll Geo288.verified⟩ ⟨Geo304.fs, excludeAll Geo304.verified⟩) (merge ⟨Geo320.fs, excludeAll Geo320.verified⟩ ⟨Geo336.fs, excludeAll Geo336.verified⟩))) (merge (merge (merge ⟨Geo352.fs, excludeAll Geo352.verified⟩ ⟨Geo368.fs, excludeAll Geo368.verified⟩) (merge ⟨Geo384.fs, excludeAll Geo384.verified⟩ ⟨Geo400.fs, excludeAll Geo400.verified⟩)) (merge (merge ⟨Geo416.fs, excludeAll Geo416.verified⟩ ⟨Geo432.fs, excludeAll Geo432.verified⟩) (merge ⟨Geo448.fs, excludeAll Geo448.verified⟩ ⟨Geo464.fs, excludeAll Geo464.verified⟩))))) (merge (merge (merge (merge ⟨Geo480.fs, excludeAll Geo480.verified⟩ (merge ⟨Geo496.fs, excludeAll Geo496.verified⟩ ⟨Geo512.fs, excludeAll Geo512.verified⟩)) (merge (merge ⟨SplitGroup0.fs, SplitGroup0.excluded⟩ ⟨SplitGroup1.fs, SplitGroup1.excluded⟩) (merge ⟨SplitGroup2.fs, SplitGroup2.excluded⟩ ⟨SplitGroup3.fs, SplitGroup3.excluded⟩))) (merge (merge (merge ⟨SplitGroup4.fs, SplitGroup4.excluded⟩ ⟨SplitGroup5.fs, SplitGroup5.excluded⟩) (merge ⟨SplitGroup6.fs, SplitGroup6.excluded⟩ ⟨SplitGroup7.fs, SplitGroup7.excluded⟩)) (merge (merge ⟨SplitGroup8.fs, SplitGroup8.excluded⟩ ⟨SplitGroup10.fs, SplitGroup10.excluded⟩) (merge ⟨SplitGroup11.fs, SplitGroup11.excluded⟩ ⟨SplitGroup12.fs, SplitGroup12.excluded⟩)))) (merge (merge (merge ⟨SplitGroup13.fs, SplitGroup13.excluded⟩ (merge ⟨SplitGroup14.fs, SplitGroup14.excluded⟩ ⟨SplitGroup15.fs, SplitGroup15.excluded⟩)) (merge (merge ⟨SplitGroup16.fs, SplitGroup16.excluded⟩ ⟨SplitGroup17.fs, SplitGroup17.excluded⟩) (merge ⟨SplitGroup18.fs, SplitGroup18.excluded⟩ ⟨SplitGroup19.fs, SplitGroup19.excluded⟩))) (merge (merge (merge ⟨SplitGroup20.fs, SplitGroup20.excluded⟩ ⟨SplitGroup21.fs, SplitGroup21.excluded⟩) (merge ⟨SplitGroup22.fs, SplitGroup22.excluded⟩ ⟨SplitGroup23.fs, SplitGroup23.excluded⟩)) (merge (merge ⟨SplitGroup24.fs, SplitGroup24.excluded⟩ ⟨SplitGroup25.fs, SplitGroup25.excluded⟩) (merge ⟨SplitGroup28.fs, SplitGroup28.excluded⟩ ⟨SplitGroup29.fs, SplitGroup29.excluded⟩))))))
theorem reducedBook : ImprovementPreserved (catalogue library) (solution 92) :=
  reducedWith library
theorem sufficientBook (remaining : ∀ g ∈ catalogue library, ¬ FeasibleBelow (solution 92) g) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  goal_iff.mpr (reducedBook.exclude remaining)
#print axioms reducedBook
#print axioms sufficientBook
end Cover21
