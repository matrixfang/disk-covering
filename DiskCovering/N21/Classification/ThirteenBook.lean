import DiskCovering.N21.Classification.Tables.Rim13Geo0
import DiskCovering.N21.Classification.Tables.Rim13Geo16
import DiskCovering.N21.Classification.Tables.Rim13Geo32
import DiskCovering.N21.Classification.Tables.Rim13Geo48
import DiskCovering.N21.Classification.Tables.Rim13Geo64
import DiskCovering.N21.Classification.Tables.Rim13Geo80
import DiskCovering.N21.Classification.Tables.Rim13Geo96
import DiskCovering.N21.Classification.Tables.Rim13Geo112
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup0
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup1
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup2
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup3
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup4
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup5
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup6
import DiskCovering.N21.Classification.Tables.Rim13SplitGroup7
import DiskCovering.N21.Classification.RimCycle
namespace DiskCover.B13
open AngleDag FaceProjection
def f0 : Pattern := [[2, 3, 4], [9, 10, 11]]
theorem e0 : RimProjection.Excluded 13 f0 := RimProjection.cycleExclude (start:=7) (es:=[⟨7,8,847000⟩,⟨8,9,847000⟩,⟨9,12,1770000⟩,⟨12,0,-9153000⟩,⟨0,1,847000⟩,⟨1,2,847000⟩,⟨2,5,1770000⟩,⟨5,6,847000⟩,⟨6,7,847000⟩]) (by decide +kernel)
def f1 : Pattern := [[0, 1, 13], [2, 3, 13], [4, 5, 6]]
theorem e1 : RimProjection.Excluded 13 f1 := RimProjection.cycleExclude (start:=8) (es:=[⟨8,9,847000⟩,⟨9,10,847000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,0,-9153000⟩,⟨0,4,2895000⟩,⟨4,7,1770000⟩,⟨7,8,847000⟩]) (by decide +kernel)
def f2 : Pattern := [[0, 1, 13], [2, 3, 13], [5, 6, 15], [7, 8, 15], [9, 10, 17], [11, 12, 17]]
theorem e2 : RimProjection.Excluded 13 f2 := RimProjection.cycleExclude (start:=4) (es:=[⟨4,5,847000⟩,⟨5,9,2895000⟩,⟨9,0,-7105000⟩,⟨0,4,2895000⟩]) (by decide +kernel)
def f3 : Pattern := [[0, 1, 13], [2, 3, 13], [9, 10, 11]]
theorem e3 : RimProjection.Excluded 13 f3 := RimProjection.cycleExclude (start:=6) (es:=[⟨6,7,847000⟩,⟨7,8,847000⟩,⟨8,9,847000⟩,⟨9,12,1770000⟩,⟨12,0,-9153000⟩,⟨0,4,2895000⟩,⟨4,5,847000⟩,⟨5,6,847000⟩]) (by decide +kernel)
def f4 : Pattern := [[0, 1, 13], [2, 3, 13], [7, 8, 9]]
theorem e4 : RimProjection.Excluded 13 f4 := RimProjection.cycleExclude (start:=6) (es:=[⟨6,7,847000⟩,⟨7,10,1770000⟩,⟨10,11,847000⟩,⟨11,12,847000⟩,⟨12,0,-9153000⟩,⟨0,4,2895000⟩,⟨4,5,847000⟩,⟨5,6,847000⟩]) (by decide +kernel)
def library : RimProjection.Book 13 := (RimProjection.merge (RimProjection.merge (RimProjection.merge (RimProjection.merge ⟨FaceProjection.Rim13Geo0.fs,FaceProjection.Rim13Geo0.excluded⟩ ⟨FaceProjection.Rim13Geo16.fs,FaceProjection.Rim13Geo16.excluded⟩) (RimProjection.merge ⟨FaceProjection.Rim13Geo32.fs,FaceProjection.Rim13Geo32.excluded⟩ (RimProjection.merge ⟨FaceProjection.Rim13Geo48.fs,FaceProjection.Rim13Geo48.excluded⟩ ⟨FaceProjection.Rim13Geo64.fs,FaceProjection.Rim13Geo64.excluded⟩))) (RimProjection.merge (RimProjection.merge ⟨FaceProjection.Rim13Geo80.fs,FaceProjection.Rim13Geo80.excluded⟩ ⟨FaceProjection.Rim13Geo96.fs,FaceProjection.Rim13Geo96.excluded⟩) (RimProjection.merge ⟨FaceProjection.Rim13Geo112.fs,FaceProjection.Rim13Geo112.excluded⟩ (RimProjection.merge ⟨FaceProjection.Rim13SplitGroup0.fs,FaceProjection.Rim13SplitGroup0.excluded⟩ ⟨FaceProjection.Rim13SplitGroup1.fs,FaceProjection.Rim13SplitGroup1.excluded⟩)))) (RimProjection.merge (RimProjection.merge (RimProjection.merge ⟨FaceProjection.Rim13SplitGroup2.fs,FaceProjection.Rim13SplitGroup2.excluded⟩ ⟨FaceProjection.Rim13SplitGroup3.fs,FaceProjection.Rim13SplitGroup3.excluded⟩) (RimProjection.merge ⟨FaceProjection.Rim13SplitGroup4.fs,FaceProjection.Rim13SplitGroup4.excluded⟩ (RimProjection.merge ⟨FaceProjection.Rim13SplitGroup5.fs,FaceProjection.Rim13SplitGroup5.excluded⟩ ⟨FaceProjection.Rim13SplitGroup6.fs,FaceProjection.Rim13SplitGroup6.excluded⟩))) (RimProjection.merge (RimProjection.merge ⟨FaceProjection.Rim13SplitGroup7.fs,FaceProjection.Rim13SplitGroup7.excluded⟩ (RimProjection.merge ⟨[f0],by intro F m; simp at m; subst F; exact e0⟩ ⟨[f1],by intro F m; simp at m; subst F; exact e1⟩)) (RimProjection.merge ⟨[f2],by intro F m; simp at m; subst F; exact e2⟩ (RimProjection.merge ⟨[f3],by intro F m; simp at m; subst F; exact e3⟩ ⟨[f4],by intro F m; simp at m; subst F; exact e4⟩)))))
#print axioms library
end DiskCover.B13
