import DiskCovering.N21.Classification.Rim12
import DiskCovering.N21.Classification.Tables.Rim12Geo0
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.Frontier DiskCover.ProofDag
namespace B12Forest
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def library : RimProjection.Book 12 :=
  ⟨FaceProjection.Rim12Geo0.fs,FaceProjection.Rim12Geo0.excluded⟩
def verify := Rim12.test (n:=21) library
abbrev Closed := Refuted verify
#print axioms verify
end B12Forest
