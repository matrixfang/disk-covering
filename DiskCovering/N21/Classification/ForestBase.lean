import DiskCovering.N21.Classification.Catalogue21
import DiskCovering.N21.Classification.Forest
import DiskCovering.N21.Classification.CycleRows
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.Frontier DiskCover.ProofDag
namespace B14Forest
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def verify := testAction (cycle 21 14) (FaceProjection.merge cycleLibrary Cover21.library) 26
abbrev Closed := Refuted verify
#print axioms verify
end B14Forest
