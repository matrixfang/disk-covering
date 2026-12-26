import DiskCovering.N21.Classification.RimForest
import DiskCovering.N21.Classification.ThirteenBook
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.Frontier DiskCover.ProofDag
namespace B13Forest
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def finals : List (List (Face 21)) := [[(20, 18, 19), (20, 17, 18), (13, 20, 19), (16, 17, 20), (15, 16, 20), (14, 15, 20), (13, 14, 20), (18, 12, 19), (17, 10, 18), (16, 8, 17), (15, 6, 16), (14, 4, 15), (13, 2, 14), (0, 13, 19), (12, 0, 19), (11, 12, 18), (10, 11, 18), (9, 10, 17), (8, 9, 17), (7, 8, 16), (6, 7, 16), (5, 6, 15), (4, 5, 15), (3, 4, 14), (2, 3, 14), (1, 2, 13), (0, 1, 13)]]
def verify := RimForest.test B13.library 27 finals
abbrev Closed := Refuted verify
#print axioms verify
end B13Forest
