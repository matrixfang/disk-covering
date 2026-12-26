import DiskCovering.N21.Classification.RimZone
namespace DiskCover.Tight13
open FaceProjection RimProjection AngleDag ProofDag
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000
def faces : Pattern := [[0, 1, 13], [1, 2, 13], [2, 3, 14], [3, 4, 14], [4, 5, 15], [5, 6, 15], [6, 7, 16], [7, 8, 16], [8, 9, 17], [9, 10, 17], [10, 11, 18], [11, 12, 18], [12, 0, 19], [0, 13, 19], [13, 2, 14], [14, 4, 15], [15, 6, 16], [16, 8, 17], [17, 10, 18], [18, 12, 19], [13, 14, 20], [14, 15, 20], [15, 16, 20], [16, 17, 20], [13, 20, 19], [20, 17, 18], [20, 18, 19]]
#print axioms faces
end DiskCover.Tight13
