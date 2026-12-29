import ZoneCheck23
namespace DiskCover.Tight23
open Project23B15 Zone23 AngleDag ProofDag
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000
def faces : Pattern := [[0, 1, 15], [1, 2, 15], [2, 3, 15], [3, 4, 16], [4, 5, 16], [5, 6, 17], [6, 7, 17], [7, 8, 18], [8, 9, 18], [9, 10, 19], [10, 11, 19], [11, 12, 20], [12, 13, 20], [13, 14, 21], [14, 0, 21], [0, 15, 21], [15, 3, 16], [13, 21, 20], [16, 5, 17], [11, 20, 19], [9, 19, 18], [7, 18, 17], [15, 16, 22], [15, 22, 21], [16, 17, 22], [21, 22, 20], [20, 22, 19], [19, 22, 18], [18, 22, 17]]
#print axioms faces
end DiskCover.Tight23
