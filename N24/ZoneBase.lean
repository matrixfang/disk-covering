import ZoneCheck24
namespace DiskCover.Tight24
open Project24B15 Zone24 AngleDag ProofDag
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000
def faces : Pattern := [[15, 16, 23], [16, 17, 23], [17, 18, 23], [18, 19, 23], [19, 20, 23], [20, 21, 23], [21, 22, 23], [22, 15, 23], [7, 8, 15], [8, 16, 15], [8, 9, 16], [9, 10, 16], [10, 17, 16], [10, 11, 17], [11, 12, 17], [12, 18, 17], [12, 13, 18], [13, 14, 18], [14, 19, 18], [14, 0, 19], [0, 20, 19], [0, 1, 20], [1, 2, 20], [2, 21, 20], [2, 3, 21], [3, 4, 21], [4, 22, 21], [4, 5, 22], [5, 6, 22], [6, 15, 22], [6, 7, 15]]
#print axioms faces
end DiskCover.Tight24
