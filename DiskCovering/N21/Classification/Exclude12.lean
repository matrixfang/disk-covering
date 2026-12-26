import DiskCovering.N21.Classification.Tables.TwelvePart0
import DiskCovering.N21.Classification.Tables.TwelvePart1
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.Frontier DiskCover.ProofDag
namespace B12Forest
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
theorem done0 : Closed [(0, 12, 18), (11, 0, 17), (10, 11, 17), (9, 10, 16), (8, 9, 16), (7, 8, 15), (6, 7, 15), (5, 6, 14), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece0
theorem done1 : Closed [(11, 0, 18), (10, 11, 17), (9, 10, 16), (8, 9, 16), (7, 8, 15), (6, 7, 15), (5, 6, 14), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece1
theorem done2 : Closed [(10, 11, 17), (9, 10, 17), (8, 9, 16), (7, 8, 15), (6, 7, 15), (5, 6, 14), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece2
theorem done3 : Closed [(8, 9, 16), (7, 8, 15), (6, 7, 15), (5, 6, 14), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece3 done0 done1 done2
theorem done4 : Closed [(11, 0, 18), (10, 11, 17), (9, 10, 17), (8, 9, 16), (7, 8, 16), (6, 7, 15), (5, 6, 14), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece4
theorem done5 : Closed [(7, 8, 16), (6, 7, 15), (5, 6, 14), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece5 done4
theorem done6 : Closed [(8, 9, 16), (7, 8, 16), (6, 7, 15), (5, 6, 15), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece6
theorem done7 : Closed [(8, 9, 17), (7, 8, 16), (6, 7, 15), (5, 6, 15), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece7
theorem done8 : Closed [(8, 9, 17), (7, 8, 16), (6, 7, 16), (5, 6, 15), (4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece8
theorem done9 : Closed [(4, 5, 14), (3, 4, 13), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece9 done3 done5 done6 done7 done8
theorem done10 : Closed [(2, 13, 12), (0, 12, 19), (11, 0, 19), (10, 11, 18), (9, 10, 18), (8, 9, 17), (7, 8, 16), (6, 7, 16), (5, 6, 15), (4, 5, 14), (3, 4, 14), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece10
theorem done11 : Closed [(6, 7, 16), (5, 6, 15), (4, 5, 14), (3, 4, 14), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece11 done10
theorem done12 : Closed [(4, 5, 15), (3, 4, 14), (2, 3, 13), (1, 2, 12), (0, 1, 12)] := piece12
theorem done13 : Closed [] := piece13 done9 done11 done12

theorem noB12 {g : Mesh 21} (disk : Disk g) (better : FeasibleBelow TwentyOne.limit g)
    (size : g.b.card=12) : False :=
  Rim12.noRim disk better size library done13
#print axioms noB12
end B12Forest
