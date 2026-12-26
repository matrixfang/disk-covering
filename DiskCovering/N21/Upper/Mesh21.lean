import DiskCovering.Certificates.WitnessCover
import Mathlib.Tactic.FinCases
namespace Cover21
open DiskCover DiskCover.Plantri Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000
def target : Mesh 21 :=
  ⟨univ,{(0, 1),(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 20),(20, 19),(19, 7),(7, 8),(8, 9),(9, 10),(10, 0)},{(0, 1, 15),(0, 15, 14),(0, 14, 10),(15, 1, 2),(15, 2, 16),(16, 2, 3),(16, 3, 4),(16, 4, 11),(11, 4, 5),(11, 5, 6),(11, 6, 18),(18, 6, 20),(10, 14, 13),(10, 13, 9),(9, 13, 8),(8, 13, 12),(8, 12, 7),(7, 12, 19),(16, 11, 17),(17, 11, 18),(15, 16, 17),(14, 15, 17),(13, 14, 17),(12, 13, 17),(12, 17, 18),(19, 12, 18),(19, 18, 20)}⟩
theorem disk : Disk target := by
  have d0 := Disk.tri (0 : Fin 21) 1 15 (by decide) (by decide) (by decide)
  have d1 := d0.ear (i:=15) (j:=0) (a:=14) (by decide +kernel) (by decide +kernel)
  have d2 := d1.ear (i:=14) (j:=0) (a:=10) (by decide +kernel) (by decide +kernel)
  have d3 := d2.ear (i:=1) (j:=15) (a:=2) (by decide +kernel) (by decide +kernel)
  have d4 := d3.ear (i:=2) (j:=15) (a:=16) (by decide +kernel) (by decide +kernel)
  have d5 := d4.ear (i:=2) (j:=16) (a:=3) (by decide +kernel) (by decide +kernel)
  have d6 := d5.ear (i:=3) (j:=16) (a:=4) (by decide +kernel) (by decide +kernel)
  have d7 := d6.ear (i:=4) (j:=16) (a:=11) (by decide +kernel) (by decide +kernel)
  have d8 := d7.ear (i:=4) (j:=11) (a:=5) (by decide +kernel) (by decide +kernel)
  have d9 := d8.ear (i:=5) (j:=11) (a:=6) (by decide +kernel) (by decide +kernel)
  have d10 := d9.ear (i:=6) (j:=11) (a:=18) (by decide +kernel) (by decide +kernel)
  have d11 := d10.ear (i:=6) (j:=18) (a:=20) (by decide +kernel) (by decide +kernel)
  have d12 := d11.ear (i:=14) (j:=10) (a:=13) (by decide +kernel) (by decide +kernel)
  have d13 := d12.ear (i:=13) (j:=10) (a:=9) (by decide +kernel) (by decide +kernel)
  have d14 := d13.ear (i:=13) (j:=9) (a:=8) (by decide +kernel) (by decide +kernel)
  have d15 := d14.ear (i:=13) (j:=8) (a:=12) (by decide +kernel) (by decide +kernel)
  have d16 := d15.ear (i:=12) (j:=8) (a:=7) (by decide +kernel) (by decide +kernel)
  have d17 := d16.ear (i:=12) (j:=7) (a:=19) (by decide +kernel) (by decide +kernel)
  have d18 := d17.ear (i:=11) (j:=16) (a:=17) (by decide +kernel) (by decide +kernel)
  have d19 := d18.join (i:=18) (j:=11) (k:=17) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have d20 := d19.join (i:=17) (j:=16) (k:=15) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have d21 := d20.join (i:=17) (j:=15) (k:=14) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have d22 := d21.join (i:=17) (j:=14) (k:=13) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have d23 := d22.join (i:=17) (j:=13) (k:=12) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have d24 := d23.join (i:=18) (j:=17) (k:=12) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have d25 := d24.join (i:=18) (j:=12) (k:=19) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have d26 := d25.join (i:=20) (j:=18) (k:=19) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  convert d26 using 1
  unfold target
  congr 1 <;> decide +kernel
#print axioms disk
end Cover21
