import DiskCovering.N11.Classification.Setup
import DiskCovering.Certificates.MapDecode
import DiskCovering.Certificates.WitnessCover
namespace DiskCover.Plantri.FixedRim.Eleven
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def targetRow := (Cert.decode 11 "11 bcd,aec,abefgd,acgh,bfc,ceig,cfijkhd,dgk,fjg,gik,gjh").mesh

theorem legal : ∃ g : Mesh 11, Disk g ∧ g.v = univ ∧
    Relabel targetRow g (Equiv.refl _) := by
  have a := Disk.tri (2 : Fin 11) 6 3 (by decide) (by decide) (by decide)
  have b := Disk.ear (i:=3) (j:=2) (a:=0) a (by decide +kernel) (by decide +kernel)
  have c := Disk.ear (i:=6) (j:=3) (a:=7) b (by decide +kernel) (by decide +kernel)
  have d := Disk.ear (i:=2) (j:=6) (a:=5) c (by decide +kernel) (by decide +kernel)
  have e := Disk.ear (i:=2) (j:=5) (a:=4) d (by decide +kernel) (by decide +kernel)
  have f := Disk.ear (i:=2) (j:=4) (a:=1) e (by decide +kernel) (by decide +kernel)
  have h := Disk.join (i:=0) (j:=2) (k:=1) f (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  have i := Disk.ear (i:=5) (j:=6) (a:=8) h (by decide +kernel) (by decide +kernel)
  have j := Disk.ear (i:=8) (j:=6) (a:=9) i (by decide +kernel) (by decide +kernel)
  have k := Disk.ear (i:=9) (j:=6) (a:=10) j (by decide +kernel) (by decide +kernel)
  have l := Disk.join (i:=10) (j:=6) (k:=7) k (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  exact ⟨_,l,by decide +kernel,by decide +kernel⟩

theorem sound {s : ℝ} {z : Layout 11} (w : Witness targetRow z s) : Covers z s := by
  obtain ⟨g,d,_,e⟩ := legal
  exact witness_covers d (transfer e w)

#print axioms legal
#print axioms sound
end DiskCover.Plantri.FixedRim.Eleven
