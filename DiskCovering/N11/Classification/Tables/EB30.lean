import DiskCovering.N11.Classification.Tables.KEW25464
import DiskCovering.N11.Classification.Tables.KEW26042
import DiskCovering.N11.Classification.Tables.KEW27314
import DiskCovering.N11.Classification.Tables.KEW27338
import DiskCovering.N11.Classification.Tables.KEW28306
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map25464 : Dominates row25464 N25464 :=
  Copies.dominates (σ:=(Cert.perm 11 189668407995 169117368695 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 169117368695) (by decide +kernel)
theorem map26042 : Dominates row26042 N26042 :=
  Copies.dominates (σ:=(Cert.perm 11 164568915775 169283983275 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 169283983275) (by decide +kernel)
theorem map27314 : Dominates row27314 N27314 :=
  Copies.dominates (σ:=(Cert.perm 11 161271798875 112225295875 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 112225295875) (by decide +kernel)
theorem map27338 : Dominates row27338 N27338 :=
  Copies.dominates (σ:=(Cert.perm 11 187209687995 140605703095 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 140605703095) (by decide +kernel)
theorem map28306 : Dominates row28306 N28306 :=
  Copies.dominates (σ:=(Cert.perm 11 90671662675 196866296275 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196866296275) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
