import DiskCovering.N11.Classification.Tables.KEW24921
import DiskCovering.N11.Classification.Tables.KEW24933
import DiskCovering.N11.Classification.Tables.KEW25046
import DiskCovering.N11.Classification.Tables.KEW25111
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map24921 : Dominates row24921 N24921 :=
  Copies.dominates (σ:=(Cert.perm 11 164411085795 196955766095 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196955766095) (by decide +kernel)
theorem map24933 : Dominates row24933 N24933 :=
  Copies.dominates (σ:=(Cert.perm 11 61047926005 150175751605 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 150175751605) (by decide +kernel)
theorem map25046 : Dominates row25046 N25046 :=
  Copies.dominates (σ:=(Cert.perm 11 109868474815 168345633115 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168345633115) (by decide +kernel)
theorem map25059 : Dominates targetRow N25059 :=
  Copies.dominates (σ:=(Cert.perm 11 161139219175 168426371575 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168426371575) (by decide +kernel)
theorem map25111 : Dominates row25111 N25111 :=
  Copies.dominates (σ:=(Cert.perm 11 90671662675 196866296275 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196866296275) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
