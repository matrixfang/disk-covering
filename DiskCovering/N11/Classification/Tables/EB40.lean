import DiskCovering.N11.Classification.Tables.KEW58615
import DiskCovering.N11.Classification.Tables.KEW60265
import DiskCovering.N11.Classification.Tables.KEW60275
import DiskCovering.N11.Classification.Tables.KEW60289
import DiskCovering.N11.Classification.Tables.KEW60301
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map58615 : Dominates row58615 N58615 :=
  Copies.dominates (σ:=(Cert.perm 11 161174357575 121657161175 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 121657161175) (by decide +kernel)
theorem map60265 : Dominates row60265 N60265 :=
  Copies.dominates (σ:=(Cert.perm 11 135182310065 168344235565 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168344235565) (by decide +kernel)
theorem map60275 : Dominates row60275 N60275 :=
  Copies.dominates (σ:=(Cert.perm 11 135180406735 119041692935 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 119041692935) (by decide +kernel)
theorem map60289 : Dominates row60289 N60289 :=
  Copies.dominates (σ:=(Cert.perm 11 161139219175 168426371575 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168426371575) (by decide +kernel)
theorem map60301 : Dominates row60301 N60301 :=
  Copies.dominates (σ:=(Cert.perm 11 139683846445 168344329945 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168344329945) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
