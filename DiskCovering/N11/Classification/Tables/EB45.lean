import DiskCovering.N11.Classification.Tables.KEW61360
import DiskCovering.N11.Classification.Tables.KEW61510
import DiskCovering.N11.Classification.Tables.KEW61673
import DiskCovering.N11.Classification.Tables.KEW61753
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map61360 : Dominates row61360 N61360 :=
  Copies.dominates (σ:=(Cert.perm 11 135194888015 139910681515 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 139910681515) (by decide +kernel)
theorem map61510 : Dominates row61510 N61510 :=
  Copies.dominates (σ:=(Cert.perm 11 135180699555 144764758655 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 144764758655) (by decide +kernel)
theorem map61673 : Dominates row61673 N61673 :=
  Copies.dominates (σ:=(Cert.perm 11 167998701915 168427344415 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168427344415) (by decide +kernel)
theorem map61753 : Dominates row61753 N61753 :=
  Copies.dominates (σ:=(Cert.perm 11 189801481375 140606656575 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 140606656575) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
