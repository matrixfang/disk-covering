import DiskCovering.N11.Classification.Tables.KEW24836
import DiskCovering.N11.Classification.Tables.KEW24844
import DiskCovering.N11.Classification.Tables.KEW24851
import DiskCovering.N11.Classification.Tables.KEW24859
import DiskCovering.N11.Classification.Tables.KEW24864
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map24836 : Dominates row24836 N24836 :=
  Copies.dominates (σ:=(Cert.perm 11 90671662675 196866296275 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196866296275) (by decide +kernel)
theorem map24844 : Dominates row24844 N24844 :=
  Copies.dominates (σ:=(Cert.perm 11 89342712415 124240201415 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 124240201415) (by decide +kernel)
theorem map24851 : Dominates row24851 N24851 :=
  Copies.dominates (σ:=(Cert.perm 11 89343298055 150175854455 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 150175854455) (by decide +kernel)
theorem map24859 : Dominates row24859 N24859 :=
  Copies.dominates (σ:=(Cert.perm 11 89348129585 176093791885 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 176093791885) (by decide +kernel)
theorem map24864 : Dominates row24864 N24864 :=
  Copies.dominates (σ:=(Cert.perm 11 163768039765 196877729565 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196877729565) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
