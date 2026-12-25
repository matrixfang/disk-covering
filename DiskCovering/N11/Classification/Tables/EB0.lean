import DiskCovering.N11.Classification.Tables.KEW23594
import DiskCovering.N11.Classification.Tables.KEW23836
import DiskCovering.N11.Classification.Tables.KEW23842
import DiskCovering.N11.Classification.Tables.KEW24815
import DiskCovering.N11.Classification.Tables.KEW24832
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map23594 : Dominates row23594 N23594 :=
  Copies.dominates (σ:=(Cert.perm 11 61283060465 225396231665 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 225396231665) (by decide +kernel)
theorem map23836 : Dominates row23836 N23836 :=
  Copies.dominates (σ:=(Cert.perm 11 89578432515 225396334515 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 225396334515) (by decide +kernel)
theorem map23842 : Dominates row23842 N23842 :=
  Copies.dominates (σ:=(Cert.perm 11 213070406945 197958293445 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 197958293445) (by decide +kernel)
theorem map24815 : Dominates row24815 N24815 :=
  Copies.dominates (σ:=(Cert.perm 11 64599776945 168335303345 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168335303345) (by decide +kernel)
theorem map24832 : Dominates row24832 N24832 :=
  Copies.dominates (σ:=(Cert.perm 11 264902568315 268075067315 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 268075067315) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
