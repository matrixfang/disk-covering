import DiskCovering.N11.Classification.Tables.KEW28350
import DiskCovering.N11.Classification.Tables.KEW28496
import DiskCovering.N11.Classification.Tables.KEW29026
import DiskCovering.N11.Classification.Tables.KEW29143
import DiskCovering.N11.Classification.Tables.KEW29210
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map28350 : Dominates row28350 N28350 :=
  Copies.dominates (σ:=(Cert.perm 11 90634328125 166661181225 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 166661181225) (by decide +kernel)
theorem map28496 : Dominates row28496 N28496 :=
  Copies.dominates (σ:=(Cert.perm 11 161139219175 168426371575 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168426371575) (by decide +kernel)
theorem map29026 : Dominates row29026 N29026 :=
  Copies.dominates (σ:=(Cert.perm 11 189684513095 147681480595 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 147681480595) (by decide +kernel)
theorem map29143 : Dominates row29143 N29143 :=
  Copies.dominates (σ:=(Cert.perm 11 189801481375 140606656575 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 140606656575) (by decide +kernel)
theorem map29210 : Dominates row29210 N29210 :=
  Copies.dominates (σ:=(Cert.perm 11 189668407995 169117368695 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 169117368695) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
