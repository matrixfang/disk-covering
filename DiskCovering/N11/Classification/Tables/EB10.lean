import DiskCovering.N11.Classification.Tables.KEW24871
import DiskCovering.N11.Classification.Tables.KEW24877
import DiskCovering.N11.Classification.Tables.KEW24883
import DiskCovering.N11.Classification.Tables.KEW24890
import DiskCovering.N11.Classification.Tables.KEW24894
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map24871 : Dominates row24871 N24871 :=
  Copies.dominates (σ:=(Cert.perm 11 112107550775 196866163175 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196866163175) (by decide +kernel)
theorem map24877 : Dominates row24877 N24877 :=
  Copies.dominates (σ:=(Cert.perm 11 267496303745 277271167745 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 277271167745) (by decide +kernel)
theorem map24883 : Dominates row24883 N24883 :=
  Copies.dominates (σ:=(Cert.perm 11 241578366315 206532737015 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 206532737015) (by decide +kernel)
theorem map24890 : Dominates row24890 N24890 :=
  Copies.dominates (σ:=(Cert.perm 11 215642713275 197958381775 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 197958381775) (by decide +kernel)
theorem map24894 : Dominates row24894 N24894 :=
  Copies.dominates (σ:=(Cert.perm 11 83597819965 196865169765 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196865169765) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
