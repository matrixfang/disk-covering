import DiskCovering.N11.Classification.Tables.KEW25390
import DiskCovering.N11.Classification.Tables.KEW25400
import DiskCovering.N11.Classification.Tables.KEW25427
import DiskCovering.N11.Classification.Tables.KEW25439
import DiskCovering.N11.Classification.Tables.KEW25451
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map25390 : Dominates row25390 N25390 :=
  Copies.dominates (σ:=(Cert.perm 11 83576444105 121644689705 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 121644689705) (by decide +kernel)
theorem map25400 : Dominates row25400 N25400 :=
  Copies.dominates (σ:=(Cert.perm 11 163711525505 168426459905 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168426459905) (by decide +kernel)
theorem map25427 : Dominates row25427 N25427 :=
  Copies.dominates (σ:=(Cert.perm 11 112107550775 196866163175 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196866163175) (by decide +kernel)
theorem map25439 : Dominates row25439 N25439 :=
  Copies.dominates (σ:=(Cert.perm 11 83697204525 168335131525 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168335131525) (by decide +kernel)
theorem map25451 : Dominates row25451 N25451 :=
  Copies.dominates (σ:=(Cert.perm 11 83597819965 196865169765 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 196865169765) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
