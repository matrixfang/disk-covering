import DiskCovering.N11.Classification.Tables.KEW25163
import DiskCovering.N11.Classification.Tables.KEW25170
import DiskCovering.N11.Classification.Tables.KEW25197
import DiskCovering.N11.Classification.Tables.KEW25298
import DiskCovering.N11.Classification.Tables.KEW25344
import DiskCovering.N11.Classification.EDefs
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem map25163 : Dominates row25163 N25163 :=
  Copies.dominates (σ:=(Cert.perm 11 90650726045 147563753645 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 147563753645) (by decide +kernel)
theorem map25170 : Dominates row25170 N25170 :=
  Copies.dominates (σ:=(Cert.perm 11 60872380415 195191116615 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 195191116615) (by decide +kernel)
theorem map25197 : Dominates row25197 N25197 :=
  Copies.dominates (σ:=(Cert.perm 11 83697204525 168335131525 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168335131525) (by decide +kernel)
theorem map25298 : Dominates row25298 N25298 :=
  Copies.dominates (σ:=(Cert.perm 11 167998701915 168427344415 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 168427344415) (by decide +kernel)
theorem map25344 : Dominates row25344 N25344 :=
  Copies.dominates (σ:=(Cert.perm 11 215742258765 169642541365 (by decide +kernel) (by decide +kernel)))
    (f:=Cert.unpack 11 169642541365) (by decide +kernel)
end DiskCover.Plantri.FixedRim.Eleven
