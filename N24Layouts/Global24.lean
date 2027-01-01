import Micro24
import GlobalFrame
import Replacement
namespace Cover24
open DiskCover Gap24 DiskCover.TwentyFour

theorem optimalLayouts24 (z : Layout 24) :
    Covers z (solution 114) ↔ Normal (centers solution) z (solution 114) :=
  classifyFromCertificates
    Tree13.Walk.Leaf13_023.done Tree14.Cert14_196.done Tree15.Cert15_378.done Tree16.Cert16_711.done
    Tree14.book Tree15.book Tree16.book z

#print axioms optimalLayouts24
end Cover24
