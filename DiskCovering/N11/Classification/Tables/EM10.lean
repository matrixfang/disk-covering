import DiskCovering.N11.Classification.EDefs
import DiskCovering.N11.Classification.Motion
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem kill23594_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 8, 9), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)]) : False :=
  fire d.n23594 (by decide +kernel) m [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 8, 9), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)] (by decide +kernel) j
theorem kill23594_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 8), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)]) : False :=
  fire (flip d.n23594) (by decide +kernel) m [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 8), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)] (by decide +kernel) j
theorem kill23836_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)]) : False :=
  fire d.n23836 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8)] (by decide +kernel) j
theorem kill23836_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)]) : False :=
  fire (flip d.n23836) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6), (10, 8, 7)] (by decide +kernel) j
theorem kill24815_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 7), (0, 7, 8), (0, 8, 9), (1, 2, 10), (10, 6, 7), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n24815 (by decide +kernel) m [(0, 1, 10), (0, 10, 7), (0, 7, 8), (0, 8, 9), (1, 2, 10), (10, 6, 7), (10, 2, 3), (10, 3, 4), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill24815_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 7, 10), (0, 8, 7), (0, 9, 8), (1, 10, 2), (10, 7, 6), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n24815) (by decide +kernel) m [(0, 10, 1), (0, 7, 10), (0, 8, 7), (0, 9, 8), (1, 10, 2), (10, 7, 6), (10, 3, 2), (10, 4, 3), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill24836_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24836 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24836_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24836) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill24844_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8), (3, 4, 5)]) : False :=
  fire d.n24844 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 5), (10, 5, 6), (10, 6, 7), (10, 7, 8), (3, 4, 5)] (by decide +kernel) j
theorem kill24844_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 5, 3), (10, 6, 5), (10, 7, 6), (10, 8, 7), (3, 5, 4)]) : False :=
  fire (flip d.n24844) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 5, 3), (10, 6, 5), (10, 7, 6), (10, 8, 7), (3, 5, 4)] (by decide +kernel) j
theorem kill24851_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 7), (10, 7, 8), (4, 5, 6)]) : False :=
  fire d.n24851 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 7), (10, 7, 8), (4, 5, 6)] (by decide +kernel) j
theorem kill24851_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 7, 6), (10, 8, 7), (4, 6, 5)]) : False :=
  fire (flip d.n24851) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 7, 6), (10, 8, 7), (4, 6, 5)] (by decide +kernel) j
theorem kill24859_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 7), (10, 7, 8), (5, 6, 7)]) : False :=
  fire d.n24859 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 9), (2, 3, 10), (10, 8, 9), (10, 3, 4), (10, 4, 5), (10, 5, 7), (10, 7, 8), (5, 6, 7)] (by decide +kernel) j
theorem kill24859_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 7, 5), (10, 8, 7), (5, 7, 6)]) : False :=
  fire (flip d.n24859) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 9, 10), (2, 10, 3), (10, 9, 8), (10, 4, 3), (10, 5, 4), (10, 7, 5), (10, 8, 7), (5, 7, 6)] (by decide +kernel) j
theorem kill24921_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 8), (4, 5, 10), (10, 7, 8), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24921 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 8), (4, 5, 10), (10, 7, 8), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24921_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 10), (4, 10, 5), (10, 8, 7), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24921) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 10), (4, 10, 5), (10, 8, 7), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill24933_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 6, 9), (10, 2, 3), (10, 3, 4), (10, 4, 6), (9, 6, 7), (9, 7, 8), (4, 5, 6)]) : False :=
  fire d.n24933 (by decide +kernel) m [(0, 1, 10), (0, 10, 9), (1, 2, 10), (10, 6, 9), (10, 2, 3), (10, 3, 4), (10, 4, 6), (9, 6, 7), (9, 7, 8), (4, 5, 6)] (by decide +kernel) j
theorem kill24933_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 6), (10, 3, 2), (10, 4, 3), (10, 6, 4), (9, 7, 6), (9, 8, 7), (4, 6, 5)]) : False :=
  fire (flip d.n24933) (by decide +kernel) m [(0, 10, 1), (0, 9, 10), (1, 10, 2), (10, 9, 6), (10, 3, 2), (10, 4, 3), (10, 6, 4), (9, 7, 6), (9, 8, 7), (4, 6, 5)] (by decide +kernel) j
theorem kill25111_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n25111 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill25111_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n25111) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill25163_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 6), (10, 6, 7), (4, 5, 6)]) : False :=
  fire d.n25163 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 6), (10, 6, 7), (4, 5, 6)] (by decide +kernel) j
theorem kill25163_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 6, 4), (10, 7, 6), (4, 6, 5)]) : False :=
  fire (flip d.n25163) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 6, 4), (10, 7, 6), (4, 6, 5)] (by decide +kernel) j
theorem kill25170_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 10), (0, 10, 9), (1, 3, 10), (1, 2, 3), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 8), (4, 5, 6), (6, 7, 8)]) : False :=
  fire d.n25170 (by decide +kernel) m [(0, 1, 10), (0, 10, 9), (1, 3, 10), (1, 2, 3), (10, 8, 9), (10, 3, 4), (10, 4, 6), (10, 6, 8), (4, 5, 6), (6, 7, 8)] (by decide +kernel) j
theorem kill25170_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 10, 1), (0, 9, 10), (1, 10, 3), (1, 3, 2), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 8, 6), (4, 6, 5), (6, 8, 7)]) : False :=
  fire (flip d.n25170) (by decide +kernel) m [(0, 10, 1), (0, 9, 10), (1, 10, 3), (1, 3, 2), (10, 9, 8), (10, 4, 3), (10, 6, 4), (10, 8, 6), (4, 6, 5), (6, 8, 7)] (by decide +kernel) j
theorem kill26042_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 7), (9, 7, 8), (4, 5, 10), (10, 6, 7), (10, 5, 6)]) : False :=
  fire d.n26042 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 10, 7), (9, 7, 8), (4, 5, 10), (10, 6, 7), (10, 5, 6)] (by decide +kernel) j
theorem kill26042_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 7, 10), (9, 8, 7), (4, 10, 5), (10, 7, 6), (10, 6, 5)]) : False :=
  fire (flip d.n26042) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 7, 10), (9, 8, 7), (4, 10, 5), (10, 7, 6), (10, 6, 5)] (by decide +kernel) j
theorem kill28306_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 6, 8), (10, 4, 5), (10, 5, 6), (8, 6, 7)]) : False :=
  fire d.n28306 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 4, 10), (2, 3, 4), (10, 6, 8), (10, 4, 5), (10, 5, 6), (8, 6, 7)] (by decide +kernel) j
theorem kill28306_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 6), (10, 5, 4), (10, 6, 5), (8, 7, 6)]) : False :=
  fire (flip d.n28306) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 4), (2, 4, 3), (10, 8, 6), (10, 5, 4), (10, 6, 5), (8, 7, 6)] (by decide +kernel) j
theorem kill28350_0 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 5), (10, 5, 7), (3, 4, 5), (5, 6, 7)]) : False :=
  fire d.n28350 (by decide +kernel) m [(0, 1, 2), (0, 2, 10), (0, 10, 8), (0, 8, 9), (2, 3, 10), (10, 7, 8), (10, 3, 5), (10, 5, 7), (3, 4, 5), (5, 6, 7)] (by decide +kernel) j
theorem kill28350_1 {t} (s : State 10 t) (d : Deny10 t) {f : I → I}
    (m : Motion 10 true f) (j : Jobs s f [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 5, 3), (10, 7, 5), (3, 5, 4), (5, 7, 6)]) : False :=
  fire (flip d.n28350) (by decide +kernel) m [(0, 2, 1), (0, 10, 2), (0, 8, 10), (0, 9, 8), (2, 10, 3), (10, 8, 7), (10, 5, 3), (10, 7, 5), (3, 5, 4), (5, 7, 6)] (by decide +kernel) j
theorem motion10_282458553905 : Motion 10 false (Cert.unpack 11 282458553905) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_262227362705 : Motion 10 true (Cert.unpack 11 262227362705) :=
  ⟨(Cert.perm 11 262227362705 262227362705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_261472819455 : Motion 10 false (Cert.unpack 11 261472819455) :=
  ⟨(Cert.perm 11 279864811455 261472819455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_264821105055 : Motion 10 true (Cert.unpack 11 264821105055) :=
  ⟨(Cert.perm 11 264821105055 264821105055 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_261922973105 : Motion 10 false (Cert.unpack 11 261922973105) :=
  ⟨(Cert.perm 11 277271069105 261922973105 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_264321843855 : Motion 10 false (Cert.unpack 11 264321843855) :=
  ⟨(Cert.perm 11 274677327855 264321843855 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_266897870705 : Motion 10 false (Cert.unpack 11 266897870705) :=
  ⟨(Cert.perm 11 272083598705 266897870705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_269490002655 : Motion 10 false (Cert.unpack 11 269490002655) :=
  ⟨(Cert.perm 11 269490002655 269490002655 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_272083598705 : Motion 10 false (Cert.unpack 11 272083598705) :=
  ⟨(Cert.perm 11 266897870705 272083598705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_274677327855 : Motion 10 false (Cert.unpack 11 274677327855) :=
  ⟨(Cert.perm 11 264321843855 274677327855 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_267414846305 : Motion 10 true (Cert.unpack 11 267414846305) :=
  ⟨(Cert.perm 11 267414846305 267414846305 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_270008575455 : Motion 10 true (Cert.unpack 11 270008575455) :=
  ⟨(Cert.perm 11 270008575455 270008575455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_272602171505 : Motion 10 true (Cert.unpack 11 272602171505) :=
  ⟨(Cert.perm 11 272602171505 272602171505 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_275194303455 : Motion 10 true (Cert.unpack 11 275194303455) :=
  ⟨(Cert.perm 11 275194303455 275194303455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_277770330305 : Motion 10 true (Cert.unpack 11 277770330305) :=
  ⟨(Cert.perm 11 277770330305 277770330305 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_280169201055 : Motion 10 true (Cert.unpack 11 280169201055) :=
  ⟨(Cert.perm 11 280169201055 280169201055 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_277271069105 : Motion 10 false (Cert.unpack 11 277271069105) :=
  ⟨(Cert.perm 11 261922973105 277271069105 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_280619354705 : Motion 10 true (Cert.unpack 11 280619354705) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_279864811455 : Motion 10 false (Cert.unpack 11 279864811455) :=
  ⟨(Cert.perm 11 261472819455 279864811455 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion10_259633620255 : Motion 10 true (Cert.unpack 11 259633620255) :=
  ⟨(Cert.perm 11 259633620255 259633620255 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
end DiskCover.Plantri.FixedRim.Eleven
