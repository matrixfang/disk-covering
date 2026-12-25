import DiskCovering.N11.Classification.EDefs
import DiskCovering.N11.Classification.Motion
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

theorem kill23842_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)]) : False :=
  fire d.n23842 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)] (by decide +kernel) j
theorem kill23842_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)]) : False :=
  fire (flip d.n23842) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)] (by decide +kernel) j
theorem kill24832_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (2, 10, 4), (2, 3, 10), (4, 10, 3)]) : False :=
  fire d.n24832 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (2, 10, 4), (2, 3, 10), (4, 10, 3)] (by decide +kernel) j
theorem kill24832_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 4, 2), (9, 5, 4), (9, 6, 5), (9, 7, 6), (2, 4, 10), (2, 10, 3), (4, 3, 10)]) : False :=
  fire (flip d.n24832) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 4, 2), (9, 5, 4), (9, 6, 5), (9, 7, 6), (2, 4, 10), (2, 10, 3), (4, 3, 10)] (by decide +kernel) j
theorem kill24864_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 10), (9, 7, 8), (9, 10, 3), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7)]) : False :=
  fire d.n24864 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 10), (9, 7, 8), (9, 10, 3), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7)] (by decide +kernel) j
theorem kill24864_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 10, 3), (9, 8, 7), (9, 3, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6)]) : False :=
  fire (flip d.n24864) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 10, 3), (9, 8, 7), (9, 3, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6)] (by decide +kernel) j
theorem kill24871_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 10, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24871 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 10, 9), (2, 3, 10), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24871_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 10), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24871) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 10), (2, 10, 3), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill24877_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (9, 7, 10), (8, 10, 7)]) : False :=
  fire d.n24877 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 7), (9, 7, 10), (8, 10, 7)] (by decide +kernel) j
theorem kill24877_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6), (9, 10, 7), (8, 7, 10)]) : False :=
  fire (flip d.n24877) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 7, 6), (9, 10, 7), (8, 7, 10)] (by decide +kernel) j
theorem kill24883_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 10), (9, 10, 7), (6, 7, 10)]) : False :=
  fire d.n24883 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 6), (9, 6, 10), (9, 10, 7), (6, 7, 10)] (by decide +kernel) j
theorem kill24883_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 10, 6), (9, 7, 10), (6, 10, 7)]) : False :=
  fire (flip d.n24883) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 6, 5), (9, 10, 6), (9, 7, 10), (6, 10, 7)] (by decide +kernel) j
theorem kill24890_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)]) : False :=
  fire d.n24890 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 5), (9, 5, 10), (9, 10, 6), (9, 6, 7), (5, 6, 10)] (by decide +kernel) j
theorem kill24890_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)]) : False :=
  fire (flip d.n24890) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 5, 4), (9, 10, 5), (9, 6, 10), (9, 7, 6), (5, 10, 6)] (by decide +kernel) j
theorem kill24894_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n24894 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 7, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill24894_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n24894) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 7), (10, 4, 3), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill25046_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 2), (0, 2, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (2, 3, 10), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25046 (by decide +kernel) m [(0, 1, 9), (0, 9, 2), (0, 2, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (2, 3, 10), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25046_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 2, 9), (0, 10, 2), (0, 7, 10), (0, 8, 7), (1, 9, 2), (2, 10, 3), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25046) (by decide +kernel) m [(0, 9, 1), (0, 2, 9), (0, 10, 2), (0, 7, 10), (0, 8, 7), (1, 9, 2), (2, 10, 3), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25059_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25059 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25059_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25059) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25197_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 7, 10), (9, 5, 7), (9, 2, 3), (9, 3, 4), (9, 4, 5), (7, 5, 6)]) : False :=
  fire d.n25197 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 7, 10), (9, 5, 7), (9, 2, 3), (9, 3, 4), (9, 4, 5), (7, 5, 6)] (by decide +kernel) j
theorem kill25197_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 7), (9, 7, 5), (9, 3, 2), (9, 4, 3), (9, 5, 4), (7, 6, 5)]) : False :=
  fire (flip d.n25197) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 7), (9, 7, 5), (9, 3, 2), (9, 4, 3), (9, 5, 4), (7, 6, 5)] (by decide +kernel) j
theorem kill25298_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 8), (1, 9, 8), (1, 2, 3), (1, 3, 9), (8, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)]) : False :=
  fire d.n25298 (by decide +kernel) m [(0, 1, 8), (1, 9, 8), (1, 2, 3), (1, 3, 9), (8, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)] (by decide +kernel) j
theorem kill25298_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 8, 1), (1, 8, 9), (1, 3, 2), (1, 9, 3), (8, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)]) : False :=
  fire (flip d.n25298) (by decide +kernel) m [(0, 8, 1), (1, 8, 9), (1, 3, 2), (1, 9, 3), (8, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)] (by decide +kernel) j
theorem kill25344_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 4), (9, 4, 10), (9, 10, 5), (9, 5, 6), (4, 5, 10)]) : False :=
  fire d.n25344 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 4), (9, 4, 10), (9, 10, 5), (9, 5, 6), (4, 5, 10)] (by decide +kernel) j
theorem kill25344_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 4, 3), (9, 10, 4), (9, 5, 10), (9, 6, 5), (4, 10, 5)]) : False :=
  fire (flip d.n25344) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 4, 3), (9, 10, 4), (9, 5, 10), (9, 6, 5), (4, 10, 5)] (by decide +kernel) j
theorem kill25390_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 3, 9), (1, 2, 3), (9, 8, 10), (9, 7, 8), (9, 3, 5), (9, 5, 6), (9, 6, 7), (3, 4, 5)]) : False :=
  fire d.n25390 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 3, 9), (1, 2, 3), (9, 8, 10), (9, 7, 8), (9, 3, 5), (9, 5, 6), (9, 6, 7), (3, 4, 5)] (by decide +kernel) j
theorem kill25390_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 3), (1, 3, 2), (9, 10, 8), (9, 8, 7), (9, 5, 3), (9, 6, 5), (9, 7, 6), (3, 5, 4)]) : False :=
  fire (flip d.n25390) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 3), (1, 3, 2), (9, 10, 8), (9, 8, 7), (9, 5, 3), (9, 6, 5), (9, 7, 6), (3, 5, 4)] (by decide +kernel) j
theorem kill25400_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25400 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 10, 8), (9, 3, 10), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25400_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25400) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 10), (9, 10, 3), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25427_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 3, 9), (9, 4, 10), (9, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)]) : False :=
  fire d.n25427 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 10), (0, 10, 8), (2, 3, 9), (9, 4, 10), (9, 3, 4), (10, 7, 8), (10, 4, 5), (10, 5, 6), (10, 6, 7)] (by decide +kernel) j
theorem kill25427_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 3), (9, 10, 4), (9, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)]) : False :=
  fire (flip d.n25427) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 10, 9), (0, 8, 10), (2, 9, 3), (9, 10, 4), (9, 4, 3), (10, 8, 7), (10, 5, 4), (10, 6, 5), (10, 7, 6)] (by decide +kernel) j
theorem kill25439_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n25439 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 7), (0, 7, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 7), (10, 3, 4), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill25439_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n25439) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 7, 10), (0, 8, 7), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 7, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill25451_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (8, 6, 7)]) : False :=
  fire d.n25451 (by decide +kernel) m [(0, 1, 9), (0, 9, 10), (0, 10, 8), (1, 2, 9), (9, 3, 10), (9, 2, 3), (10, 6, 8), (10, 3, 4), (10, 4, 5), (10, 5, 6), (8, 6, 7)] (by decide +kernel) j
theorem kill25451_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5), (8, 7, 6)]) : False :=
  fire (flip d.n25451) (by decide +kernel) m [(0, 9, 1), (0, 10, 9), (0, 8, 10), (1, 9, 2), (9, 10, 3), (9, 3, 2), (10, 8, 6), (10, 4, 3), (10, 5, 4), (10, 6, 5), (8, 7, 6)] (by decide +kernel) j
theorem kill25464_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)]) : False :=
  fire d.n25464 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 3, 9), (9, 7, 8), (9, 3, 4), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)] (by decide +kernel) j
theorem kill25464_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)]) : False :=
  fire (flip d.n25464) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 3), (9, 8, 7), (9, 4, 3), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)] (by decide +kernel) j
theorem kill27314_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 10, 9), (1, 2, 10), (9, 6, 7), (9, 10, 5), (9, 5, 6), (2, 3, 10), (10, 4, 5), (10, 3, 4)]) : False :=
  fire d.n27314 (by decide +kernel) m [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 10, 9), (1, 2, 10), (9, 6, 7), (9, 10, 5), (9, 5, 6), (2, 3, 10), (10, 4, 5), (10, 3, 4)] (by decide +kernel) j
theorem kill27314_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 10), (1, 10, 2), (9, 7, 6), (9, 5, 10), (9, 6, 5), (2, 10, 3), (10, 5, 4), (10, 4, 3)]) : False :=
  fire (flip d.n27314) (by decide +kernel) m [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 10), (1, 10, 2), (9, 7, 6), (9, 5, 10), (9, 6, 5), (2, 10, 3), (10, 5, 4), (10, 4, 3)] (by decide +kernel) j
theorem kill27338_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 2, 9), (9, 10, 7), (9, 2, 3), (9, 3, 10), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)]) : False :=
  fire d.n27338 (by decide +kernel) m [(0, 1, 9), (0, 9, 7), (0, 7, 8), (1, 2, 9), (9, 10, 7), (9, 2, 3), (9, 3, 10), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)] (by decide +kernel) j
theorem kill27338_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 2), (9, 7, 10), (9, 3, 2), (9, 10, 3), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)]) : False :=
  fire (flip d.n27338) (by decide +kernel) m [(0, 9, 1), (0, 7, 9), (0, 8, 7), (1, 9, 2), (9, 7, 10), (9, 3, 2), (9, 10, 3), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)] (by decide +kernel) j
theorem kill28496_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 5, 10), (3, 4, 5), (10, 5, 7), (7, 5, 6)]) : False :=
  fire d.n28496 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 10, 8), (9, 2, 3), (9, 3, 10), (8, 10, 7), (3, 5, 10), (3, 4, 5), (10, 5, 7), (7, 5, 6)] (by decide +kernel) j
theorem kill28496_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 5), (3, 5, 4), (10, 7, 5), (7, 6, 5)]) : False :=
  fire (flip d.n28496) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 10), (9, 3, 2), (9, 10, 3), (8, 7, 10), (3, 10, 5), (3, 5, 4), (10, 7, 5), (7, 6, 5)] (by decide +kernel) j
theorem kill29026_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 7, 8), (9, 10, 6), (9, 6, 7), (4, 5, 10), (10, 5, 6)]) : False :=
  fire d.n29026 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 10, 9), (2, 3, 4), (2, 4, 10), (9, 7, 8), (9, 10, 6), (9, 6, 7), (4, 5, 10), (10, 5, 6)] (by decide +kernel) j
theorem kill29026_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 7), (9, 6, 10), (9, 7, 6), (4, 10, 5), (10, 6, 5)]) : False :=
  fire (flip d.n29026) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 10), (2, 4, 3), (2, 10, 4), (9, 8, 7), (9, 6, 10), (9, 7, 6), (4, 10, 5), (10, 6, 5)] (by decide +kernel) j
theorem kill29143_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 10), (9, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)]) : False :=
  fire d.n29143 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 3, 9), (9, 6, 7), (9, 3, 10), (9, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)] (by decide +kernel) j
theorem kill29143_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 10, 3), (9, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)]) : False :=
  fire (flip d.n29143) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 3), (9, 7, 6), (9, 10, 3), (9, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)] (by decide +kernel) j
theorem kill29210_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 4, 9), (2, 3, 4), (9, 7, 8), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)]) : False :=
  fire d.n29210 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 8), (2, 4, 9), (2, 3, 4), (9, 7, 8), (9, 4, 10), (9, 10, 7), (4, 5, 10), (10, 6, 7), (10, 5, 6)] (by decide +kernel) j
theorem kill29210_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 4), (2, 4, 3), (9, 8, 7), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)]) : False :=
  fire (flip d.n29210) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 8, 9), (2, 9, 4), (2, 4, 3), (9, 8, 7), (9, 10, 4), (9, 7, 10), (4, 10, 5), (10, 7, 6), (10, 6, 5)] (by decide +kernel) j
theorem kill58615_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 10), (9, 10, 5), (9, 5, 6), (9, 6, 7), (3, 4, 10), (10, 4, 5)]) : False :=
  fire d.n58615 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 2, 9), (9, 7, 8), (9, 2, 3), (9, 3, 10), (9, 10, 5), (9, 5, 6), (9, 6, 7), (3, 4, 10), (10, 4, 5)] (by decide +kernel) j
theorem kill58615_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 10, 3), (9, 5, 10), (9, 6, 5), (9, 7, 6), (3, 10, 4), (10, 5, 4)]) : False :=
  fire (flip d.n58615) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 2), (9, 8, 7), (9, 3, 2), (9, 10, 3), (9, 5, 10), (9, 6, 5), (9, 7, 6), (3, 10, 4), (10, 5, 4)] (by decide +kernel) j
theorem kill60265_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 5, 7), (10, 3, 4), (10, 4, 5), (7, 5, 6)]) : False :=
  fire d.n60265 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 5, 7), (10, 3, 4), (10, 4, 5), (7, 5, 6)] (by decide +kernel) j
theorem kill60265_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 5), (10, 4, 3), (10, 5, 4), (7, 6, 5)]) : False :=
  fire (flip d.n60265) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 5), (10, 4, 3), (10, 5, 4), (7, 6, 5)] (by decide +kernel) j
theorem kill60275_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 6, 7), (10, 3, 5), (10, 5, 6), (3, 4, 5)]) : False :=
  fire d.n60275 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 3, 10), (10, 6, 7), (10, 3, 5), (10, 5, 6), (3, 4, 5)] (by decide +kernel) j
theorem kill60275_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 6), (10, 5, 3), (10, 6, 5), (3, 5, 4)]) : False :=
  fire (flip d.n60275) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 3), (10, 7, 6), (10, 5, 3), (10, 6, 5), (3, 5, 4)] (by decide +kernel) j
theorem kill60289_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 3), (1, 3, 10), (9, 10, 8), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)]) : False :=
  fire d.n60289 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 3), (1, 3, 10), (9, 10, 8), (8, 10, 7), (3, 4, 10), (10, 6, 7), (10, 4, 5), (10, 5, 6)] (by decide +kernel) j
theorem kill60289_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 3, 2), (1, 10, 3), (9, 8, 10), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)]) : False :=
  fire (flip d.n60289) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 3, 2), (1, 10, 3), (9, 8, 10), (8, 7, 10), (3, 10, 4), (10, 7, 6), (10, 5, 4), (10, 6, 5)] (by decide +kernel) j
theorem kill60301_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 8), (1, 10, 8), (1, 2, 9), (1, 9, 10), (8, 10, 7), (2, 3, 9), (9, 7, 10), (9, 6, 7), (9, 3, 4), (9, 4, 5), (9, 5, 6)]) : False :=
  fire d.n60301 (by decide +kernel) m [(0, 1, 8), (1, 10, 8), (1, 2, 9), (1, 9, 10), (8, 10, 7), (2, 3, 9), (9, 7, 10), (9, 6, 7), (9, 3, 4), (9, 4, 5), (9, 5, 6)] (by decide +kernel) j
theorem kill60301_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 8, 1), (1, 8, 10), (1, 9, 2), (1, 10, 9), (8, 7, 10), (2, 9, 3), (9, 10, 7), (9, 7, 6), (9, 4, 3), (9, 5, 4), (9, 6, 5)]) : False :=
  fire (flip d.n60301) (by decide +kernel) m [(0, 8, 1), (1, 8, 10), (1, 9, 2), (1, 10, 9), (8, 7, 10), (2, 9, 3), (9, 10, 7), (9, 7, 6), (9, 4, 3), (9, 5, 4), (9, 6, 5)] (by decide +kernel) j
theorem kill61360_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 6), (8, 6, 7), (2, 3, 10), (10, 4, 6), (10, 3, 4), (6, 4, 5)]) : False :=
  fire d.n61360 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 6), (8, 6, 7), (2, 3, 10), (10, 4, 6), (10, 3, 4), (6, 4, 5)] (by decide +kernel) j
theorem kill61360_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 6, 10), (8, 7, 6), (2, 10, 3), (10, 6, 4), (10, 4, 3), (6, 5, 4)]) : False :=
  fire (flip d.n61360) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 6, 10), (8, 7, 6), (2, 10, 3), (10, 6, 4), (10, 4, 3), (6, 5, 4)] (by decide +kernel) j
theorem kill61510_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 4, 10), (2, 3, 4), (10, 6, 7), (10, 4, 6), (4, 5, 6)]) : False :=
  fire d.n61510 (by decide +kernel) m [(0, 1, 9), (0, 9, 8), (1, 10, 9), (1, 2, 10), (9, 10, 8), (8, 10, 7), (2, 4, 10), (2, 3, 4), (10, 6, 7), (10, 4, 6), (4, 5, 6)] (by decide +kernel) j
theorem kill61510_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 4), (2, 4, 3), (10, 7, 6), (10, 6, 4), (4, 6, 5)]) : False :=
  fire (flip d.n61510) (by decide +kernel) m [(0, 9, 1), (0, 8, 9), (1, 9, 10), (1, 10, 2), (9, 8, 10), (8, 7, 10), (2, 10, 4), (2, 4, 3), (10, 7, 6), (10, 6, 4), (4, 6, 5)] (by decide +kernel) j
theorem kill61673_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 8), (1, 10, 8), (1, 2, 3), (1, 3, 9), (1, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)]) : False :=
  fire d.n61673 (by decide +kernel) m [(0, 1, 8), (1, 10, 8), (1, 2, 3), (1, 3, 9), (1, 9, 10), (8, 10, 7), (3, 4, 9), (9, 7, 10), (9, 6, 7), (9, 4, 5), (9, 5, 6)] (by decide +kernel) j
theorem kill61673_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 8, 1), (1, 8, 10), (1, 3, 2), (1, 9, 3), (1, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)]) : False :=
  fire (flip d.n61673) (by decide +kernel) m [(0, 8, 1), (1, 8, 10), (1, 3, 2), (1, 9, 3), (1, 10, 9), (8, 7, 10), (3, 9, 4), (9, 10, 7), (9, 7, 6), (9, 5, 4), (9, 6, 5)] (by decide +kernel) j
theorem kill61753_0 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 false f) (j : Jobs s f [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 10, 9), (2, 3, 10), (9, 10, 7), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)]) : False :=
  fire d.n61753 (by decide +kernel) m [(0, 1, 2), (0, 2, 9), (0, 9, 7), (0, 7, 8), (2, 10, 9), (2, 3, 10), (9, 10, 7), (7, 10, 6), (3, 4, 10), (10, 5, 6), (10, 4, 5)] (by decide +kernel) j
theorem kill61753_1 {t} (s : State 9 t) (d : Deny9 t) {f : I → I}
    (m : Motion 9 true f) (j : Jobs s f [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 10), (2, 10, 3), (9, 7, 10), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)]) : False :=
  fire (flip d.n61753) (by decide +kernel) m [(0, 2, 1), (0, 9, 2), (0, 7, 9), (0, 8, 7), (2, 9, 10), (2, 10, 3), (9, 7, 10), (7, 6, 10), (3, 10, 4), (10, 6, 5), (10, 5, 4)] (by decide +kernel) j
theorem motion256521129304 : Motion 9 false (Cert.unpack 11 256521129304) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282458553905 : Motion 9 false (Cert.unpack 11 282458553905) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258879076995 : Motion 9 false (Cert.unpack 11 258879076995) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284816501596 : Motion 9 false (Cert.unpack 11 284816501596) :=
  ⟨(Cert.perm 11 282458553905 282458553905 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254917724864 : Motion 9 true (Cert.unpack 11 254917724864) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280855149465 : Motion 9 true (Cert.unpack 11 280855149465) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257275672555 : Motion 9 true (Cert.unpack 11 257275672555) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283213097156 : Motion 9 true (Cert.unpack 11 283213097156) :=
  ⟨(Cert.perm 11 280855149465 280855149465 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254827694144 : Motion 9 false (Cert.unpack 11 254827694144) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280765118745 : Motion 9 false (Cert.unpack 11 280765118745) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257185641835 : Motion 9 false (Cert.unpack 11 257185641835) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283123066436 : Motion 9 false (Cert.unpack 11 283123066436) :=
  ⟨(Cert.perm 11 282222759145 280765118745 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255153519534 : Motion 9 true (Cert.unpack 11 255153519534) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281090944135 : Motion 9 true (Cert.unpack 11 281090944135) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257511467225 : Motion 9 true (Cert.unpack 11 257511467225) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283448891826 : Motion 9 true (Cert.unpack 11 283448891826) :=
  ⟨(Cert.perm 11 281090944135 281090944135 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254888104374 : Motion 9 false (Cert.unpack 11 254888104374) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280825528975 : Motion 9 false (Cert.unpack 11 280825528975) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257246052065 : Motion 9 false (Cert.unpack 11 257246052065) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283183476666 : Motion 9 false (Cert.unpack 11 283183476666) :=
  ⟨(Cert.perm 11 281986964475 280825528975 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255107955094 : Motion 9 false (Cert.unpack 11 255107955094) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281045379695 : Motion 9 false (Cert.unpack 11 281045379695) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257465902785 : Motion 9 false (Cert.unpack 11 257465902785) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283403327386 : Motion 9 false (Cert.unpack 11 283403327386) :=
  ⟨(Cert.perm 11 281751170795 281045379695 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255342300404 : Motion 9 false (Cert.unpack 11 255342300404) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281279725005 : Motion 9 false (Cert.unpack 11 281279725005) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257700248095 : Motion 9 false (Cert.unpack 11 257700248095) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283637672696 : Motion 9 false (Cert.unpack 11 283637672696) :=
  ⟨(Cert.perm 11 281515388005 281279725005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255577963404 : Motion 9 false (Cert.unpack 11 255577963404) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281515388005 : Motion 9 false (Cert.unpack 11 281515388005) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257935911095 : Motion 9 false (Cert.unpack 11 257935911095) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283873335696 : Motion 9 false (Cert.unpack 11 283873335696) :=
  ⟨(Cert.perm 11 281279725005 281515388005 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255813746194 : Motion 9 false (Cert.unpack 11 255813746194) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281751170795 : Motion 9 false (Cert.unpack 11 281751170795) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258171693885 : Motion 9 false (Cert.unpack 11 258171693885) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284109118486 : Motion 9 false (Cert.unpack 11 284109118486) :=
  ⟨(Cert.perm 11 281045379695 281751170795 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255389313214 : Motion 9 true (Cert.unpack 11 255389313214) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281326737815 : Motion 9 true (Cert.unpack 11 281326737815) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257747260905 : Motion 9 true (Cert.unpack 11 257747260905) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283684685506 : Motion 9 true (Cert.unpack 11 283684685506) :=
  ⟨(Cert.perm 11 281326737815 281326737815 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255625096004 : Motion 9 true (Cert.unpack 11 255625096004) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281562520605 : Motion 9 true (Cert.unpack 11 281562520605) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257983043695 : Motion 9 true (Cert.unpack 11 257983043695) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion283920468296 : Motion 9 true (Cert.unpack 11 283920468296) :=
  ⟨(Cert.perm 11 281562520605 281562520605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion255860759004 : Motion 9 true (Cert.unpack 11 255860759004) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281798183605 : Motion 9 true (Cert.unpack 11 281798183605) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258218706695 : Motion 9 true (Cert.unpack 11 258218706695) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284156131296 : Motion 9 true (Cert.unpack 11 284156131296) :=
  ⟨(Cert.perm 11 281798183605 281798183605 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256095104314 : Motion 9 true (Cert.unpack 11 256095104314) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282032528915 : Motion 9 true (Cert.unpack 11 282032528915) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258453052005 : Motion 9 true (Cert.unpack 11 258453052005) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284390476606 : Motion 9 true (Cert.unpack 11 284390476606) :=
  ⟨(Cert.perm 11 282032528915 282032528915 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256314955034 : Motion 9 true (Cert.unpack 11 256314955034) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282252379635 : Motion 9 true (Cert.unpack 11 282252379635) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258672902725 : Motion 9 true (Cert.unpack 11 258672902725) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284610327326 : Motion 9 true (Cert.unpack 11 284610327326) :=
  ⟨(Cert.perm 11 282252379635 282252379635 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256049539874 : Motion 9 false (Cert.unpack 11 256049539874) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion281986964475 : Motion 9 false (Cert.unpack 11 281986964475) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258407487565 : Motion 9 false (Cert.unpack 11 258407487565) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284344912166 : Motion 9 false (Cert.unpack 11 284344912166) :=
  ⟨(Cert.perm 11 280825528975 281986964475 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256375365264 : Motion 9 true (Cert.unpack 11 256375365264) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282312789865 : Motion 9 true (Cert.unpack 11 282312789865) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258733312955 : Motion 9 true (Cert.unpack 11 258733312955) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284670737556 : Motion 9 true (Cert.unpack 11 284670737556) :=
  ⟨(Cert.perm 11 282312789865 282312789865 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion256285334544 : Motion 9 false (Cert.unpack 11 256285334544) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282222759145 : Motion 9 false (Cert.unpack 11 282222759145) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion258643282235 : Motion 9 false (Cert.unpack 11 258643282235) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion284580706836 : Motion 9 false (Cert.unpack 11 284580706836) :=
  ⟨(Cert.perm 11 280765118745 282222759145 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion254681930104 : Motion 9 true (Cert.unpack 11 254681930104) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion280619354705 : Motion 9 true (Cert.unpack 11 280619354705) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion257039877795 : Motion 9 true (Cert.unpack 11 257039877795) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
theorem motion282977302396 : Motion 9 true (Cert.unpack 11 282977302396) :=
  ⟨(Cert.perm 11 280619354705 280619354705 (by decide +kernel) (by decide +kernel)), (by decide +kernel), (by decide +kernel)⟩
end DiskCover.Plantri.FixedRim.Eleven
