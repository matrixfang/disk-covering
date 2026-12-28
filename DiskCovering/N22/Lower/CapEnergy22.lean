import DiskCovering.N22.Lower.SumPairs22
import DiskCovering.N22.Lower.Boundary22

namespace DiskCover.TwentyTwo.Stress
open Energy
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
def cost (v : ℕ → ℝ × ℝ) := net0 v + net1 v + net2 v + net3 v + net4 v + net5 v + net6 v + net7 v + net8 v + net9 v + net10 v + net11 v + net12 v
def budget (u : ℕ → ℝ) := quad0 u + quad1 u + quad2 u + quad3 u + quad4 u + quad5 u + quad6 u + quad7 u + quad8 u + quad9 u + quad10 u + quad11 u + quad12 u
def slack (u : ℕ → ℝ) := rem0 u + rem1 u + rem2 u + rem3 u + rem4 u + rem5 u + rem6 u + rem7 u + rem8 u + rem9 u + rem10 u + rem11 u + rem12 u
def totalRad (u : ℕ → ℝ) := radial (u 0) + radial (u 1) + radial (u 2) + radial (u 3) + radial (u 4) + radial (u 5) + radial (u 6) + radial (u 7) + radial (u 8) + radial (u 9) + radial (u 10) + radial (u 11) + radial (u 12) + radial (u 13)
def shiftSq (u : ℕ → ℝ) := (u 0)^2 + (u 1)^2 + (u 2)^2 + (u 3)^2 + (u 4)^2 + (u 5)^2 + (u 6)^2 + (u 7)^2 + (u 8)^2 + (u 9)^2 + (u 10)^2 + (u 11)^2 + (u 12)^2 + (u 13)^2

theorem quadEnergy (u : ℕ → ℝ) (h : u 0=0) :
    budget u = energy u Boundary0 + 20000*shiftSq u := by
  unfold budget quad0 quad1 quad2 quad3 quad4 quad5 quad6 quad7 quad8 quad9 quad10 quad11 quad12 shiftSq
  simp only [Boundary0,energy,fan,Nat.reduceAdd,Int.cast_neg,Int.cast_ofNat,h]
  ring

theorem slackEnergy (u : ℕ → ℝ) :
    slack u = 3840429441*totalRad u - 13000*shiftSq u := by
  unfold slack rem0 rem1 rem2 rem3 rem4 rem5 rem6 rem7 rem8 rem9 rem10 rem11 rem12 totalRad shiftSq
  ring

end
end DiskCover.TwentyTwo.Stress
