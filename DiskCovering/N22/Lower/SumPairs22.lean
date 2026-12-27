import DiskCovering.N22.Lower.Window22
import Mathlib.Tactic.LinearCombination

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
theorem dist2_comm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by unfold dist2; ring
def net0 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 0) (v 1) + 599524521*dist2 (v 0) (v 2) + 405663920*dist2 (v 0) (v 3) + 205647359*dist2 (v 0) (v 4) + 183302814*dist2 (v 0) (v 5) + 138354829*dist2 (v 0) (v 6) + 134572749*dist2 (v 0) (v 7) + 138354829*dist2 (v 0) (v 8) + 144331945*dist2 (v 0) (v 9) + 205647359*dist2 (v 0) (v 10) + 237584868*dist2 (v 0) (v 11) + 599524521*dist2 (v 0) (v 12) + 5078898448*dist2 (v 0) (v 13)
def quad0 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 0-u 1)^2 + (353239847:ℝ)*(u 0-u 2)^2 + (77887472:ℝ)*(u 0-u 3)^2 + (-62640186:ℝ)*(u 0-u 4)^2 + (-124132666:ℝ)*(u 0-u 5)^2 + (-130828327:ℝ)*(u 0-u 6)^2 + (-134572749:ℝ)*(u 0-u 7)^2 + (-130828327:ℝ)*(u 0-u 8)^2 + (-104712827:ℝ)*(u 0-u 9)^2 + (-62640186:ℝ)*(u 0-u 10)^2 + (30030727:ℝ)*(u 0-u 11)^2 + (353239847:ℝ)*(u 0-u 12)^2 + (4447591370:ℝ)*(u 0-u 13)^2
def rem0 (u : ℕ → ℝ) := 449737204*(radial (u 0)+radial (u 1))+(2226430724:ℝ)*(turn (u 1)-turn (u 0))-1000*((u 0)^2+(u 1)^2) + 225727214*(radial (u 0)+radial (u 2))+(468727145:ℝ)*(turn (u 2)-turn (u 0))-1000*((u 0)^2+(u 2)^2) + 295677363*(radial (u 0)+radial (u 3))+(390469137:ℝ)*(turn (u 3)-turn (u 0))-1000*((u 0)^2+(u 3)^2) + 251408319*(radial (u 0)+radial (u 4))+(200491350:ℝ)*(turn (u 4)-turn (u 0))-1000*((u 0)^2+(u 4)^2) + 290260394*(radial (u 0)+radial (u 5))+(148862430:ℝ)*(turn (u 5)-turn (u 0))-1000*((u 0)^2+(u 5)^2) + 263008341*(radial (u 0)+radial (u 6))+(60029911:ℝ)*(turn (u 6)-turn (u 0))-1000*((u 0)^2+(u 6)^2) + 268976325*(radial (u 0)+radial (u 7))+(6747986:ℝ)*(turn (u 7)-turn (u 0))-1000*((u 0)^2+(u 7)^2) + 263008341*(radial (u 0)+radial (u 8))+(-60029911:ℝ)*(turn (u 8)-turn (u 0))-1000*((u 0)^2+(u 8)^2) + 239866740*(radial (u 0)+radial (u 9))+(-108188889:ℝ)*(turn (u 9)-turn (u 0))-1000*((u 0)^2+(u 9)^2) + 251408319*(radial (u 0)+radial (u 10))+(-200491350:ℝ)*(turn (u 10)-turn (u 0))-1000*((u 0)^2+(u 10)^2) + 196398596*(radial (u 0)+radial (u 11))+(-233987715:ℝ)*(turn (u 11)-turn (u 0))-1000*((u 0)^2+(u 11)^2) + 225727214*(radial (u 0)+radial (u 12))+(-468727145:ℝ)*(turn (u 12)-turn (u 0))-1000*((u 0)^2+(u 12)^2) + 619225071*(radial (u 0)+radial (u 13))+(-2430333673:ℝ)*(turn (u 13)-turn (u 0))-1000*((u 0)^2+(u 13)^2)

theorem row0 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad0 u + rem0 u ≤ net0 (fun i => motion (phase t i) (u i)) := by
  have p1 : phase t 1 + (if (1:ℕ) < 0 then 2*π else 0) - phase t 0 = 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z1 := a 0 1 (by decide) (by decide)
  rw [p1] at z1
  have g1 := gap1_0 (phase t 0) (u 0) (u 1) z1.1 (by simpa only [show ((↑(if (1:ℕ) < 0 then 1+14-0 else 1-0):ℕ):ℝ) = 1 by norm_num] using z1.2)
  rw [moved (u:=u) p1] at g1
  have p2 : phase t 2 + (if (2:ℕ) < 0 then 2*π else 0) - phase t 0 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z2 := a 0 2 (by decide) (by decide)
  rw [p2] at z2
  have g2 := gap2_0 (phase t 0) (u 0) (u 2) z2.1 (by simpa only [show ((↑(if (2:ℕ) < 0 then 2+14-0 else 2-0):ℕ):ℝ) = 2 by norm_num] using z2.2)
  rw [moved (u:=u) p2] at g2
  have p3 : phase t 3 + (if (3:ℕ) < 0 then 2*π else 0) - phase t 0 = tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z3 := a 0 3 (by decide) (by decide)
  rw [p3] at z3
  have g3 := gap3_0 (phase t 0) (u 0) (u 3) z3.1 (by simpa only [show ((↑(if (3:ℕ) < 0 then 3+14-0 else 3-0):ℕ):ℝ) = 3 by norm_num] using z3.2)
  rw [moved (u:=u) p3] at g3
  have p4 : phase t 4 + (if (4:ℕ) < 0 then 2*π else 0) - phase t 0 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z4 := a 0 4 (by decide) (by decide)
  rw [p4] at z4
  have g4 := gap4_0 (phase t 0) (u 0) (u 4) z4.1 (by simpa only [show ((↑(if (4:ℕ) < 0 then 4+14-0 else 4-0):ℕ):ℝ) = 4 by norm_num] using z4.2)
  rw [moved (u:=u) p4] at g4
  have p5 : phase t 5 + (if (5:ℕ) < 0 then 2*π else 0) - phase t 0 = (2:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z5 := a 0 5 (by decide) (by decide)
  rw [p5] at z5
  have g5 := gap5_0 (phase t 0) (u 0) (u 5) z5.1 (by simpa only [show ((↑(if (5:ℕ) < 0 then 5+14-0 else 5-0):ℕ):ℝ) = 5 by norm_num] using z5.2)
  rw [moved (u:=u) p5] at g5
  have p6 : phase t 6 + (if (6:ℕ) < 0 then 2*π else 0) - phase t 0 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z6 := a 0 6 (by decide) (by decide)
  rw [p6] at z6
  have g6 := gap6_0 (phase t 0) (u 0) (u 6) z6.1 (by simpa only [show ((↑(if (6:ℕ) < 0 then 6+14-0 else 6-0):ℕ):ℝ) = 6 by norm_num] using z6.2)
  rw [moved (u:=u) p6] at g6
  have p7 : phase t 7 + (if (7:ℕ) < 0 then 2*π else 0) - phase t 0 = (3:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z7 := a 0 7 (by decide) (by decide)
  rw [p7] at z7
  have g7 := gap7_0 (phase t 0) (u 0) (u 7) z7.1 (by simpa only [show ((↑(if (7:ℕ) < 0 then 7+14-0 else 7-0):ℕ):ℝ) = 7 by norm_num] using z7.2)
  rw [moved (u:=u) p7] at g7
  have p8 : phase t 0 + (if (0:ℕ) < 8 then 2*π else 0) - phase t 8 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 8 0 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap6_0 (phase t 8) (u 8) (u 0) z8.1 (by simpa only [show ((↑(if (0:ℕ) < 8 then 0+14-8 else 0-8):ℕ):ℝ) = 6 by norm_num] using z8.2)
  rw [moved (u:=u) p8,dist2_comm] at g8
  have p9 : phase t 0 + (if (0:ℕ) < 9 then 2*π else 0) - phase t 9 = (3:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 9 0 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap5_1 (phase t 9) (u 9) (u 0) z9.1 (by simpa only [show ((↑(if (0:ℕ) < 9 then 0+14-9 else 0-9):ℕ):ℝ) = 5 by norm_num] using z9.2)
  rw [moved (u:=u) p9,dist2_comm] at g9
  have p10 : phase t 0 + (if (0:ℕ) < 10 then 2*π else 0) - phase t 10 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 10 0 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap4_0 (phase t 10) (u 10) (u 0) z10.1 (by simpa only [show ((↑(if (0:ℕ) < 10 then 0+14-10 else 0-10):ℕ):ℝ) = 4 by norm_num] using z10.2)
  rw [moved (u:=u) p10,dist2_comm] at g10
  have p11 : phase t 0 + (if (0:ℕ) < 11 then 2*π else 0) - phase t 11 = (2:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 11 0 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap3_1 (phase t 11) (u 11) (u 0) z11.1 (by simpa only [show ((↑(if (0:ℕ) < 11 then 0+14-11 else 0-11):ℕ):ℝ) = 3 by norm_num] using z11.2)
  rw [moved (u:=u) p11,dist2_comm] at g11
  have p12 : phase t 0 + (if (0:ℕ) < 12 then 2*π else 0) - phase t 12 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 12 0 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap2_0 (phase t 12) (u 12) (u 0) z12.1 (by simpa only [show ((↑(if (0:ℕ) < 12 then 0+14-12 else 0-12):ℕ):ℝ) = 2 by norm_num] using z12.2)
  rw [moved (u:=u) p12,dist2_comm] at g12
  have p13 : phase t 0 + (if (0:ℕ) < 13 then 2*π else 0) - phase t 13 = tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 13 0 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap1_1 (phase t 13) (u 13) (u 0) z13.1 (by simpa only [show ((↑(if (0:ℕ) < 13 then 0+14-13 else 0-13):ℕ):ℝ) = 1 by norm_num] using z13.2)
  rw [moved (u:=u) p13,dist2_comm] at g13
  unfold quad0 rem0 net0
  linear_combination g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net1 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 1) (v 2) + 599524521*dist2 (v 1) (v 3) + 237584868*dist2 (v 1) (v 4) + 205647359*dist2 (v 1) (v 5) + 144331945*dist2 (v 1) (v 6) + 138354829*dist2 (v 1) (v 7) + 134572749*dist2 (v 1) (v 8) + 138354829*dist2 (v 1) (v 9) + 183302814*dist2 (v 1) (v 10) + 205647359*dist2 (v 1) (v 11) + 405663920*dist2 (v 1) (v 12) + 599524521*dist2 (v 1) (v 13)
def quad1 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 1-u 2)^2 + (353239847:ℝ)*(u 1-u 3)^2 + (30030727:ℝ)*(u 1-u 4)^2 + (-62640186:ℝ)*(u 1-u 5)^2 + (-104712827:ℝ)*(u 1-u 6)^2 + (-130828327:ℝ)*(u 1-u 7)^2 + (-134572749:ℝ)*(u 1-u 8)^2 + (-130828327:ℝ)*(u 1-u 9)^2 + (-124132666:ℝ)*(u 1-u 10)^2 + (-62640186:ℝ)*(u 1-u 11)^2 + (77887472:ℝ)*(u 1-u 12)^2 + (353239847:ℝ)*(u 1-u 13)^2
def rem1 (u : ℕ → ℝ) := 619225071*(radial (u 1)+radial (u 2))+(2430333673:ℝ)*(turn (u 2)-turn (u 1))-1000*((u 1)^2+(u 2)^2) + 225727214*(radial (u 1)+radial (u 3))+(468727145:ℝ)*(turn (u 3)-turn (u 1))-1000*((u 1)^2+(u 3)^2) + 196398596*(radial (u 1)+radial (u 4))+(233987715:ℝ)*(turn (u 4)-turn (u 1))-1000*((u 1)^2+(u 4)^2) + 251408319*(radial (u 1)+radial (u 5))+(200491350:ℝ)*(turn (u 5)-turn (u 1))-1000*((u 1)^2+(u 5)^2) + 239866740*(radial (u 1)+radial (u 6))+(108188889:ℝ)*(turn (u 6)-turn (u 1))-1000*((u 1)^2+(u 6)^2) + 263008341*(radial (u 1)+radial (u 7))+(60029911:ℝ)*(turn (u 7)-turn (u 1))-1000*((u 1)^2+(u 7)^2) + 268976325*(radial (u 1)+radial (u 8))+(-6747986:ℝ)*(turn (u 8)-turn (u 1))-1000*((u 1)^2+(u 8)^2) + 263008341*(radial (u 1)+radial (u 9))+(-60029911:ℝ)*(turn (u 9)-turn (u 1))-1000*((u 1)^2+(u 9)^2) + 290260394*(radial (u 1)+radial (u 10))+(-148862430:ℝ)*(turn (u 10)-turn (u 1))-1000*((u 1)^2+(u 10)^2) + 251408319*(radial (u 1)+radial (u 11))+(-200491350:ℝ)*(turn (u 11)-turn (u 1))-1000*((u 1)^2+(u 11)^2) + 295677363*(radial (u 1)+radial (u 12))+(-390469137:ℝ)*(turn (u 12)-turn (u 1))-1000*((u 1)^2+(u 12)^2) + 225727214*(radial (u 1)+radial (u 13))+(-468727145:ℝ)*(turn (u 13)-turn (u 1))-1000*((u 1)^2+(u 13)^2)

theorem row1 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad1 u + rem1 u ≤ net1 (fun i => motion (phase t i) (u i)) := by
  have p2 : phase t 2 + (if (2:ℕ) < 1 then 2*π else 0) - phase t 1 = tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z2 := a 1 2 (by decide) (by decide)
  rw [p2] at z2
  have g2 := gap1_1 (phase t 1) (u 1) (u 2) z2.1 (by simpa only [show ((↑(if (2:ℕ) < 1 then 2+14-1 else 2-1):ℕ):ℝ) = 1 by norm_num] using z2.2)
  rw [moved (u:=u) p2] at g2
  have p3 : phase t 3 + (if (3:ℕ) < 1 then 2*π else 0) - phase t 1 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z3 := a 1 3 (by decide) (by decide)
  rw [p3] at z3
  have g3 := gap2_0 (phase t 1) (u 1) (u 3) z3.1 (by simpa only [show ((↑(if (3:ℕ) < 1 then 3+14-1 else 3-1):ℕ):ℝ) = 2 by norm_num] using z3.2)
  rw [moved (u:=u) p3] at g3
  have p4 : phase t 4 + (if (4:ℕ) < 1 then 2*π else 0) - phase t 1 = (2:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z4 := a 1 4 (by decide) (by decide)
  rw [p4] at z4
  have g4 := gap3_1 (phase t 1) (u 1) (u 4) z4.1 (by simpa only [show ((↑(if (4:ℕ) < 1 then 4+14-1 else 4-1):ℕ):ℝ) = 3 by norm_num] using z4.2)
  rw [moved (u:=u) p4] at g4
  have p5 : phase t 5 + (if (5:ℕ) < 1 then 2*π else 0) - phase t 1 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z5 := a 1 5 (by decide) (by decide)
  rw [p5] at z5
  have g5 := gap4_0 (phase t 1) (u 1) (u 5) z5.1 (by simpa only [show ((↑(if (5:ℕ) < 1 then 5+14-1 else 5-1):ℕ):ℝ) = 4 by norm_num] using z5.2)
  rw [moved (u:=u) p5] at g5
  have p6 : phase t 6 + (if (6:ℕ) < 1 then 2*π else 0) - phase t 1 = (3:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z6 := a 1 6 (by decide) (by decide)
  rw [p6] at z6
  have g6 := gap5_1 (phase t 1) (u 1) (u 6) z6.1 (by simpa only [show ((↑(if (6:ℕ) < 1 then 6+14-1 else 6-1):ℕ):ℝ) = 5 by norm_num] using z6.2)
  rw [moved (u:=u) p6] at g6
  have p7 : phase t 7 + (if (7:ℕ) < 1 then 2*π else 0) - phase t 1 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z7 := a 1 7 (by decide) (by decide)
  rw [p7] at z7
  have g7 := gap6_0 (phase t 1) (u 1) (u 7) z7.1 (by simpa only [show ((↑(if (7:ℕ) < 1 then 7+14-1 else 7-1):ℕ):ℝ) = 6 by norm_num] using z7.2)
  rw [moved (u:=u) p7] at g7
  have p8 : phase t 1 + (if (1:ℕ) < 8 then 2*π else 0) - phase t 8 = (3:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 8 1 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap7_0 (phase t 8) (u 8) (u 1) z8.1 (by simpa only [show ((↑(if (1:ℕ) < 8 then 1+14-8 else 1-8):ℕ):ℝ) = 7 by norm_num] using z8.2)
  rw [moved (u:=u) p8,dist2_comm] at g8
  have p9 : phase t 1 + (if (1:ℕ) < 9 then 2*π else 0) - phase t 9 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 9 1 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap6_0 (phase t 9) (u 9) (u 1) z9.1 (by simpa only [show ((↑(if (1:ℕ) < 9 then 1+14-9 else 1-9):ℕ):ℝ) = 6 by norm_num] using z9.2)
  rw [moved (u:=u) p9,dist2_comm] at g9
  have p10 : phase t 1 + (if (1:ℕ) < 10 then 2*π else 0) - phase t 10 = (2:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 10 1 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap5_0 (phase t 10) (u 10) (u 1) z10.1 (by simpa only [show ((↑(if (1:ℕ) < 10 then 1+14-10 else 1-10):ℕ):ℝ) = 5 by norm_num] using z10.2)
  rw [moved (u:=u) p10,dist2_comm] at g10
  have p11 : phase t 1 + (if (1:ℕ) < 11 then 2*π else 0) - phase t 11 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 11 1 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap4_0 (phase t 11) (u 11) (u 1) z11.1 (by simpa only [show ((↑(if (1:ℕ) < 11 then 1+14-11 else 1-11):ℕ):ℝ) = 4 by norm_num] using z11.2)
  rw [moved (u:=u) p11,dist2_comm] at g11
  have p12 : phase t 1 + (if (1:ℕ) < 12 then 2*π else 0) - phase t 12 = tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 12 1 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap3_0 (phase t 12) (u 12) (u 1) z12.1 (by simpa only [show ((↑(if (1:ℕ) < 12 then 1+14-12 else 1-12):ℕ):ℝ) = 3 by norm_num] using z12.2)
  rw [moved (u:=u) p12,dist2_comm] at g12
  have p13 : phase t 1 + (if (1:ℕ) < 13 then 2*π else 0) - phase t 13 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 13 1 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap2_0 (phase t 13) (u 13) (u 1) z13.1 (by simpa only [show ((↑(if (1:ℕ) < 13 then 1+14-13 else 1-13):ℕ):ℝ) = 2 by norm_num] using z13.2)
  rw [moved (u:=u) p13,dist2_comm] at g13
  unfold quad1 rem1 net1
  linear_combination g2 + g3 + g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net2 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 2) (v 3) + 599524521*dist2 (v 2) (v 4) + 405663920*dist2 (v 2) (v 5) + 205647359*dist2 (v 2) (v 6) + 183302814*dist2 (v 2) (v 7) + 138354829*dist2 (v 2) (v 8) + 134572749*dist2 (v 2) (v 9) + 138354829*dist2 (v 2) (v 10) + 144331945*dist2 (v 2) (v 11) + 205647359*dist2 (v 2) (v 12) + 237584868*dist2 (v 2) (v 13)
def quad2 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 2-u 3)^2 + (353239847:ℝ)*(u 2-u 4)^2 + (77887472:ℝ)*(u 2-u 5)^2 + (-62640186:ℝ)*(u 2-u 6)^2 + (-124132666:ℝ)*(u 2-u 7)^2 + (-130828327:ℝ)*(u 2-u 8)^2 + (-134572749:ℝ)*(u 2-u 9)^2 + (-130828327:ℝ)*(u 2-u 10)^2 + (-104712827:ℝ)*(u 2-u 11)^2 + (-62640186:ℝ)*(u 2-u 12)^2 + (30030727:ℝ)*(u 2-u 13)^2
def rem2 (u : ℕ → ℝ) := 449737204*(radial (u 2)+radial (u 3))+(2226430724:ℝ)*(turn (u 3)-turn (u 2))-1000*((u 2)^2+(u 3)^2) + 225727214*(radial (u 2)+radial (u 4))+(468727145:ℝ)*(turn (u 4)-turn (u 2))-1000*((u 2)^2+(u 4)^2) + 295677363*(radial (u 2)+radial (u 5))+(390469137:ℝ)*(turn (u 5)-turn (u 2))-1000*((u 2)^2+(u 5)^2) + 251408319*(radial (u 2)+radial (u 6))+(200491350:ℝ)*(turn (u 6)-turn (u 2))-1000*((u 2)^2+(u 6)^2) + 290260394*(radial (u 2)+radial (u 7))+(148862430:ℝ)*(turn (u 7)-turn (u 2))-1000*((u 2)^2+(u 7)^2) + 263008341*(radial (u 2)+radial (u 8))+(60029911:ℝ)*(turn (u 8)-turn (u 2))-1000*((u 2)^2+(u 8)^2) + 268976325*(radial (u 2)+radial (u 9))+(6747986:ℝ)*(turn (u 9)-turn (u 2))-1000*((u 2)^2+(u 9)^2) + 263008341*(radial (u 2)+radial (u 10))+(-60029911:ℝ)*(turn (u 10)-turn (u 2))-1000*((u 2)^2+(u 10)^2) + 239866740*(radial (u 2)+radial (u 11))+(-108188889:ℝ)*(turn (u 11)-turn (u 2))-1000*((u 2)^2+(u 11)^2) + 251408319*(radial (u 2)+radial (u 12))+(-200491350:ℝ)*(turn (u 12)-turn (u 2))-1000*((u 2)^2+(u 12)^2) + 196398596*(radial (u 2)+radial (u 13))+(-233987715:ℝ)*(turn (u 13)-turn (u 2))-1000*((u 2)^2+(u 13)^2)

theorem row2 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad2 u + rem2 u ≤ net2 (fun i => motion (phase t i) (u i)) := by
  have p3 : phase t 3 + (if (3:ℕ) < 2 then 2*π else 0) - phase t 2 = 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z3 := a 2 3 (by decide) (by decide)
  rw [p3] at z3
  have g3 := gap1_0 (phase t 2) (u 2) (u 3) z3.1 (by simpa only [show ((↑(if (3:ℕ) < 2 then 3+14-2 else 3-2):ℕ):ℝ) = 1 by norm_num] using z3.2)
  rw [moved (u:=u) p3] at g3
  have p4 : phase t 4 + (if (4:ℕ) < 2 then 2*π else 0) - phase t 2 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z4 := a 2 4 (by decide) (by decide)
  rw [p4] at z4
  have g4 := gap2_0 (phase t 2) (u 2) (u 4) z4.1 (by simpa only [show ((↑(if (4:ℕ) < 2 then 4+14-2 else 4-2):ℕ):ℝ) = 2 by norm_num] using z4.2)
  rw [moved (u:=u) p4] at g4
  have p5 : phase t 5 + (if (5:ℕ) < 2 then 2*π else 0) - phase t 2 = tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z5 := a 2 5 (by decide) (by decide)
  rw [p5] at z5
  have g5 := gap3_0 (phase t 2) (u 2) (u 5) z5.1 (by simpa only [show ((↑(if (5:ℕ) < 2 then 5+14-2 else 5-2):ℕ):ℝ) = 3 by norm_num] using z5.2)
  rw [moved (u:=u) p5] at g5
  have p6 : phase t 6 + (if (6:ℕ) < 2 then 2*π else 0) - phase t 2 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z6 := a 2 6 (by decide) (by decide)
  rw [p6] at z6
  have g6 := gap4_0 (phase t 2) (u 2) (u 6) z6.1 (by simpa only [show ((↑(if (6:ℕ) < 2 then 6+14-2 else 6-2):ℕ):ℝ) = 4 by norm_num] using z6.2)
  rw [moved (u:=u) p6] at g6
  have p7 : phase t 7 + (if (7:ℕ) < 2 then 2*π else 0) - phase t 2 = (2:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z7 := a 2 7 (by decide) (by decide)
  rw [p7] at z7
  have g7 := gap5_0 (phase t 2) (u 2) (u 7) z7.1 (by simpa only [show ((↑(if (7:ℕ) < 2 then 7+14-2 else 7-2):ℕ):ℝ) = 5 by norm_num] using z7.2)
  rw [moved (u:=u) p7] at g7
  have p8 : phase t 8 + (if (8:ℕ) < 2 then 2*π else 0) - phase t 2 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 2 8 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap6_0 (phase t 2) (u 2) (u 8) z8.1 (by simpa only [show ((↑(if (8:ℕ) < 2 then 8+14-2 else 8-2):ℕ):ℝ) = 6 by norm_num] using z8.2)
  rw [moved (u:=u) p8] at g8
  have p9 : phase t 9 + (if (9:ℕ) < 2 then 2*π else 0) - phase t 2 = (3:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 2 9 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap7_0 (phase t 2) (u 2) (u 9) z9.1 (by simpa only [show ((↑(if (9:ℕ) < 2 then 9+14-2 else 9-2):ℕ):ℝ) = 7 by norm_num] using z9.2)
  rw [moved (u:=u) p9] at g9
  have p10 : phase t 2 + (if (2:ℕ) < 10 then 2*π else 0) - phase t 10 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 10 2 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap6_0 (phase t 10) (u 10) (u 2) z10.1 (by simpa only [show ((↑(if (2:ℕ) < 10 then 2+14-10 else 2-10):ℕ):ℝ) = 6 by norm_num] using z10.2)
  rw [moved (u:=u) p10,dist2_comm] at g10
  have p11 : phase t 2 + (if (2:ℕ) < 11 then 2*π else 0) - phase t 11 = (3:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 11 2 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap5_1 (phase t 11) (u 11) (u 2) z11.1 (by simpa only [show ((↑(if (2:ℕ) < 11 then 2+14-11 else 2-11):ℕ):ℝ) = 5 by norm_num] using z11.2)
  rw [moved (u:=u) p11,dist2_comm] at g11
  have p12 : phase t 2 + (if (2:ℕ) < 12 then 2*π else 0) - phase t 12 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 12 2 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap4_0 (phase t 12) (u 12) (u 2) z12.1 (by simpa only [show ((↑(if (2:ℕ) < 12 then 2+14-12 else 2-12):ℕ):ℝ) = 4 by norm_num] using z12.2)
  rw [moved (u:=u) p12,dist2_comm] at g12
  have p13 : phase t 2 + (if (2:ℕ) < 13 then 2*π else 0) - phase t 13 = (2:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 13 2 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap3_1 (phase t 13) (u 13) (u 2) z13.1 (by simpa only [show ((↑(if (2:ℕ) < 13 then 2+14-13 else 2-13):ℕ):ℝ) = 3 by norm_num] using z13.2)
  rw [moved (u:=u) p13,dist2_comm] at g13
  unfold quad2 rem2 net2
  linear_combination g3 + g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net3 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 3) (v 4) + 599524521*dist2 (v 3) (v 5) + 237584868*dist2 (v 3) (v 6) + 205647359*dist2 (v 3) (v 7) + 144331945*dist2 (v 3) (v 8) + 138354829*dist2 (v 3) (v 9) + 134572749*dist2 (v 3) (v 10) + 138354829*dist2 (v 3) (v 11) + 183302814*dist2 (v 3) (v 12) + 205647359*dist2 (v 3) (v 13)
def quad3 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 3-u 4)^2 + (353239847:ℝ)*(u 3-u 5)^2 + (30030727:ℝ)*(u 3-u 6)^2 + (-62640186:ℝ)*(u 3-u 7)^2 + (-104712827:ℝ)*(u 3-u 8)^2 + (-130828327:ℝ)*(u 3-u 9)^2 + (-134572749:ℝ)*(u 3-u 10)^2 + (-130828327:ℝ)*(u 3-u 11)^2 + (-124132666:ℝ)*(u 3-u 12)^2 + (-62640186:ℝ)*(u 3-u 13)^2
def rem3 (u : ℕ → ℝ) := 619225071*(radial (u 3)+radial (u 4))+(2430333673:ℝ)*(turn (u 4)-turn (u 3))-1000*((u 3)^2+(u 4)^2) + 225727214*(radial (u 3)+radial (u 5))+(468727145:ℝ)*(turn (u 5)-turn (u 3))-1000*((u 3)^2+(u 5)^2) + 196398596*(radial (u 3)+radial (u 6))+(233987715:ℝ)*(turn (u 6)-turn (u 3))-1000*((u 3)^2+(u 6)^2) + 251408319*(radial (u 3)+radial (u 7))+(200491350:ℝ)*(turn (u 7)-turn (u 3))-1000*((u 3)^2+(u 7)^2) + 239866740*(radial (u 3)+radial (u 8))+(108188889:ℝ)*(turn (u 8)-turn (u 3))-1000*((u 3)^2+(u 8)^2) + 263008341*(radial (u 3)+radial (u 9))+(60029911:ℝ)*(turn (u 9)-turn (u 3))-1000*((u 3)^2+(u 9)^2) + 268976325*(radial (u 3)+radial (u 10))+(-6747986:ℝ)*(turn (u 10)-turn (u 3))-1000*((u 3)^2+(u 10)^2) + 263008341*(radial (u 3)+radial (u 11))+(-60029911:ℝ)*(turn (u 11)-turn (u 3))-1000*((u 3)^2+(u 11)^2) + 290260394*(radial (u 3)+radial (u 12))+(-148862430:ℝ)*(turn (u 12)-turn (u 3))-1000*((u 3)^2+(u 12)^2) + 251408319*(radial (u 3)+radial (u 13))+(-200491350:ℝ)*(turn (u 13)-turn (u 3))-1000*((u 3)^2+(u 13)^2)

theorem row3 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad3 u + rem3 u ≤ net3 (fun i => motion (phase t i) (u i)) := by
  have p4 : phase t 4 + (if (4:ℕ) < 3 then 2*π else 0) - phase t 3 = tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z4 := a 3 4 (by decide) (by decide)
  rw [p4] at z4
  have g4 := gap1_1 (phase t 3) (u 3) (u 4) z4.1 (by simpa only [show ((↑(if (4:ℕ) < 3 then 4+14-3 else 4-3):ℕ):ℝ) = 1 by norm_num] using z4.2)
  rw [moved (u:=u) p4] at g4
  have p5 : phase t 5 + (if (5:ℕ) < 3 then 2*π else 0) - phase t 3 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z5 := a 3 5 (by decide) (by decide)
  rw [p5] at z5
  have g5 := gap2_0 (phase t 3) (u 3) (u 5) z5.1 (by simpa only [show ((↑(if (5:ℕ) < 3 then 5+14-3 else 5-3):ℕ):ℝ) = 2 by norm_num] using z5.2)
  rw [moved (u:=u) p5] at g5
  have p6 : phase t 6 + (if (6:ℕ) < 3 then 2*π else 0) - phase t 3 = (2:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z6 := a 3 6 (by decide) (by decide)
  rw [p6] at z6
  have g6 := gap3_1 (phase t 3) (u 3) (u 6) z6.1 (by simpa only [show ((↑(if (6:ℕ) < 3 then 6+14-3 else 6-3):ℕ):ℝ) = 3 by norm_num] using z6.2)
  rw [moved (u:=u) p6] at g6
  have p7 : phase t 7 + (if (7:ℕ) < 3 then 2*π else 0) - phase t 3 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z7 := a 3 7 (by decide) (by decide)
  rw [p7] at z7
  have g7 := gap4_0 (phase t 3) (u 3) (u 7) z7.1 (by simpa only [show ((↑(if (7:ℕ) < 3 then 7+14-3 else 7-3):ℕ):ℝ) = 4 by norm_num] using z7.2)
  rw [moved (u:=u) p7] at g7
  have p8 : phase t 8 + (if (8:ℕ) < 3 then 2*π else 0) - phase t 3 = (3:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 3 8 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap5_1 (phase t 3) (u 3) (u 8) z8.1 (by simpa only [show ((↑(if (8:ℕ) < 3 then 8+14-3 else 8-3):ℕ):ℝ) = 5 by norm_num] using z8.2)
  rw [moved (u:=u) p8] at g8
  have p9 : phase t 9 + (if (9:ℕ) < 3 then 2*π else 0) - phase t 3 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 3 9 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap6_0 (phase t 3) (u 3) (u 9) z9.1 (by simpa only [show ((↑(if (9:ℕ) < 3 then 9+14-3 else 9-3):ℕ):ℝ) = 6 by norm_num] using z9.2)
  rw [moved (u:=u) p9] at g9
  have p10 : phase t 3 + (if (3:ℕ) < 10 then 2*π else 0) - phase t 10 = (3:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 10 3 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap7_0 (phase t 10) (u 10) (u 3) z10.1 (by simpa only [show ((↑(if (3:ℕ) < 10 then 3+14-10 else 3-10):ℕ):ℝ) = 7 by norm_num] using z10.2)
  rw [moved (u:=u) p10,dist2_comm] at g10
  have p11 : phase t 3 + (if (3:ℕ) < 11 then 2*π else 0) - phase t 11 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 11 3 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap6_0 (phase t 11) (u 11) (u 3) z11.1 (by simpa only [show ((↑(if (3:ℕ) < 11 then 3+14-11 else 3-11):ℕ):ℝ) = 6 by norm_num] using z11.2)
  rw [moved (u:=u) p11,dist2_comm] at g11
  have p12 : phase t 3 + (if (3:ℕ) < 12 then 2*π else 0) - phase t 12 = (2:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 12 3 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap5_0 (phase t 12) (u 12) (u 3) z12.1 (by simpa only [show ((↑(if (3:ℕ) < 12 then 3+14-12 else 3-12):ℕ):ℝ) = 5 by norm_num] using z12.2)
  rw [moved (u:=u) p12,dist2_comm] at g12
  have p13 : phase t 3 + (if (3:ℕ) < 13 then 2*π else 0) - phase t 13 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 13 3 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap4_0 (phase t 13) (u 13) (u 3) z13.1 (by simpa only [show ((↑(if (3:ℕ) < 13 then 3+14-13 else 3-13):ℕ):ℝ) = 4 by norm_num] using z13.2)
  rw [moved (u:=u) p13,dist2_comm] at g13
  unfold quad3 rem3 net3
  linear_combination g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net4 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 4) (v 5) + 599524521*dist2 (v 4) (v 6) + 405663920*dist2 (v 4) (v 7) + 205647359*dist2 (v 4) (v 8) + 183302814*dist2 (v 4) (v 9) + 138354829*dist2 (v 4) (v 10) + 134572749*dist2 (v 4) (v 11) + 138354829*dist2 (v 4) (v 12) + 144331945*dist2 (v 4) (v 13)
def quad4 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 4-u 5)^2 + (353239847:ℝ)*(u 4-u 6)^2 + (77887472:ℝ)*(u 4-u 7)^2 + (-62640186:ℝ)*(u 4-u 8)^2 + (-124132666:ℝ)*(u 4-u 9)^2 + (-130828327:ℝ)*(u 4-u 10)^2 + (-134572749:ℝ)*(u 4-u 11)^2 + (-130828327:ℝ)*(u 4-u 12)^2 + (-104712827:ℝ)*(u 4-u 13)^2
def rem4 (u : ℕ → ℝ) := 449737204*(radial (u 4)+radial (u 5))+(2226430724:ℝ)*(turn (u 5)-turn (u 4))-1000*((u 4)^2+(u 5)^2) + 225727214*(radial (u 4)+radial (u 6))+(468727145:ℝ)*(turn (u 6)-turn (u 4))-1000*((u 4)^2+(u 6)^2) + 295677363*(radial (u 4)+radial (u 7))+(390469137:ℝ)*(turn (u 7)-turn (u 4))-1000*((u 4)^2+(u 7)^2) + 251408319*(radial (u 4)+radial (u 8))+(200491350:ℝ)*(turn (u 8)-turn (u 4))-1000*((u 4)^2+(u 8)^2) + 290260394*(radial (u 4)+radial (u 9))+(148862430:ℝ)*(turn (u 9)-turn (u 4))-1000*((u 4)^2+(u 9)^2) + 263008341*(radial (u 4)+radial (u 10))+(60029911:ℝ)*(turn (u 10)-turn (u 4))-1000*((u 4)^2+(u 10)^2) + 268976325*(radial (u 4)+radial (u 11))+(6747986:ℝ)*(turn (u 11)-turn (u 4))-1000*((u 4)^2+(u 11)^2) + 263008341*(radial (u 4)+radial (u 12))+(-60029911:ℝ)*(turn (u 12)-turn (u 4))-1000*((u 4)^2+(u 12)^2) + 239866740*(radial (u 4)+radial (u 13))+(-108188889:ℝ)*(turn (u 13)-turn (u 4))-1000*((u 4)^2+(u 13)^2)

theorem row4 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad4 u + rem4 u ≤ net4 (fun i => motion (phase t i) (u i)) := by
  have p5 : phase t 5 + (if (5:ℕ) < 4 then 2*π else 0) - phase t 4 = 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z5 := a 4 5 (by decide) (by decide)
  rw [p5] at z5
  have g5 := gap1_0 (phase t 4) (u 4) (u 5) z5.1 (by simpa only [show ((↑(if (5:ℕ) < 4 then 5+14-4 else 5-4):ℕ):ℝ) = 1 by norm_num] using z5.2)
  rw [moved (u:=u) p5] at g5
  have p6 : phase t 6 + (if (6:ℕ) < 4 then 2*π else 0) - phase t 4 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z6 := a 4 6 (by decide) (by decide)
  rw [p6] at z6
  have g6 := gap2_0 (phase t 4) (u 4) (u 6) z6.1 (by simpa only [show ((↑(if (6:ℕ) < 4 then 6+14-4 else 6-4):ℕ):ℝ) = 2 by norm_num] using z6.2)
  rw [moved (u:=u) p6] at g6
  have p7 : phase t 7 + (if (7:ℕ) < 4 then 2*π else 0) - phase t 4 = tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z7 := a 4 7 (by decide) (by decide)
  rw [p7] at z7
  have g7 := gap3_0 (phase t 4) (u 4) (u 7) z7.1 (by simpa only [show ((↑(if (7:ℕ) < 4 then 7+14-4 else 7-4):ℕ):ℝ) = 3 by norm_num] using z7.2)
  rw [moved (u:=u) p7] at g7
  have p8 : phase t 8 + (if (8:ℕ) < 4 then 2*π else 0) - phase t 4 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 4 8 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap4_0 (phase t 4) (u 4) (u 8) z8.1 (by simpa only [show ((↑(if (8:ℕ) < 4 then 8+14-4 else 8-4):ℕ):ℝ) = 4 by norm_num] using z8.2)
  rw [moved (u:=u) p8] at g8
  have p9 : phase t 9 + (if (9:ℕ) < 4 then 2*π else 0) - phase t 4 = (2:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 4 9 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap5_0 (phase t 4) (u 4) (u 9) z9.1 (by simpa only [show ((↑(if (9:ℕ) < 4 then 9+14-4 else 9-4):ℕ):ℝ) = 5 by norm_num] using z9.2)
  rw [moved (u:=u) p9] at g9
  have p10 : phase t 10 + (if (10:ℕ) < 4 then 2*π else 0) - phase t 4 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 4 10 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap6_0 (phase t 4) (u 4) (u 10) z10.1 (by simpa only [show ((↑(if (10:ℕ) < 4 then 10+14-4 else 10-4):ℕ):ℝ) = 6 by norm_num] using z10.2)
  rw [moved (u:=u) p10] at g10
  have p11 : phase t 11 + (if (11:ℕ) < 4 then 2*π else 0) - phase t 4 = (3:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 4 11 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap7_0 (phase t 4) (u 4) (u 11) z11.1 (by simpa only [show ((↑(if (11:ℕ) < 4 then 11+14-4 else 11-4):ℕ):ℝ) = 7 by norm_num] using z11.2)
  rw [moved (u:=u) p11] at g11
  have p12 : phase t 4 + (if (4:ℕ) < 12 then 2*π else 0) - phase t 12 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 12 4 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap6_0 (phase t 12) (u 12) (u 4) z12.1 (by simpa only [show ((↑(if (4:ℕ) < 12 then 4+14-12 else 4-12):ℕ):ℝ) = 6 by norm_num] using z12.2)
  rw [moved (u:=u) p12,dist2_comm] at g12
  have p13 : phase t 4 + (if (4:ℕ) < 13 then 2*π else 0) - phase t 13 = (3:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 13 4 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap5_1 (phase t 13) (u 13) (u 4) z13.1 (by simpa only [show ((↑(if (4:ℕ) < 13 then 4+14-13 else 4-13):ℕ):ℝ) = 5 by norm_num] using z13.2)
  rw [moved (u:=u) p13,dist2_comm] at g13
  unfold quad4 rem4 net4
  linear_combination g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net5 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 5) (v 6) + 599524521*dist2 (v 5) (v 7) + 237584868*dist2 (v 5) (v 8) + 205647359*dist2 (v 5) (v 9) + 144331945*dist2 (v 5) (v 10) + 138354829*dist2 (v 5) (v 11) + 134572749*dist2 (v 5) (v 12) + 138354829*dist2 (v 5) (v 13)
def quad5 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 5-u 6)^2 + (353239847:ℝ)*(u 5-u 7)^2 + (30030727:ℝ)*(u 5-u 8)^2 + (-62640186:ℝ)*(u 5-u 9)^2 + (-104712827:ℝ)*(u 5-u 10)^2 + (-130828327:ℝ)*(u 5-u 11)^2 + (-134572749:ℝ)*(u 5-u 12)^2 + (-130828327:ℝ)*(u 5-u 13)^2
def rem5 (u : ℕ → ℝ) := 619225071*(radial (u 5)+radial (u 6))+(2430333673:ℝ)*(turn (u 6)-turn (u 5))-1000*((u 5)^2+(u 6)^2) + 225727214*(radial (u 5)+radial (u 7))+(468727145:ℝ)*(turn (u 7)-turn (u 5))-1000*((u 5)^2+(u 7)^2) + 196398596*(radial (u 5)+radial (u 8))+(233987715:ℝ)*(turn (u 8)-turn (u 5))-1000*((u 5)^2+(u 8)^2) + 251408319*(radial (u 5)+radial (u 9))+(200491350:ℝ)*(turn (u 9)-turn (u 5))-1000*((u 5)^2+(u 9)^2) + 239866740*(radial (u 5)+radial (u 10))+(108188889:ℝ)*(turn (u 10)-turn (u 5))-1000*((u 5)^2+(u 10)^2) + 263008341*(radial (u 5)+radial (u 11))+(60029911:ℝ)*(turn (u 11)-turn (u 5))-1000*((u 5)^2+(u 11)^2) + 268976325*(radial (u 5)+radial (u 12))+(-6747986:ℝ)*(turn (u 12)-turn (u 5))-1000*((u 5)^2+(u 12)^2) + 263008341*(radial (u 5)+radial (u 13))+(-60029911:ℝ)*(turn (u 13)-turn (u 5))-1000*((u 5)^2+(u 13)^2)

theorem row5 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad5 u + rem5 u ≤ net5 (fun i => motion (phase t i) (u i)) := by
  have p6 : phase t 6 + (if (6:ℕ) < 5 then 2*π else 0) - phase t 5 = tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z6 := a 5 6 (by decide) (by decide)
  rw [p6] at z6
  have g6 := gap1_1 (phase t 5) (u 5) (u 6) z6.1 (by simpa only [show ((↑(if (6:ℕ) < 5 then 6+14-5 else 6-5):ℕ):ℝ) = 1 by norm_num] using z6.2)
  rw [moved (u:=u) p6] at g6
  have p7 : phase t 7 + (if (7:ℕ) < 5 then 2*π else 0) - phase t 5 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z7 := a 5 7 (by decide) (by decide)
  rw [p7] at z7
  have g7 := gap2_0 (phase t 5) (u 5) (u 7) z7.1 (by simpa only [show ((↑(if (7:ℕ) < 5 then 7+14-5 else 7-5):ℕ):ℝ) = 2 by norm_num] using z7.2)
  rw [moved (u:=u) p7] at g7
  have p8 : phase t 8 + (if (8:ℕ) < 5 then 2*π else 0) - phase t 5 = (2:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 5 8 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap3_1 (phase t 5) (u 5) (u 8) z8.1 (by simpa only [show ((↑(if (8:ℕ) < 5 then 8+14-5 else 8-5):ℕ):ℝ) = 3 by norm_num] using z8.2)
  rw [moved (u:=u) p8] at g8
  have p9 : phase t 9 + (if (9:ℕ) < 5 then 2*π else 0) - phase t 5 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 5 9 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap4_0 (phase t 5) (u 5) (u 9) z9.1 (by simpa only [show ((↑(if (9:ℕ) < 5 then 9+14-5 else 9-5):ℕ):ℝ) = 4 by norm_num] using z9.2)
  rw [moved (u:=u) p9] at g9
  have p10 : phase t 10 + (if (10:ℕ) < 5 then 2*π else 0) - phase t 5 = (3:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 5 10 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap5_1 (phase t 5) (u 5) (u 10) z10.1 (by simpa only [show ((↑(if (10:ℕ) < 5 then 10+14-5 else 10-5):ℕ):ℝ) = 5 by norm_num] using z10.2)
  rw [moved (u:=u) p10] at g10
  have p11 : phase t 11 + (if (11:ℕ) < 5 then 2*π else 0) - phase t 5 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 5 11 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap6_0 (phase t 5) (u 5) (u 11) z11.1 (by simpa only [show ((↑(if (11:ℕ) < 5 then 11+14-5 else 11-5):ℕ):ℝ) = 6 by norm_num] using z11.2)
  rw [moved (u:=u) p11] at g11
  have p12 : phase t 5 + (if (5:ℕ) < 12 then 2*π else 0) - phase t 12 = (3:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 12 5 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap7_0 (phase t 12) (u 12) (u 5) z12.1 (by simpa only [show ((↑(if (5:ℕ) < 12 then 5+14-12 else 5-12):ℕ):ℝ) = 7 by norm_num] using z12.2)
  rw [moved (u:=u) p12,dist2_comm] at g12
  have p13 : phase t 5 + (if (5:ℕ) < 13 then 2*π else 0) - phase t 13 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 13 5 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap6_0 (phase t 13) (u 13) (u 5) z13.1 (by simpa only [show ((↑(if (5:ℕ) < 13 then 5+14-13 else 5-13):ℕ):ℝ) = 6 by norm_num] using z13.2)
  rw [moved (u:=u) p13,dist2_comm] at g13
  unfold quad5 rem5 net5
  linear_combination g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net6 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 6) (v 7) + 599524521*dist2 (v 6) (v 8) + 405663920*dist2 (v 6) (v 9) + 205647359*dist2 (v 6) (v 10) + 183302814*dist2 (v 6) (v 11) + 138354829*dist2 (v 6) (v 12) + 134572749*dist2 (v 6) (v 13)
def quad6 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 6-u 7)^2 + (353239847:ℝ)*(u 6-u 8)^2 + (77887472:ℝ)*(u 6-u 9)^2 + (-62640186:ℝ)*(u 6-u 10)^2 + (-124132666:ℝ)*(u 6-u 11)^2 + (-130828327:ℝ)*(u 6-u 12)^2 + (-134572749:ℝ)*(u 6-u 13)^2
def rem6 (u : ℕ → ℝ) := 449737204*(radial (u 6)+radial (u 7))+(2226430724:ℝ)*(turn (u 7)-turn (u 6))-1000*((u 6)^2+(u 7)^2) + 225727214*(radial (u 6)+radial (u 8))+(468727145:ℝ)*(turn (u 8)-turn (u 6))-1000*((u 6)^2+(u 8)^2) + 295677363*(radial (u 6)+radial (u 9))+(390469137:ℝ)*(turn (u 9)-turn (u 6))-1000*((u 6)^2+(u 9)^2) + 251408319*(radial (u 6)+radial (u 10))+(200491350:ℝ)*(turn (u 10)-turn (u 6))-1000*((u 6)^2+(u 10)^2) + 290260394*(radial (u 6)+radial (u 11))+(148862430:ℝ)*(turn (u 11)-turn (u 6))-1000*((u 6)^2+(u 11)^2) + 263008341*(radial (u 6)+radial (u 12))+(60029911:ℝ)*(turn (u 12)-turn (u 6))-1000*((u 6)^2+(u 12)^2) + 268976325*(radial (u 6)+radial (u 13))+(6747986:ℝ)*(turn (u 13)-turn (u 6))-1000*((u 6)^2+(u 13)^2)

theorem row6 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad6 u + rem6 u ≤ net6 (fun i => motion (phase t i) (u i)) := by
  have p7 : phase t 7 + (if (7:ℕ) < 6 then 2*π else 0) - phase t 6 = 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z7 := a 6 7 (by decide) (by decide)
  rw [p7] at z7
  have g7 := gap1_0 (phase t 6) (u 6) (u 7) z7.1 (by simpa only [show ((↑(if (7:ℕ) < 6 then 7+14-6 else 7-6):ℕ):ℝ) = 1 by norm_num] using z7.2)
  rw [moved (u:=u) p7] at g7
  have p8 : phase t 8 + (if (8:ℕ) < 6 then 2*π else 0) - phase t 6 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 6 8 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap2_0 (phase t 6) (u 6) (u 8) z8.1 (by simpa only [show ((↑(if (8:ℕ) < 6 then 8+14-6 else 8-6):ℕ):ℝ) = 2 by norm_num] using z8.2)
  rw [moved (u:=u) p8] at g8
  have p9 : phase t 9 + (if (9:ℕ) < 6 then 2*π else 0) - phase t 6 = tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 6 9 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap3_0 (phase t 6) (u 6) (u 9) z9.1 (by simpa only [show ((↑(if (9:ℕ) < 6 then 9+14-6 else 9-6):ℕ):ℝ) = 3 by norm_num] using z9.2)
  rw [moved (u:=u) p9] at g9
  have p10 : phase t 10 + (if (10:ℕ) < 6 then 2*π else 0) - phase t 6 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 6 10 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap4_0 (phase t 6) (u 6) (u 10) z10.1 (by simpa only [show ((↑(if (10:ℕ) < 6 then 10+14-6 else 10-6):ℕ):ℝ) = 4 by norm_num] using z10.2)
  rw [moved (u:=u) p10] at g10
  have p11 : phase t 11 + (if (11:ℕ) < 6 then 2*π else 0) - phase t 6 = (2:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 6 11 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap5_0 (phase t 6) (u 6) (u 11) z11.1 (by simpa only [show ((↑(if (11:ℕ) < 6 then 11+14-6 else 11-6):ℕ):ℝ) = 5 by norm_num] using z11.2)
  rw [moved (u:=u) p11] at g11
  have p12 : phase t 12 + (if (12:ℕ) < 6 then 2*π else 0) - phase t 6 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 6 12 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap6_0 (phase t 6) (u 6) (u 12) z12.1 (by simpa only [show ((↑(if (12:ℕ) < 6 then 12+14-6 else 12-6):ℕ):ℝ) = 6 by norm_num] using z12.2)
  rw [moved (u:=u) p12] at g12
  have p13 : phase t 13 + (if (13:ℕ) < 6 then 2*π else 0) - phase t 6 = (3:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 6 13 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap7_0 (phase t 6) (u 6) (u 13) z13.1 (by simpa only [show ((↑(if (13:ℕ) < 6 then 13+14-6 else 13-6):ℕ):ℝ) = 7 by norm_num] using z13.2)
  rw [moved (u:=u) p13] at g13
  unfold quad6 rem6 net6
  linear_combination g7 + g8 + g9 + g10 + g11 + g12 + g13
def net7 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 7) (v 8) + 599524521*dist2 (v 7) (v 9) + 237584868*dist2 (v 7) (v 10) + 205647359*dist2 (v 7) (v 11) + 144331945*dist2 (v 7) (v 12) + 138354829*dist2 (v 7) (v 13)
def quad7 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 7-u 8)^2 + (353239847:ℝ)*(u 7-u 9)^2 + (30030727:ℝ)*(u 7-u 10)^2 + (-62640186:ℝ)*(u 7-u 11)^2 + (-104712827:ℝ)*(u 7-u 12)^2 + (-130828327:ℝ)*(u 7-u 13)^2
def rem7 (u : ℕ → ℝ) := 619225071*(radial (u 7)+radial (u 8))+(2430333673:ℝ)*(turn (u 8)-turn (u 7))-1000*((u 7)^2+(u 8)^2) + 225727214*(radial (u 7)+radial (u 9))+(468727145:ℝ)*(turn (u 9)-turn (u 7))-1000*((u 7)^2+(u 9)^2) + 196398596*(radial (u 7)+radial (u 10))+(233987715:ℝ)*(turn (u 10)-turn (u 7))-1000*((u 7)^2+(u 10)^2) + 251408319*(radial (u 7)+radial (u 11))+(200491350:ℝ)*(turn (u 11)-turn (u 7))-1000*((u 7)^2+(u 11)^2) + 239866740*(radial (u 7)+radial (u 12))+(108188889:ℝ)*(turn (u 12)-turn (u 7))-1000*((u 7)^2+(u 12)^2) + 263008341*(radial (u 7)+radial (u 13))+(60029911:ℝ)*(turn (u 13)-turn (u 7))-1000*((u 7)^2+(u 13)^2)

theorem row7 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad7 u + rem7 u ≤ net7 (fun i => motion (phase t i) (u i)) := by
  have p8 : phase t 8 + (if (8:ℕ) < 7 then 2*π else 0) - phase t 7 = tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z8 := a 7 8 (by decide) (by decide)
  rw [p8] at z8
  have g8 := gap1_1 (phase t 7) (u 7) (u 8) z8.1 (by simpa only [show ((↑(if (8:ℕ) < 7 then 8+14-7 else 8-7):ℕ):ℝ) = 1 by norm_num] using z8.2)
  rw [moved (u:=u) p8] at g8
  have p9 : phase t 9 + (if (9:ℕ) < 7 then 2*π else 0) - phase t 7 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 7 9 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap2_0 (phase t 7) (u 7) (u 9) z9.1 (by simpa only [show ((↑(if (9:ℕ) < 7 then 9+14-7 else 9-7):ℕ):ℝ) = 2 by norm_num] using z9.2)
  rw [moved (u:=u) p9] at g9
  have p10 : phase t 10 + (if (10:ℕ) < 7 then 2*π else 0) - phase t 7 = (2:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 7 10 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap3_1 (phase t 7) (u 7) (u 10) z10.1 (by simpa only [show ((↑(if (10:ℕ) < 7 then 10+14-7 else 10-7):ℕ):ℝ) = 3 by norm_num] using z10.2)
  rw [moved (u:=u) p10] at g10
  have p11 : phase t 11 + (if (11:ℕ) < 7 then 2*π else 0) - phase t 7 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 7 11 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap4_0 (phase t 7) (u 7) (u 11) z11.1 (by simpa only [show ((↑(if (11:ℕ) < 7 then 11+14-7 else 11-7):ℕ):ℝ) = 4 by norm_num] using z11.2)
  rw [moved (u:=u) p11] at g11
  have p12 : phase t 12 + (if (12:ℕ) < 7 then 2*π else 0) - phase t 7 = (3:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 7 12 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap5_1 (phase t 7) (u 7) (u 12) z12.1 (by simpa only [show ((↑(if (12:ℕ) < 7 then 12+14-7 else 12-7):ℕ):ℝ) = 5 by norm_num] using z12.2)
  rw [moved (u:=u) p12] at g12
  have p13 : phase t 13 + (if (13:ℕ) < 7 then 2*π else 0) - phase t 7 = (3:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 7 13 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap6_0 (phase t 7) (u 7) (u 13) z13.1 (by simpa only [show ((↑(if (13:ℕ) < 7 then 13+14-7 else 13-7):ℕ):ℝ) = 6 by norm_num] using z13.2)
  rw [moved (u:=u) p13] at g13
  unfold quad7 rem7 net7
  linear_combination g8 + g9 + g10 + g11 + g12 + g13
def net8 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 8) (v 9) + 599524521*dist2 (v 8) (v 10) + 405663920*dist2 (v 8) (v 11) + 205647359*dist2 (v 8) (v 12) + 183302814*dist2 (v 8) (v 13)
def quad8 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 8-u 9)^2 + (353239847:ℝ)*(u 8-u 10)^2 + (77887472:ℝ)*(u 8-u 11)^2 + (-62640186:ℝ)*(u 8-u 12)^2 + (-124132666:ℝ)*(u 8-u 13)^2
def rem8 (u : ℕ → ℝ) := 449737204*(radial (u 8)+radial (u 9))+(2226430724:ℝ)*(turn (u 9)-turn (u 8))-1000*((u 8)^2+(u 9)^2) + 225727214*(radial (u 8)+radial (u 10))+(468727145:ℝ)*(turn (u 10)-turn (u 8))-1000*((u 8)^2+(u 10)^2) + 295677363*(radial (u 8)+radial (u 11))+(390469137:ℝ)*(turn (u 11)-turn (u 8))-1000*((u 8)^2+(u 11)^2) + 251408319*(radial (u 8)+radial (u 12))+(200491350:ℝ)*(turn (u 12)-turn (u 8))-1000*((u 8)^2+(u 12)^2) + 290260394*(radial (u 8)+radial (u 13))+(148862430:ℝ)*(turn (u 13)-turn (u 8))-1000*((u 8)^2+(u 13)^2)

theorem row8 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad8 u + rem8 u ≤ net8 (fun i => motion (phase t i) (u i)) := by
  have p9 : phase t 9 + (if (9:ℕ) < 8 then 2*π else 0) - phase t 8 = 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z9 := a 8 9 (by decide) (by decide)
  rw [p9] at z9
  have g9 := gap1_0 (phase t 8) (u 8) (u 9) z9.1 (by simpa only [show ((↑(if (9:ℕ) < 8 then 9+14-8 else 9-8):ℕ):ℝ) = 1 by norm_num] using z9.2)
  rw [moved (u:=u) p9] at g9
  have p10 : phase t 10 + (if (10:ℕ) < 8 then 2*π else 0) - phase t 8 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 8 10 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap2_0 (phase t 8) (u 8) (u 10) z10.1 (by simpa only [show ((↑(if (10:ℕ) < 8 then 10+14-8 else 10-8):ℕ):ℝ) = 2 by norm_num] using z10.2)
  rw [moved (u:=u) p10] at g10
  have p11 : phase t 11 + (if (11:ℕ) < 8 then 2*π else 0) - phase t 8 = tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 8 11 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap3_0 (phase t 8) (u 8) (u 11) z11.1 (by simpa only [show ((↑(if (11:ℕ) < 8 then 11+14-8 else 11-8):ℕ):ℝ) = 3 by norm_num] using z11.2)
  rw [moved (u:=u) p11] at g11
  have p12 : phase t 12 + (if (12:ℕ) < 8 then 2*π else 0) - phase t 8 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 8 12 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap4_0 (phase t 8) (u 8) (u 12) z12.1 (by simpa only [show ((↑(if (12:ℕ) < 8 then 12+14-8 else 12-8):ℕ):ℝ) = 4 by norm_num] using z12.2)
  rw [moved (u:=u) p12] at g12
  have p13 : phase t 13 + (if (13:ℕ) < 8 then 2*π else 0) - phase t 8 = (2:ℝ)*tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 8 13 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap5_0 (phase t 8) (u 8) (u 13) z13.1 (by simpa only [show ((↑(if (13:ℕ) < 8 then 13+14-8 else 13-8):ℕ):ℝ) = 5 by norm_num] using z13.2)
  rw [moved (u:=u) p13] at g13
  unfold quad8 rem8 net8
  linear_combination g9 + g10 + g11 + g12 + g13
def net9 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 9) (v 10) + 599524521*dist2 (v 9) (v 11) + 237584868*dist2 (v 9) (v 12) + 205647359*dist2 (v 9) (v 13)
def quad9 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 9-u 10)^2 + (353239847:ℝ)*(u 9-u 11)^2 + (30030727:ℝ)*(u 9-u 12)^2 + (-62640186:ℝ)*(u 9-u 13)^2
def rem9 (u : ℕ → ℝ) := 619225071*(radial (u 9)+radial (u 10))+(2430333673:ℝ)*(turn (u 10)-turn (u 9))-1000*((u 9)^2+(u 10)^2) + 225727214*(radial (u 9)+radial (u 11))+(468727145:ℝ)*(turn (u 11)-turn (u 9))-1000*((u 9)^2+(u 11)^2) + 196398596*(radial (u 9)+radial (u 12))+(233987715:ℝ)*(turn (u 12)-turn (u 9))-1000*((u 9)^2+(u 12)^2) + 251408319*(radial (u 9)+radial (u 13))+(200491350:ℝ)*(turn (u 13)-turn (u 9))-1000*((u 9)^2+(u 13)^2)

theorem row9 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad9 u + rem9 u ≤ net9 (fun i => motion (phase t i) (u i)) := by
  have p10 : phase t 10 + (if (10:ℕ) < 9 then 2*π else 0) - phase t 9 = tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z10 := a 9 10 (by decide) (by decide)
  rw [p10] at z10
  have g10 := gap1_1 (phase t 9) (u 9) (u 10) z10.1 (by simpa only [show ((↑(if (10:ℕ) < 9 then 10+14-9 else 10-9):ℕ):ℝ) = 1 by norm_num] using z10.2)
  rw [moved (u:=u) p10] at g10
  have p11 : phase t 11 + (if (11:ℕ) < 9 then 2*π else 0) - phase t 9 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 9 11 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap2_0 (phase t 9) (u 9) (u 11) z11.1 (by simpa only [show ((↑(if (11:ℕ) < 9 then 11+14-9 else 11-9):ℕ):ℝ) = 2 by norm_num] using z11.2)
  rw [moved (u:=u) p11] at g11
  have p12 : phase t 12 + (if (12:ℕ) < 9 then 2*π else 0) - phase t 9 = (2:ℝ)*tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 9 12 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap3_1 (phase t 9) (u 9) (u 12) z12.1 (by simpa only [show ((↑(if (12:ℕ) < 9 then 12+14-9 else 12-9):ℕ):ℝ) = 3 by norm_num] using z12.2)
  rw [moved (u:=u) p12] at g12
  have p13 : phase t 13 + (if (13:ℕ) < 9 then 2*π else 0) - phase t 9 = (2:ℝ)*tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 9 13 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap4_0 (phase t 9) (u 9) (u 13) z13.1 (by simpa only [show ((↑(if (13:ℕ) < 9 then 13+14-9 else 13-9):ℕ):ℝ) = 4 by norm_num] using z13.2)
  rw [moved (u:=u) p13] at g13
  unfold quad9 rem9 net9
  linear_combination g10 + g11 + g12 + g13
def net10 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 10) (v 11) + 599524521*dist2 (v 10) (v 12) + 405663920*dist2 (v 10) (v 13)
def quad10 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 10-u 11)^2 + (353239847:ℝ)*(u 10-u 12)^2 + (77887472:ℝ)*(u 10-u 13)^2
def rem10 (u : ℕ → ℝ) := 449737204*(radial (u 10)+radial (u 11))+(2226430724:ℝ)*(turn (u 11)-turn (u 10))-1000*((u 10)^2+(u 11)^2) + 225727214*(radial (u 10)+radial (u 12))+(468727145:ℝ)*(turn (u 12)-turn (u 10))-1000*((u 10)^2+(u 12)^2) + 295677363*(radial (u 10)+radial (u 13))+(390469137:ℝ)*(turn (u 13)-turn (u 10))-1000*((u 10)^2+(u 13)^2)

theorem row10 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad10 u + rem10 u ≤ net10 (fun i => motion (phase t i) (u i)) := by
  have p11 : phase t 11 + (if (11:ℕ) < 10 then 2*π else 0) - phase t 10 = 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z11 := a 10 11 (by decide) (by decide)
  rw [p11] at z11
  have g11 := gap1_0 (phase t 10) (u 10) (u 11) z11.1 (by simpa only [show ((↑(if (11:ℕ) < 10 then 11+14-10 else 11-10):ℕ):ℝ) = 1 by norm_num] using z11.2)
  rw [moved (u:=u) p11] at g11
  have p12 : phase t 12 + (if (12:ℕ) < 10 then 2*π else 0) - phase t 10 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 10 12 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap2_0 (phase t 10) (u 10) (u 12) z12.1 (by simpa only [show ((↑(if (12:ℕ) < 10 then 12+14-10 else 12-10):ℕ):ℝ) = 2 by norm_num] using z12.2)
  rw [moved (u:=u) p12] at g12
  have p13 : phase t 13 + (if (13:ℕ) < 10 then 2*π else 0) - phase t 10 = tau + 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 10 13 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap3_0 (phase t 10) (u 10) (u 13) z13.1 (by simpa only [show ((↑(if (13:ℕ) < 10 then 13+14-10 else 13-10):ℕ):ℝ) = 3 by norm_num] using z13.2)
  rw [moved (u:=u) p13] at g13
  unfold quad10 rem10 net10
  linear_combination g11 + g12 + g13
def net11 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 11) (v 12) + 599524521*dist2 (v 11) (v 13)
def quad11 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 11-u 12)^2 + (353239847:ℝ)*(u 11-u 13)^2
def rem11 (u : ℕ → ℝ) := 619225071*(radial (u 11)+radial (u 12))+(2430333673:ℝ)*(turn (u 12)-turn (u 11))-1000*((u 11)^2+(u 12)^2) + 225727214*(radial (u 11)+radial (u 13))+(468727145:ℝ)*(turn (u 13)-turn (u 11))-1000*((u 11)^2+(u 13)^2)

theorem row11 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad11 u + rem11 u ≤ net11 (fun i => motion (phase t i) (u i)) := by
  have p12 : phase t 12 + (if (12:ℕ) < 11 then 2*π else 0) - phase t 11 = tau + -(2*β) := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z12 := a 11 12 (by decide) (by decide)
  rw [p12] at z12
  have g12 := gap1_1 (phase t 11) (u 11) (u 12) z12.1 (by simpa only [show ((↑(if (12:ℕ) < 11 then 12+14-11 else 12-11):ℕ):ℝ) = 1 by norm_num] using z12.2)
  rw [moved (u:=u) p12] at g12
  have p13 : phase t 13 + (if (13:ℕ) < 11 then 2*π else 0) - phase t 11 = tau := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 11 13 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap2_0 (phase t 11) (u 11) (u 13) z13.1 (by simpa only [show ((↑(if (13:ℕ) < 11 then 13+14-11 else 13-11):ℕ):ℝ) = 2 by norm_num] using z13.2)
  rw [moved (u:=u) p13] at g13
  unfold quad11 rem11 net11
  linear_combination g12 + g13
def net12 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 12) (v 13)
def quad12 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 12-u 13)^2
def rem12 (u : ℕ → ℝ) := 449737204*(radial (u 12)+radial (u 13))+(2226430724:ℝ)*(turn (u 13)-turn (u 12))-1000*((u 12)^2+(u 13)^2)

theorem row12 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad12 u + rem12 u ≤ net12 (fun i => motion (phase t i) (u i)) := by
  have p13 : phase t 13 + (if (13:ℕ) < 12 then 2*π else 0) - phase t 12 = 2*β := by
    norm_num [phase,tau,Disk8.Wheel.h] <;> ring
  have z13 := a 12 13 (by decide) (by decide)
  rw [p13] at z13
  have g13 := gap1_0 (phase t 12) (u 12) (u 13) z13.1 (by simpa only [show ((↑(if (13:ℕ) < 12 then 13+14-12 else 13-12):ℕ):ℝ) = 1 by norm_num] using z13.2)
  rw [moved (u:=u) p13] at g13
  unfold quad12 rem12 net12
  linear_combination g13
end
end DiskCover.TwentyTwo.Stress
