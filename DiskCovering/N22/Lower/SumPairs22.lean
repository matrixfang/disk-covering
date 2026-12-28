import DiskCovering.N22.Lower.Window22
import Mathlib.Tactic.LinearCombination

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
theorem dist2_comm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by unfold dist2; ring

set_option hygiene false in
local macro "compareGap " nm:ident j:num i:num gap:ident angle:term:max k:num : tactic =>
  `(tactic| (
    have p : phase t $j + (if ($j : ℕ) < $i then 2*π else 0) - phase t $i = $angle := by
      norm_num [phase,tau,Disk8.Wheel.h] <;> ring
    have z := a $i $j (by decide) (by decide)
    rw [p] at z
    have bound := $gap (phase t $i) (u $i) (u $j) z.1 (by
      simpa only [show ((↑(if ($j : ℕ) < $i then $j+14-$i else $j-$i):ℕ):ℝ) = $k by norm_num] using z.2)
    rw [moved (u:=u) p] at bound
    have $nm := bound))

set_option hygiene false in
local macro "compareGap " nm:ident j:num i:num gap:ident angle:term:max k:num " flip" : tactic =>
  `(tactic| (
    have p : phase t $j + (if ($j : ℕ) < $i then 2*π else 0) - phase t $i = $angle := by
      norm_num [phase,tau,Disk8.Wheel.h] <;> ring
    have z := a $i $j (by decide) (by decide)
    rw [p] at z
    have bound := $gap (phase t $i) (u $i) (u $j) z.1 (by
      simpa only [show ((↑(if ($j : ℕ) < $i then $j+14-$i else $j-$i):ℕ):ℝ) = $k by norm_num] using z.2)
    rw [moved (u:=u) p,dist2_comm] at bound
    have $nm := bound))

def net0 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 0) (v 1) + 599524521*dist2 (v 0) (v 2) + 405663920*dist2 (v 0) (v 3) + 205647359*dist2 (v 0) (v 4) + 183302814*dist2 (v 0) (v 5) + 138354829*dist2 (v 0) (v 6) + 134572749*dist2 (v 0) (v 7) + 138354829*dist2 (v 0) (v 8) + 144331945*dist2 (v 0) (v 9) + 205647359*dist2 (v 0) (v 10) + 237584868*dist2 (v 0) (v 11) + 599524521*dist2 (v 0) (v 12) + 5078898448*dist2 (v 0) (v 13)
def quad0 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 0-u 1)^2 + (353239847:ℝ)*(u 0-u 2)^2 + (77887472:ℝ)*(u 0-u 3)^2 + (-62640186:ℝ)*(u 0-u 4)^2 + (-124132666:ℝ)*(u 0-u 5)^2 + (-130828327:ℝ)*(u 0-u 6)^2 + (-134572749:ℝ)*(u 0-u 7)^2 + (-130828327:ℝ)*(u 0-u 8)^2 + (-104712827:ℝ)*(u 0-u 9)^2 + (-62640186:ℝ)*(u 0-u 10)^2 + (30030727:ℝ)*(u 0-u 11)^2 + (353239847:ℝ)*(u 0-u 12)^2 + (4447591370:ℝ)*(u 0-u 13)^2
def rem0 (u : ℕ → ℝ) := 449737204*(radial (u 0)+radial (u 1))+(2226430724:ℝ)*(turn (u 1)-turn (u 0))-1000*((u 0)^2+(u 1)^2) + 225727214*(radial (u 0)+radial (u 2))+(468727145:ℝ)*(turn (u 2)-turn (u 0))-1000*((u 0)^2+(u 2)^2) + 295677363*(radial (u 0)+radial (u 3))+(390469137:ℝ)*(turn (u 3)-turn (u 0))-1000*((u 0)^2+(u 3)^2) + 251408319*(radial (u 0)+radial (u 4))+(200491350:ℝ)*(turn (u 4)-turn (u 0))-1000*((u 0)^2+(u 4)^2) + 290260394*(radial (u 0)+radial (u 5))+(148862430:ℝ)*(turn (u 5)-turn (u 0))-1000*((u 0)^2+(u 5)^2) + 263008341*(radial (u 0)+radial (u 6))+(60029911:ℝ)*(turn (u 6)-turn (u 0))-1000*((u 0)^2+(u 6)^2) + 268976325*(radial (u 0)+radial (u 7))+(6747986:ℝ)*(turn (u 7)-turn (u 0))-1000*((u 0)^2+(u 7)^2) + 263008341*(radial (u 0)+radial (u 8))+(-60029911:ℝ)*(turn (u 8)-turn (u 0))-1000*((u 0)^2+(u 8)^2) + 239866740*(radial (u 0)+radial (u 9))+(-108188889:ℝ)*(turn (u 9)-turn (u 0))-1000*((u 0)^2+(u 9)^2) + 251408319*(radial (u 0)+radial (u 10))+(-200491350:ℝ)*(turn (u 10)-turn (u 0))-1000*((u 0)^2+(u 10)^2) + 196398596*(radial (u 0)+radial (u 11))+(-233987715:ℝ)*(turn (u 11)-turn (u 0))-1000*((u 0)^2+(u 11)^2) + 225727214*(radial (u 0)+radial (u 12))+(-468727145:ℝ)*(turn (u 12)-turn (u 0))-1000*((u 0)^2+(u 12)^2) + 619225071*(radial (u 0)+radial (u 13))+(-2430333673:ℝ)*(turn (u 13)-turn (u 0))-1000*((u 0)^2+(u 13)^2)

theorem row0 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad0 u + rem0 u ≤ net0 (fun i => motion (phase t i) (u i)) := by
  compareGap g1 1 0 gap1_0 (2*β) 1
  compareGap g2 2 0 gap2_0 (tau) 2
  compareGap g3 3 0 gap3_0 (tau + 2*β) 3
  compareGap g4 4 0 gap4_0 ((2:ℝ)*tau) 4
  compareGap g5 5 0 gap5_0 ((2:ℝ)*tau + 2*β) 5
  compareGap g6 6 0 gap6_0 ((3:ℝ)*tau) 6
  compareGap g7 7 0 gap7_0 ((3:ℝ)*tau + 2*β) 7
  compareGap g8 0 8 gap6_0 ((3:ℝ)*tau) 6 flip
  compareGap g9 0 9 gap5_1 ((3:ℝ)*tau + -(2*β)) 5 flip
  compareGap g10 0 10 gap4_0 ((2:ℝ)*tau) 4 flip
  compareGap g11 0 11 gap3_1 ((2:ℝ)*tau + -(2*β)) 3 flip
  compareGap g12 0 12 gap2_0 (tau) 2 flip
  compareGap g13 0 13 gap1_1 (tau + -(2*β)) 1 flip
  unfold quad0 rem0 net0
  linear_combination g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net1 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 1) (v 2) + 599524521*dist2 (v 1) (v 3) + 237584868*dist2 (v 1) (v 4) + 205647359*dist2 (v 1) (v 5) + 144331945*dist2 (v 1) (v 6) + 138354829*dist2 (v 1) (v 7) + 134572749*dist2 (v 1) (v 8) + 138354829*dist2 (v 1) (v 9) + 183302814*dist2 (v 1) (v 10) + 205647359*dist2 (v 1) (v 11) + 405663920*dist2 (v 1) (v 12) + 599524521*dist2 (v 1) (v 13)
def quad1 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 1-u 2)^2 + (353239847:ℝ)*(u 1-u 3)^2 + (30030727:ℝ)*(u 1-u 4)^2 + (-62640186:ℝ)*(u 1-u 5)^2 + (-104712827:ℝ)*(u 1-u 6)^2 + (-130828327:ℝ)*(u 1-u 7)^2 + (-134572749:ℝ)*(u 1-u 8)^2 + (-130828327:ℝ)*(u 1-u 9)^2 + (-124132666:ℝ)*(u 1-u 10)^2 + (-62640186:ℝ)*(u 1-u 11)^2 + (77887472:ℝ)*(u 1-u 12)^2 + (353239847:ℝ)*(u 1-u 13)^2
def rem1 (u : ℕ → ℝ) := 619225071*(radial (u 1)+radial (u 2))+(2430333673:ℝ)*(turn (u 2)-turn (u 1))-1000*((u 1)^2+(u 2)^2) + 225727214*(radial (u 1)+radial (u 3))+(468727145:ℝ)*(turn (u 3)-turn (u 1))-1000*((u 1)^2+(u 3)^2) + 196398596*(radial (u 1)+radial (u 4))+(233987715:ℝ)*(turn (u 4)-turn (u 1))-1000*((u 1)^2+(u 4)^2) + 251408319*(radial (u 1)+radial (u 5))+(200491350:ℝ)*(turn (u 5)-turn (u 1))-1000*((u 1)^2+(u 5)^2) + 239866740*(radial (u 1)+radial (u 6))+(108188889:ℝ)*(turn (u 6)-turn (u 1))-1000*((u 1)^2+(u 6)^2) + 263008341*(radial (u 1)+radial (u 7))+(60029911:ℝ)*(turn (u 7)-turn (u 1))-1000*((u 1)^2+(u 7)^2) + 268976325*(radial (u 1)+radial (u 8))+(-6747986:ℝ)*(turn (u 8)-turn (u 1))-1000*((u 1)^2+(u 8)^2) + 263008341*(radial (u 1)+radial (u 9))+(-60029911:ℝ)*(turn (u 9)-turn (u 1))-1000*((u 1)^2+(u 9)^2) + 290260394*(radial (u 1)+radial (u 10))+(-148862430:ℝ)*(turn (u 10)-turn (u 1))-1000*((u 1)^2+(u 10)^2) + 251408319*(radial (u 1)+radial (u 11))+(-200491350:ℝ)*(turn (u 11)-turn (u 1))-1000*((u 1)^2+(u 11)^2) + 295677363*(radial (u 1)+radial (u 12))+(-390469137:ℝ)*(turn (u 12)-turn (u 1))-1000*((u 1)^2+(u 12)^2) + 225727214*(radial (u 1)+radial (u 13))+(-468727145:ℝ)*(turn (u 13)-turn (u 1))-1000*((u 1)^2+(u 13)^2)

theorem row1 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad1 u + rem1 u ≤ net1 (fun i => motion (phase t i) (u i)) := by
  compareGap g2 2 1 gap1_1 (tau + -(2*β)) 1
  compareGap g3 3 1 gap2_0 (tau) 2
  compareGap g4 4 1 gap3_1 ((2:ℝ)*tau + -(2*β)) 3
  compareGap g5 5 1 gap4_0 ((2:ℝ)*tau) 4
  compareGap g6 6 1 gap5_1 ((3:ℝ)*tau + -(2*β)) 5
  compareGap g7 7 1 gap6_0 ((3:ℝ)*tau) 6
  compareGap g8 1 8 gap7_0 ((3:ℝ)*tau + 2*β) 7 flip
  compareGap g9 1 9 gap6_0 ((3:ℝ)*tau) 6 flip
  compareGap g10 1 10 gap5_0 ((2:ℝ)*tau + 2*β) 5 flip
  compareGap g11 1 11 gap4_0 ((2:ℝ)*tau) 4 flip
  compareGap g12 1 12 gap3_0 (tau + 2*β) 3 flip
  compareGap g13 1 13 gap2_0 (tau) 2 flip
  unfold quad1 rem1 net1
  linear_combination g2 + g3 + g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net2 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 2) (v 3) + 599524521*dist2 (v 2) (v 4) + 405663920*dist2 (v 2) (v 5) + 205647359*dist2 (v 2) (v 6) + 183302814*dist2 (v 2) (v 7) + 138354829*dist2 (v 2) (v 8) + 134572749*dist2 (v 2) (v 9) + 138354829*dist2 (v 2) (v 10) + 144331945*dist2 (v 2) (v 11) + 205647359*dist2 (v 2) (v 12) + 237584868*dist2 (v 2) (v 13)
def quad2 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 2-u 3)^2 + (353239847:ℝ)*(u 2-u 4)^2 + (77887472:ℝ)*(u 2-u 5)^2 + (-62640186:ℝ)*(u 2-u 6)^2 + (-124132666:ℝ)*(u 2-u 7)^2 + (-130828327:ℝ)*(u 2-u 8)^2 + (-134572749:ℝ)*(u 2-u 9)^2 + (-130828327:ℝ)*(u 2-u 10)^2 + (-104712827:ℝ)*(u 2-u 11)^2 + (-62640186:ℝ)*(u 2-u 12)^2 + (30030727:ℝ)*(u 2-u 13)^2
def rem2 (u : ℕ → ℝ) := 449737204*(radial (u 2)+radial (u 3))+(2226430724:ℝ)*(turn (u 3)-turn (u 2))-1000*((u 2)^2+(u 3)^2) + 225727214*(radial (u 2)+radial (u 4))+(468727145:ℝ)*(turn (u 4)-turn (u 2))-1000*((u 2)^2+(u 4)^2) + 295677363*(radial (u 2)+radial (u 5))+(390469137:ℝ)*(turn (u 5)-turn (u 2))-1000*((u 2)^2+(u 5)^2) + 251408319*(radial (u 2)+radial (u 6))+(200491350:ℝ)*(turn (u 6)-turn (u 2))-1000*((u 2)^2+(u 6)^2) + 290260394*(radial (u 2)+radial (u 7))+(148862430:ℝ)*(turn (u 7)-turn (u 2))-1000*((u 2)^2+(u 7)^2) + 263008341*(radial (u 2)+radial (u 8))+(60029911:ℝ)*(turn (u 8)-turn (u 2))-1000*((u 2)^2+(u 8)^2) + 268976325*(radial (u 2)+radial (u 9))+(6747986:ℝ)*(turn (u 9)-turn (u 2))-1000*((u 2)^2+(u 9)^2) + 263008341*(radial (u 2)+radial (u 10))+(-60029911:ℝ)*(turn (u 10)-turn (u 2))-1000*((u 2)^2+(u 10)^2) + 239866740*(radial (u 2)+radial (u 11))+(-108188889:ℝ)*(turn (u 11)-turn (u 2))-1000*((u 2)^2+(u 11)^2) + 251408319*(radial (u 2)+radial (u 12))+(-200491350:ℝ)*(turn (u 12)-turn (u 2))-1000*((u 2)^2+(u 12)^2) + 196398596*(radial (u 2)+radial (u 13))+(-233987715:ℝ)*(turn (u 13)-turn (u 2))-1000*((u 2)^2+(u 13)^2)

theorem row2 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad2 u + rem2 u ≤ net2 (fun i => motion (phase t i) (u i)) := by
  compareGap g3 3 2 gap1_0 (2*β) 1
  compareGap g4 4 2 gap2_0 (tau) 2
  compareGap g5 5 2 gap3_0 (tau + 2*β) 3
  compareGap g6 6 2 gap4_0 ((2:ℝ)*tau) 4
  compareGap g7 7 2 gap5_0 ((2:ℝ)*tau + 2*β) 5
  compareGap g8 8 2 gap6_0 ((3:ℝ)*tau) 6
  compareGap g9 9 2 gap7_0 ((3:ℝ)*tau + 2*β) 7
  compareGap g10 2 10 gap6_0 ((3:ℝ)*tau) 6 flip
  compareGap g11 2 11 gap5_1 ((3:ℝ)*tau + -(2*β)) 5 flip
  compareGap g12 2 12 gap4_0 ((2:ℝ)*tau) 4 flip
  compareGap g13 2 13 gap3_1 ((2:ℝ)*tau + -(2*β)) 3 flip
  unfold quad2 rem2 net2
  linear_combination g3 + g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net3 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 3) (v 4) + 599524521*dist2 (v 3) (v 5) + 237584868*dist2 (v 3) (v 6) + 205647359*dist2 (v 3) (v 7) + 144331945*dist2 (v 3) (v 8) + 138354829*dist2 (v 3) (v 9) + 134572749*dist2 (v 3) (v 10) + 138354829*dist2 (v 3) (v 11) + 183302814*dist2 (v 3) (v 12) + 205647359*dist2 (v 3) (v 13)
def quad3 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 3-u 4)^2 + (353239847:ℝ)*(u 3-u 5)^2 + (30030727:ℝ)*(u 3-u 6)^2 + (-62640186:ℝ)*(u 3-u 7)^2 + (-104712827:ℝ)*(u 3-u 8)^2 + (-130828327:ℝ)*(u 3-u 9)^2 + (-134572749:ℝ)*(u 3-u 10)^2 + (-130828327:ℝ)*(u 3-u 11)^2 + (-124132666:ℝ)*(u 3-u 12)^2 + (-62640186:ℝ)*(u 3-u 13)^2
def rem3 (u : ℕ → ℝ) := 619225071*(radial (u 3)+radial (u 4))+(2430333673:ℝ)*(turn (u 4)-turn (u 3))-1000*((u 3)^2+(u 4)^2) + 225727214*(radial (u 3)+radial (u 5))+(468727145:ℝ)*(turn (u 5)-turn (u 3))-1000*((u 3)^2+(u 5)^2) + 196398596*(radial (u 3)+radial (u 6))+(233987715:ℝ)*(turn (u 6)-turn (u 3))-1000*((u 3)^2+(u 6)^2) + 251408319*(radial (u 3)+radial (u 7))+(200491350:ℝ)*(turn (u 7)-turn (u 3))-1000*((u 3)^2+(u 7)^2) + 239866740*(radial (u 3)+radial (u 8))+(108188889:ℝ)*(turn (u 8)-turn (u 3))-1000*((u 3)^2+(u 8)^2) + 263008341*(radial (u 3)+radial (u 9))+(60029911:ℝ)*(turn (u 9)-turn (u 3))-1000*((u 3)^2+(u 9)^2) + 268976325*(radial (u 3)+radial (u 10))+(-6747986:ℝ)*(turn (u 10)-turn (u 3))-1000*((u 3)^2+(u 10)^2) + 263008341*(radial (u 3)+radial (u 11))+(-60029911:ℝ)*(turn (u 11)-turn (u 3))-1000*((u 3)^2+(u 11)^2) + 290260394*(radial (u 3)+radial (u 12))+(-148862430:ℝ)*(turn (u 12)-turn (u 3))-1000*((u 3)^2+(u 12)^2) + 251408319*(radial (u 3)+radial (u 13))+(-200491350:ℝ)*(turn (u 13)-turn (u 3))-1000*((u 3)^2+(u 13)^2)

theorem row3 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad3 u + rem3 u ≤ net3 (fun i => motion (phase t i) (u i)) := by
  compareGap g4 4 3 gap1_1 (tau + -(2*β)) 1
  compareGap g5 5 3 gap2_0 (tau) 2
  compareGap g6 6 3 gap3_1 ((2:ℝ)*tau + -(2*β)) 3
  compareGap g7 7 3 gap4_0 ((2:ℝ)*tau) 4
  compareGap g8 8 3 gap5_1 ((3:ℝ)*tau + -(2*β)) 5
  compareGap g9 9 3 gap6_0 ((3:ℝ)*tau) 6
  compareGap g10 3 10 gap7_0 ((3:ℝ)*tau + 2*β) 7 flip
  compareGap g11 3 11 gap6_0 ((3:ℝ)*tau) 6 flip
  compareGap g12 3 12 gap5_0 ((2:ℝ)*tau + 2*β) 5 flip
  compareGap g13 3 13 gap4_0 ((2:ℝ)*tau) 4 flip
  unfold quad3 rem3 net3
  linear_combination g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net4 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 4) (v 5) + 599524521*dist2 (v 4) (v 6) + 405663920*dist2 (v 4) (v 7) + 205647359*dist2 (v 4) (v 8) + 183302814*dist2 (v 4) (v 9) + 138354829*dist2 (v 4) (v 10) + 134572749*dist2 (v 4) (v 11) + 138354829*dist2 (v 4) (v 12) + 144331945*dist2 (v 4) (v 13)
def quad4 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 4-u 5)^2 + (353239847:ℝ)*(u 4-u 6)^2 + (77887472:ℝ)*(u 4-u 7)^2 + (-62640186:ℝ)*(u 4-u 8)^2 + (-124132666:ℝ)*(u 4-u 9)^2 + (-130828327:ℝ)*(u 4-u 10)^2 + (-134572749:ℝ)*(u 4-u 11)^2 + (-130828327:ℝ)*(u 4-u 12)^2 + (-104712827:ℝ)*(u 4-u 13)^2
def rem4 (u : ℕ → ℝ) := 449737204*(radial (u 4)+radial (u 5))+(2226430724:ℝ)*(turn (u 5)-turn (u 4))-1000*((u 4)^2+(u 5)^2) + 225727214*(radial (u 4)+radial (u 6))+(468727145:ℝ)*(turn (u 6)-turn (u 4))-1000*((u 4)^2+(u 6)^2) + 295677363*(radial (u 4)+radial (u 7))+(390469137:ℝ)*(turn (u 7)-turn (u 4))-1000*((u 4)^2+(u 7)^2) + 251408319*(radial (u 4)+radial (u 8))+(200491350:ℝ)*(turn (u 8)-turn (u 4))-1000*((u 4)^2+(u 8)^2) + 290260394*(radial (u 4)+radial (u 9))+(148862430:ℝ)*(turn (u 9)-turn (u 4))-1000*((u 4)^2+(u 9)^2) + 263008341*(radial (u 4)+radial (u 10))+(60029911:ℝ)*(turn (u 10)-turn (u 4))-1000*((u 4)^2+(u 10)^2) + 268976325*(radial (u 4)+radial (u 11))+(6747986:ℝ)*(turn (u 11)-turn (u 4))-1000*((u 4)^2+(u 11)^2) + 263008341*(radial (u 4)+radial (u 12))+(-60029911:ℝ)*(turn (u 12)-turn (u 4))-1000*((u 4)^2+(u 12)^2) + 239866740*(radial (u 4)+radial (u 13))+(-108188889:ℝ)*(turn (u 13)-turn (u 4))-1000*((u 4)^2+(u 13)^2)

theorem row4 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad4 u + rem4 u ≤ net4 (fun i => motion (phase t i) (u i)) := by
  compareGap g5 5 4 gap1_0 (2*β) 1
  compareGap g6 6 4 gap2_0 (tau) 2
  compareGap g7 7 4 gap3_0 (tau + 2*β) 3
  compareGap g8 8 4 gap4_0 ((2:ℝ)*tau) 4
  compareGap g9 9 4 gap5_0 ((2:ℝ)*tau + 2*β) 5
  compareGap g10 10 4 gap6_0 ((3:ℝ)*tau) 6
  compareGap g11 11 4 gap7_0 ((3:ℝ)*tau + 2*β) 7
  compareGap g12 4 12 gap6_0 ((3:ℝ)*tau) 6 flip
  compareGap g13 4 13 gap5_1 ((3:ℝ)*tau + -(2*β)) 5 flip
  unfold quad4 rem4 net4
  linear_combination g5 + g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net5 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 5) (v 6) + 599524521*dist2 (v 5) (v 7) + 237584868*dist2 (v 5) (v 8) + 205647359*dist2 (v 5) (v 9) + 144331945*dist2 (v 5) (v 10) + 138354829*dist2 (v 5) (v 11) + 134572749*dist2 (v 5) (v 12) + 138354829*dist2 (v 5) (v 13)
def quad5 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 5-u 6)^2 + (353239847:ℝ)*(u 5-u 7)^2 + (30030727:ℝ)*(u 5-u 8)^2 + (-62640186:ℝ)*(u 5-u 9)^2 + (-104712827:ℝ)*(u 5-u 10)^2 + (-130828327:ℝ)*(u 5-u 11)^2 + (-134572749:ℝ)*(u 5-u 12)^2 + (-130828327:ℝ)*(u 5-u 13)^2
def rem5 (u : ℕ → ℝ) := 619225071*(radial (u 5)+radial (u 6))+(2430333673:ℝ)*(turn (u 6)-turn (u 5))-1000*((u 5)^2+(u 6)^2) + 225727214*(radial (u 5)+radial (u 7))+(468727145:ℝ)*(turn (u 7)-turn (u 5))-1000*((u 5)^2+(u 7)^2) + 196398596*(radial (u 5)+radial (u 8))+(233987715:ℝ)*(turn (u 8)-turn (u 5))-1000*((u 5)^2+(u 8)^2) + 251408319*(radial (u 5)+radial (u 9))+(200491350:ℝ)*(turn (u 9)-turn (u 5))-1000*((u 5)^2+(u 9)^2) + 239866740*(radial (u 5)+radial (u 10))+(108188889:ℝ)*(turn (u 10)-turn (u 5))-1000*((u 5)^2+(u 10)^2) + 263008341*(radial (u 5)+radial (u 11))+(60029911:ℝ)*(turn (u 11)-turn (u 5))-1000*((u 5)^2+(u 11)^2) + 268976325*(radial (u 5)+radial (u 12))+(-6747986:ℝ)*(turn (u 12)-turn (u 5))-1000*((u 5)^2+(u 12)^2) + 263008341*(radial (u 5)+radial (u 13))+(-60029911:ℝ)*(turn (u 13)-turn (u 5))-1000*((u 5)^2+(u 13)^2)

theorem row5 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad5 u + rem5 u ≤ net5 (fun i => motion (phase t i) (u i)) := by
  compareGap g6 6 5 gap1_1 (tau + -(2*β)) 1
  compareGap g7 7 5 gap2_0 (tau) 2
  compareGap g8 8 5 gap3_1 ((2:ℝ)*tau + -(2*β)) 3
  compareGap g9 9 5 gap4_0 ((2:ℝ)*tau) 4
  compareGap g10 10 5 gap5_1 ((3:ℝ)*tau + -(2*β)) 5
  compareGap g11 11 5 gap6_0 ((3:ℝ)*tau) 6
  compareGap g12 5 12 gap7_0 ((3:ℝ)*tau + 2*β) 7 flip
  compareGap g13 5 13 gap6_0 ((3:ℝ)*tau) 6 flip
  unfold quad5 rem5 net5
  linear_combination g6 + g7 + g8 + g9 + g10 + g11 + g12 + g13
def net6 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 6) (v 7) + 599524521*dist2 (v 6) (v 8) + 405663920*dist2 (v 6) (v 9) + 205647359*dist2 (v 6) (v 10) + 183302814*dist2 (v 6) (v 11) + 138354829*dist2 (v 6) (v 12) + 134572749*dist2 (v 6) (v 13)
def quad6 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 6-u 7)^2 + (353239847:ℝ)*(u 6-u 8)^2 + (77887472:ℝ)*(u 6-u 9)^2 + (-62640186:ℝ)*(u 6-u 10)^2 + (-124132666:ℝ)*(u 6-u 11)^2 + (-130828327:ℝ)*(u 6-u 12)^2 + (-134572749:ℝ)*(u 6-u 13)^2
def rem6 (u : ℕ → ℝ) := 449737204*(radial (u 6)+radial (u 7))+(2226430724:ℝ)*(turn (u 7)-turn (u 6))-1000*((u 6)^2+(u 7)^2) + 225727214*(radial (u 6)+radial (u 8))+(468727145:ℝ)*(turn (u 8)-turn (u 6))-1000*((u 6)^2+(u 8)^2) + 295677363*(radial (u 6)+radial (u 9))+(390469137:ℝ)*(turn (u 9)-turn (u 6))-1000*((u 6)^2+(u 9)^2) + 251408319*(radial (u 6)+radial (u 10))+(200491350:ℝ)*(turn (u 10)-turn (u 6))-1000*((u 6)^2+(u 10)^2) + 290260394*(radial (u 6)+radial (u 11))+(148862430:ℝ)*(turn (u 11)-turn (u 6))-1000*((u 6)^2+(u 11)^2) + 263008341*(radial (u 6)+radial (u 12))+(60029911:ℝ)*(turn (u 12)-turn (u 6))-1000*((u 6)^2+(u 12)^2) + 268976325*(radial (u 6)+radial (u 13))+(6747986:ℝ)*(turn (u 13)-turn (u 6))-1000*((u 6)^2+(u 13)^2)

theorem row6 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad6 u + rem6 u ≤ net6 (fun i => motion (phase t i) (u i)) := by
  compareGap g7 7 6 gap1_0 (2*β) 1
  compareGap g8 8 6 gap2_0 (tau) 2
  compareGap g9 9 6 gap3_0 (tau + 2*β) 3
  compareGap g10 10 6 gap4_0 ((2:ℝ)*tau) 4
  compareGap g11 11 6 gap5_0 ((2:ℝ)*tau + 2*β) 5
  compareGap g12 12 6 gap6_0 ((3:ℝ)*tau) 6
  compareGap g13 13 6 gap7_0 ((3:ℝ)*tau + 2*β) 7
  unfold quad6 rem6 net6
  linear_combination g7 + g8 + g9 + g10 + g11 + g12 + g13
def net7 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 7) (v 8) + 599524521*dist2 (v 7) (v 9) + 237584868*dist2 (v 7) (v 10) + 205647359*dist2 (v 7) (v 11) + 144331945*dist2 (v 7) (v 12) + 138354829*dist2 (v 7) (v 13)
def quad7 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 7-u 8)^2 + (353239847:ℝ)*(u 7-u 9)^2 + (30030727:ℝ)*(u 7-u 10)^2 + (-62640186:ℝ)*(u 7-u 11)^2 + (-104712827:ℝ)*(u 7-u 12)^2 + (-130828327:ℝ)*(u 7-u 13)^2
def rem7 (u : ℕ → ℝ) := 619225071*(radial (u 7)+radial (u 8))+(2430333673:ℝ)*(turn (u 8)-turn (u 7))-1000*((u 7)^2+(u 8)^2) + 225727214*(radial (u 7)+radial (u 9))+(468727145:ℝ)*(turn (u 9)-turn (u 7))-1000*((u 7)^2+(u 9)^2) + 196398596*(radial (u 7)+radial (u 10))+(233987715:ℝ)*(turn (u 10)-turn (u 7))-1000*((u 7)^2+(u 10)^2) + 251408319*(radial (u 7)+radial (u 11))+(200491350:ℝ)*(turn (u 11)-turn (u 7))-1000*((u 7)^2+(u 11)^2) + 239866740*(radial (u 7)+radial (u 12))+(108188889:ℝ)*(turn (u 12)-turn (u 7))-1000*((u 7)^2+(u 12)^2) + 263008341*(radial (u 7)+radial (u 13))+(60029911:ℝ)*(turn (u 13)-turn (u 7))-1000*((u 7)^2+(u 13)^2)

theorem row7 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad7 u + rem7 u ≤ net7 (fun i => motion (phase t i) (u i)) := by
  compareGap g8 8 7 gap1_1 (tau + -(2*β)) 1
  compareGap g9 9 7 gap2_0 (tau) 2
  compareGap g10 10 7 gap3_1 ((2:ℝ)*tau + -(2*β)) 3
  compareGap g11 11 7 gap4_0 ((2:ℝ)*tau) 4
  compareGap g12 12 7 gap5_1 ((3:ℝ)*tau + -(2*β)) 5
  compareGap g13 13 7 gap6_0 ((3:ℝ)*tau) 6
  unfold quad7 rem7 net7
  linear_combination g8 + g9 + g10 + g11 + g12 + g13
def net8 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 8) (v 9) + 599524521*dist2 (v 8) (v 10) + 405663920*dist2 (v 8) (v 11) + 205647359*dist2 (v 8) (v 12) + 183302814*dist2 (v 8) (v 13)
def quad8 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 8-u 9)^2 + (353239847:ℝ)*(u 8-u 10)^2 + (77887472:ℝ)*(u 8-u 11)^2 + (-62640186:ℝ)*(u 8-u 12)^2 + (-124132666:ℝ)*(u 8-u 13)^2
def rem8 (u : ℕ → ℝ) := 449737204*(radial (u 8)+radial (u 9))+(2226430724:ℝ)*(turn (u 9)-turn (u 8))-1000*((u 8)^2+(u 9)^2) + 225727214*(radial (u 8)+radial (u 10))+(468727145:ℝ)*(turn (u 10)-turn (u 8))-1000*((u 8)^2+(u 10)^2) + 295677363*(radial (u 8)+radial (u 11))+(390469137:ℝ)*(turn (u 11)-turn (u 8))-1000*((u 8)^2+(u 11)^2) + 251408319*(radial (u 8)+radial (u 12))+(200491350:ℝ)*(turn (u 12)-turn (u 8))-1000*((u 8)^2+(u 12)^2) + 290260394*(radial (u 8)+radial (u 13))+(148862430:ℝ)*(turn (u 13)-turn (u 8))-1000*((u 8)^2+(u 13)^2)

theorem row8 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad8 u + rem8 u ≤ net8 (fun i => motion (phase t i) (u i)) := by
  compareGap g9 9 8 gap1_0 (2*β) 1
  compareGap g10 10 8 gap2_0 (tau) 2
  compareGap g11 11 8 gap3_0 (tau + 2*β) 3
  compareGap g12 12 8 gap4_0 ((2:ℝ)*tau) 4
  compareGap g13 13 8 gap5_0 ((2:ℝ)*tau + 2*β) 5
  unfold quad8 rem8 net8
  linear_combination g9 + g10 + g11 + g12 + g13
def net9 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 9) (v 10) + 599524521*dist2 (v 9) (v 11) + 237584868*dist2 (v 9) (v 12) + 205647359*dist2 (v 9) (v 13)
def quad9 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 9-u 10)^2 + (353239847:ℝ)*(u 9-u 11)^2 + (30030727:ℝ)*(u 9-u 12)^2 + (-62640186:ℝ)*(u 9-u 13)^2
def rem9 (u : ℕ → ℝ) := 619225071*(radial (u 9)+radial (u 10))+(2430333673:ℝ)*(turn (u 10)-turn (u 9))-1000*((u 9)^2+(u 10)^2) + 225727214*(radial (u 9)+radial (u 11))+(468727145:ℝ)*(turn (u 11)-turn (u 9))-1000*((u 9)^2+(u 11)^2) + 196398596*(radial (u 9)+radial (u 12))+(233987715:ℝ)*(turn (u 12)-turn (u 9))-1000*((u 9)^2+(u 12)^2) + 251408319*(radial (u 9)+radial (u 13))+(200491350:ℝ)*(turn (u 13)-turn (u 9))-1000*((u 9)^2+(u 13)^2)

theorem row9 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad9 u + rem9 u ≤ net9 (fun i => motion (phase t i) (u i)) := by
  compareGap g10 10 9 gap1_1 (tau + -(2*β)) 1
  compareGap g11 11 9 gap2_0 (tau) 2
  compareGap g12 12 9 gap3_1 ((2:ℝ)*tau + -(2*β)) 3
  compareGap g13 13 9 gap4_0 ((2:ℝ)*tau) 4
  unfold quad9 rem9 net9
  linear_combination g10 + g11 + g12 + g13
def net10 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 10) (v 11) + 599524521*dist2 (v 10) (v 12) + 405663920*dist2 (v 10) (v 13)
def quad10 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 10-u 11)^2 + (353239847:ℝ)*(u 10-u 12)^2 + (77887472:ℝ)*(u 10-u 13)^2
def rem10 (u : ℕ → ℝ) := 449737204*(radial (u 10)+radial (u 11))+(2226430724:ℝ)*(turn (u 11)-turn (u 10))-1000*((u 10)^2+(u 11)^2) + 225727214*(radial (u 10)+radial (u 12))+(468727145:ℝ)*(turn (u 12)-turn (u 10))-1000*((u 10)^2+(u 12)^2) + 295677363*(radial (u 10)+radial (u 13))+(390469137:ℝ)*(turn (u 13)-turn (u 10))-1000*((u 10)^2+(u 13)^2)

theorem row10 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad10 u + rem10 u ≤ net10 (fun i => motion (phase t i) (u i)) := by
  compareGap g11 11 10 gap1_0 (2*β) 1
  compareGap g12 12 10 gap2_0 (tau) 2
  compareGap g13 13 10 gap3_0 (tau + 2*β) 3
  unfold quad10 rem10 net10
  linear_combination g11 + g12 + g13
def net11 (v : ℕ → ℝ × ℝ) := 5078898448*dist2 (v 11) (v 12) + 599524521*dist2 (v 11) (v 13)
def quad11 (u : ℕ → ℝ) := (4447591370:ℝ)*(u 11-u 12)^2 + (353239847:ℝ)*(u 11-u 13)^2
def rem11 (u : ℕ → ℝ) := 619225071*(radial (u 11)+radial (u 12))+(2430333673:ℝ)*(turn (u 12)-turn (u 11))-1000*((u 11)^2+(u 12)^2) + 225727214*(radial (u 11)+radial (u 13))+(468727145:ℝ)*(turn (u 13)-turn (u 11))-1000*((u 11)^2+(u 13)^2)

theorem row11 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad11 u + rem11 u ≤ net11 (fun i => motion (phase t i) (u i)) := by
  compareGap g12 12 11 gap1_1 (tau + -(2*β)) 1
  compareGap g13 13 11 gap2_0 (tau) 2
  unfold quad11 rem11 net11
  linear_combination g12 + g13
def net12 (v : ℕ → ℝ × ℝ) := 5735859207*dist2 (v 12) (v 13)
def quad12 (u : ℕ → ℝ) := (5194967683:ℝ)*(u 12-u 13)^2
def rem12 (u : ℕ → ℝ) := 449737204*(radial (u 12)+radial (u 13))+(2226430724:ℝ)*(turn (u 13)-turn (u 12))-1000*((u 12)^2+(u 13)^2)

theorem row12 (t : ℝ) (u : ℕ → ℝ) (a : Window t u) :
    quad12 u + rem12 u ≤ net12 (fun i => motion (phase t i) (u i)) := by
  compareGap g13 13 12 gap1_0 (2*β) 1
  unfold quad12 rem12 net12
  linear_combination g13
end
end DiskCover.TwentyTwo.Stress
