import Pinned23
import Minor23_0
import Minor23_8
import Minor23_16
import Minor23_24
import Minor23_32
import Minor23_40
import Minor23_48
import Minor23_56
import Minor23_64
import Minor23_72
import Minor23_80
import Minor23_88
import Minor23_96
import Minor23_104
import Minor23_112
namespace Cover23
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 72000000
set_option maxRecDepth 20000
def shift (Y : Frame) (i : ℕ) := Y i-X i
def component (Y : Frame) (i : ℕ) :=
  if i%2=0 then (shift Y (i/2)).1 else (shift Y (i/2)).2
theorem vec_shift (Y : Frame) (i : Fin 99) :
    vec Y i - vec X i = shift Y (ends i).1 - shift Y (ends i).2 := by
  unfold vec shift
  abel

private theorem bar (Y : Frame) (i : Fin 99) {k m a b c : ℝ}
    (v : Minor k m (vec X i) a b c) :
    let t := shift Y (ends i).1 - shift Y (ends i).2
    quad a b c t.1 t.2 ≤ energy k m (vec X i) (vec Y i) := by
  have h := v.bound (vec Y i)
  rw [vec_shift] at h
  exact h

private theorem push {x : ℕ → ℝ} {b : Schur.Block} {bs : List Schur.Block}
    {u v : ℝ} (h : Schur.sumQ 120 x bs ≤ u) (t : Schur.energy 120 x b ≤ v) :
    Schur.sumQ 120 x (b::bs) ≤ u+v := add_le_add h t

private theorem base {x : ℕ → ℝ} {b : Schur.Block} {u : ℝ} (t : Schur.energy 120 x b ≤ u) :
    Schur.sumQ 120 x [b] ≤ u := by simpa [Schur.sumQ] using t

theorem positive (Y : Frame) (pin : Y 60 = X 60) :
    0 ≤ (∑ i, energy (weight i-4*Independent23.Stress.budget) (16*weight i) (vec X i) (vec Y i)) +
      ∑ i, energy (-(radial i+(6/125:ℝ)^2/40)) (1/10) (arc X i) (arc Y i) := by
  have zero : shift Y 60 = 0 := by unfold shift; rw [pin,sub_self]
  let x := component Y
  rw [expand99,expand14]
  apply le_trans (pinned x)
  simp only [← add_assoc]
  iterate 112 refine push ?_ ?_
  refine base ?_
  all_goals
    simp (config := {decide := true}) only [Schur.energy, Schur.coord, Int.cast_ofNat,
      Int.cast_neg, ite_true, ite_false, sub_zero]
  · exact bar Y 0 mb0
  · exact bar Y 1 mb1
  · have h := mb2.bound (vec Y 2)
    rw [vec_shift] at h
    rw [show (ends 2).1 = 60 by decide +kernel,zero] at h
    exact h
  · have h := mb3.bound (vec Y 3)
    rw [vec_shift] at h
    rw [show (ends 3).1 = 60 by decide +kernel,zero] at h
    exact h
  · exact bar Y 4 mb4
  · exact bar Y 5 mb5
  · exact bar Y 6 mb6
  · exact bar Y 7 mb7
  · exact bar Y 8 mb8
  · exact bar Y 9 mb9
  · exact bar Y 10 mb10
  · exact bar Y 11 mb11
  · exact bar Y 12 mb12
  · exact bar Y 13 mb13
  · exact bar Y 14 mb14
  · exact bar Y 15 mb15
  · exact bar Y 16 mb16
  · exact bar Y 17 mb17
  · exact bar Y 18 mb18
  · exact bar Y 19 mb19
  · exact bar Y 20 mb20
  · exact bar Y 21 mb21
  · exact bar Y 22 mb22
  · exact bar Y 23 mb23
  · exact bar Y 24 mb24
  · exact bar Y 25 mb25
  · exact bar Y 26 mb26
  · exact bar Y 27 mb27
  · exact bar Y 28 mb28
  · exact bar Y 29 mb29
  · exact bar Y 30 mb30
  · exact bar Y 31 mb31
  · exact bar Y 32 mb32
  · exact bar Y 33 mb33
  · exact bar Y 34 mb34
  · exact bar Y 35 mb35
  · exact bar Y 36 mb36
  · exact bar Y 37 mb37
  · exact bar Y 38 mb38
  · exact bar Y 39 mb39
  · exact bar Y 40 mb40
  · exact bar Y 41 mb41
  · exact bar Y 42 mb42
  · exact bar Y 43 mb43
  · exact bar Y 44 mb44
  · exact bar Y 45 mb45
  · exact bar Y 46 mb46
  · exact bar Y 47 mb47
  · exact bar Y 48 mb48
  · exact bar Y 49 mb49
  · exact bar Y 50 mb50
  · exact bar Y 51 mb51
  · exact bar Y 52 mb52
  · exact bar Y 53 mb53
  · exact bar Y 54 mb54
  · exact bar Y 55 mb55
  · exact bar Y 56 mb56
  · exact bar Y 57 mb57
  · exact bar Y 58 mb58
  · exact bar Y 59 mb59
  · exact bar Y 60 mb60
  · exact bar Y 61 mb61
  · exact bar Y 62 mb62
  · exact bar Y 63 mb63
  · exact bar Y 64 mb64
  · exact bar Y 65 mb65
  · exact bar Y 66 mb66
  · exact bar Y 67 mb67
  · exact bar Y 68 mb68
  · exact bar Y 69 mb69
  · exact bar Y 70 mb70
  · exact bar Y 71 mb71
  · exact bar Y 72 mb72
  · exact bar Y 73 mb73
  · exact bar Y 74 mb74
  · exact bar Y 75 mb75
  · exact bar Y 76 mb76
  · exact bar Y 77 mb77
  · exact bar Y 78 mb78
  · exact bar Y 79 mb79
  · exact bar Y 80 mb80
  · exact bar Y 81 mb81
  · exact bar Y 82 mb82
  · exact bar Y 83 mb83
  · exact bar Y 84 mb84
  · exact bar Y 85 mb85
  · exact bar Y 86 mb86
  · exact bar Y 87 mb87
  · exact bar Y 88 mb88
  · exact bar Y 89 mb89
  · exact bar Y 90 mb90
  · exact bar Y 91 mb91
  · exact bar Y 92 mb92
  · exact bar Y 93 mb93
  · exact bar Y 94 mb94
  · exact bar Y 95 mb95
  · exact bar Y 96 mb96
  · exact bar Y 97 mb97
  · exact bar Y 98 mb98
  · exact mb99.bound (arc Y 0)
  · exact mb100.bound (arc Y 1)
  · exact mb101.bound (arc Y 2)
  · exact mb102.bound (arc Y 3)
  · exact mb103.bound (arc Y 4)
  · exact mb104.bound (arc Y 5)
  · exact mb105.bound (arc Y 6)
  · exact mb106.bound (arc Y 7)
  · exact mb107.bound (arc Y 8)
  · exact mb108.bound (arc Y 9)
  · exact mb109.bound (arc Y 10)
  · exact mb110.bound (arc Y 11)
  · exact mb111.bound (arc Y 12)
  · exact mb112.bound (arc Y 13)
#print axioms positive
end
end Cover23
