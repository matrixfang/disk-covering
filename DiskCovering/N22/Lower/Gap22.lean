import DiskCovering.N22.Classification.Phase22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
set_option maxHeartbeats 2000000
theorem nt2 : Near (2*tau) (-0.2225209339563) (0.9749279121818) 0.0000000000001 := by
  rw [show (2:ℝ)*tau = tau + tau by ring]
  exact (tauNear).plus tauNear (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem nt3 : Near (3*tau) (-0.9009688679024) (0.4338837391176) 0.0000000000010 := by
  rw [show (3:ℝ)*tau = (2:ℝ)*tau + tau by ring]
  exact (nt2).plus tauNear (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gap1_0 (t u v : ℝ)
    (lo : 0 ≤ (2*β)+(v-u)) (hi : (2*β)+(v-u) ≤ 1*0.51271) :
    (5194967683:ℝ)*(v-u)^2 + 449737204*(radial u+radial v)+(2226430724:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 5735859207*dist2 (motion t u) (motion (t+(2*β)) v) := by
  have z := betaNear
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(9057:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=2*β) (y:=(2*β)+(v-u)) (d:=0.11411) (c:=0.92159193) (s:=0.38816003)
      (k:=(9057:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap1_1 (t u v : ℝ)
    (lo : 0 ≤ (tau + -(2*β))+(v-u)) (hi : (tau + -(2*β))+(v-u) ≤ 1*0.51271) :
    (4447591370:ℝ)*(v-u)^2 + 619225071*(radial u+radial v)+(2430333673:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 5078898448*dist2 (motion t u) (motion (t+(tau + -(2*β))) v) := by
  have z : Near (tau + -(2*β)) (0.878078886769) (0.478515902149) 0.0000000001 :=
    tauNear.plus betaNear.neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(8757:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=tau + -(2*β)) (y:=(tau + -(2*β))+(v-u)) (d:=0.01378) (c:=0.87807879) (s:=0.47851600)
      (k:=(8757:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap2_0 (t u v : ℝ)
    (lo : 0 ≤ (tau)+(v-u)) (hi : (tau)+(v-u) ≤ 2*0.51271) :
    (353239847:ℝ)*(v-u)^2 + 225727214*(radial u+radial v)+(468727145:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 599524521*dist2 (motion t u) (motion (t+(tau)) v) := by
  have z := tauNear
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(5892:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=tau) (y:=(tau)+(v-u)) (d:=0.12786) (c:=0.62348970) (s:=0.78183158)
      (k:=(5892:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap3_0 (t u v : ℝ)
    (lo : 0 ≤ (tau + 2*β)+(v-u)) (hi : (tau + 2*β)+(v-u) ≤ 3*0.51271) :
    (77887472:ℝ)*(v-u)^2 + 295677363*(radial u+radial v)+(390469137:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 405663920*dist2 (motion t u) (motion (t+(tau + 2*β)) v) := by
  have z : Near (tau + 2*β) (0.271127575457) (0.962543421268) 0.0000000001 :=
    tauNear.plus betaNear (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(1920:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=tau + 2*β) (y:=(tau + 2*β)+(v-u)) (d:=0.24193) (c:=0.27112748) (s:=0.96254352)
      (k:=(1920:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap3_1 (t u v : ℝ)
    (lo : 0 ≤ ((2:ℝ)*tau + -(2*β))+(v-u)) (hi : ((2:ℝ)*tau + -(2*β))+(v-u) ≤ 3*0.51271) :
    (30030727:ℝ)*(v-u)^2 + 196398596*(radial u+radial v)+(233987715:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 237584868*dist2 (motion t u) (motion (t+((2:ℝ)*tau + -(2*β))) v) := by
  have z : Near ((2:ℝ)*tau + -(2*β)) (0.173354433966) (0.984859502784) 0.0000000001 :=
    nt2.plus betaNear.neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(1264:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=(2:ℝ)*tau + -(2*β)) (y:=((2:ℝ)*tau + -(2*β))+(v-u)) (d:=0.14160) (c:=0.17335433) (s:=0.98485960)
      (k:=(1264:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap4_0 (t u v : ℝ)
    (lo : 0 ≤ ((2:ℝ)*tau)+(v-u)) (hi : ((2:ℝ)*tau)+(v-u) ≤ 4*0.51271) :
    (-62640186:ℝ)*(v-u)^2 + 251408319*(radial u+radial v)+(200491350:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 205647359*dist2 (motion t u) (motion (t+((2:ℝ)*tau)) v) := by
  have z := nt2
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(-3046:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=(2:ℝ)*tau) (y:=((2:ℝ)*tau)+(v-u)) (d:=0.25568) (c:=-0.22252103) (s:=0.97492801)
      (k:=(-3046:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap5_0 (t u v : ℝ)
    (lo : 0 ≤ ((2:ℝ)*tau + 2*β)+(v-u)) (hi : ((2:ℝ)*tau + 2*β)+(v-u) ≤ 5*0.51271) :
    (-124132666:ℝ)*(v-u)^2 + 290260394*(radial u+radial v)+(148862430:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 183302814*dist2 (motion t u) (motion (t+((2:ℝ)*tau + 2*β)) v) := by
  have z : Near ((2:ℝ)*tau + 2*β) (-0.583501471690) (0.812112081265) 0.0000000001 :=
    nt2.plus betaNear (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(-6772:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=(2:ℝ)*tau + 2*β) (y:=((2:ℝ)*tau + 2*β)+(v-u)) (d:=0.36976) (c:=-0.58350157) (s:=0.81211218)
      (k:=(-6772:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap5_1 (t u v : ℝ)
    (lo : 0 ≤ ((3:ℝ)*tau + -(2*β))+(v-u)) (hi : ((3:ℝ)*tau + -(2*β))+(v-u) ≤ 5*0.51271) :
    (-104712827:ℝ)*(v-u)^2 + 239866740*(radial u+radial v)+(108188889:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 144331945*dist2 (motion t u) (motion (t+((3:ℝ)*tau + -(2*β))) v) := by
  have z : Near ((3:ℝ)*tau + -(2*β)) (-0.661909443400) (0.749583810350) 0.0000000001 :=
    nt3.plus betaNear.neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(-7255:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=(3:ℝ)*tau + -(2*β)) (y:=((3:ℝ)*tau + -(2*β))+(v-u)) (d:=0.26943) (c:=-0.66190954) (s:=0.74958391)
      (k:=(-7255:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap6_0 (t u v : ℝ)
    (lo : 0 ≤ ((3:ℝ)*tau)+(v-u)) (hi : ((3:ℝ)*tau)+(v-u) ≤ 6*0.51271) :
    (-130828327:ℝ)*(v-u)^2 + 263008341*(radial u+radial v)+(60029911:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 138354829*dist2 (motion t u) (motion (t+((3:ℝ)*tau)) v) := by
  have z := nt3
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(-9456:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  obtain ⟨bl,bh⟩ := phaseBounds
  have pl := pi_gt_d20
  have ph := pi_lt_d20
  have th : tau = 2*π/7 := by unfold tau h; ring
  simpa only [add_sub_cancel_left] using
    (arcCap (x:=(3:ℝ)*tau) (y:=((3:ℝ)*tau)+(v-u)) (d:=0.38350) (c:=-0.90096897) (s:=0.43388384)
      (k:=(-9456:ℝ)/10000) (by linarith) lo (by linarith)
      (by linarith) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem gap7_0 (t u v : ℝ)
    (_lo : 0 ≤ ((3:ℝ)*tau + 2*β)+(v-u)) (_hi : ((3:ℝ)*tau + 2*β)+(v-u) ≤ 7*0.51271) :
    (-134572749:ℝ)*(v-u)^2 + 268976325*(radial u+radial v)+(6747986:ℝ)*(turn v-turn u)-1000*(u^2+v^2)
      ≤ 134572749*dist2 (motion t u) (motion (t+((3:ℝ)*tau + 2*β)) v) := by
  have z : Near ((3:ℝ)*tau + 2*β) (-0.998742009393) (0.050143780001) 0.0000000001 :=
    nt3.plus betaNear (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Near at z
  rw [abs_le,abs_le] at z
  refine pairBound (k:=(-10000:ℝ)/10000) (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
  simpa only [add_sub_cancel_left] using (arcMinorant (x:=(3:ℝ)*tau + 2*β) (y:=((3:ℝ)*tau + 2*β)+(v-u)) (k:=(-10000:ℝ)/10000) (fun t _ => by norm_num; exact neg_one_le_cos t))

end DiskCover.TwentyTwo.Stress
