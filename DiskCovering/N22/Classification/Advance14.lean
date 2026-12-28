import DiskCovering.N22.Classification.Positions14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

theorem nextNe (i : I) : i ≠ i+1 := (show ∀ i : I, i ≠ i+1 by decide) i

theorem twoAdjust (f : I → ℝ) (i : I) (v b c : ℝ)
    (e : ∀ j, f j ≤ v) (l : f i ≤ b) (r : f (i+1) ≤ c) :
    ∑ j, f j ≤ 5*v+b+c := by
  have k : ∀ j, f j ≤ v+(if j=i then b-v else 0)+(if j=i+1 then c-v else 0) := by
    intro j
    split_ifs with a d d
    · exact (nextNe i (a.symm.trans d)).elim
    · rw [a]; linarith only [l]
    · rw [d]; linarith only [r]
    simpa using e j
  have m := sum_le_sum (s:=univ) (fun j _ => k j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    sum_ite_eq',mem_univ,ite_true] at m
  linarith only [m]

theorem rad (i) : 0.6*T.gap i + T.W i - M ≤ 28.584*deg := by
  have h := T.face i
  obtain ⟨t,x,u,_,_,b,c⟩ := A.tightFace h.face h.out
  have lo := outer A.D _ h.out
  have q (a) (hit : Polar.Hit t (A.D.r a) (x-A.D.φ a)) :
      0 < cos (A.D.φ a-x) ∧
      6*|Winding.turn (A.D.φ a-x)| ≤ 3970000*U+5*(M-T.W i) := by
    rw [← neg_sub] at hit
    obtain ⟨_,_,l,r⟩ := Winding.spec (A.D.φ a-x)
    exact ⟨fromHit (by linarith) (A.D.pos _) hit,
      Center.ordinary lo (T.allow i).hit (T.allow i).cap u (A.D.pos _) (absTurn hit) (abs_le.mpr ⟨l,r.le⟩)⟩
  obtain ⟨a,r⟩ := q _ c
  obtain ⟨d,k⟩ := q _ b
  unfold gap jump deg
  rw [Winding.local_delta a d]
  linarith only [Polar.cycle,r,k,le_abs_self (Winding.turn (A.D.φ (T.q (i+1))-x)),
    neg_le_abs (Winding.turn (A.D.φ (T.q i)-x))]

theorem excessLo : 0 ≤ T.excess :=
  (sum_nonneg (fun j _ => (T.outside j).1)).trans T.errors

theorem advance (i) : T.excess < T.delta i ∧ T.delta i < π := by
  have h := twoAdjust (fun j => 0.6*T.gap j + T.W j - M) i _ (20.9*deg+0.6*T.right i)
    (20.9*deg+0.6*T.left (i+1)) T.rad
    (by linarith only [T.split i,(T.allow i).direction.1])
    (by linarith only [T.split (i+1),(T.allow (i+1)).direction.2])
  have tt : ∑ j, T.gap j = 2*π := T.lap
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,tt,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  have zz := T.excessLo
  unfold delta
  constructor
  · unfold excess at zz ⊢
    unfold deg at h
    unfold M at zz ⊢
    linarith only [h,zz,Polar.cycle,up]
  have cap (j) : T.left j < π/2 ∧ T.right j < π/2 := by
    obtain ⟨t,x,y,p⟩ := T.shape j
    have b := maxHalf (by linarith [p.lo,outer A.D _ (T.face j).out] : 1.94863 ≤ t)
      (A.D.pos _) p.hit p.cap
    constructor <;> linarith only [p.l,p.r,p.cone.2.1,b,Polar.cycle,up]
  linarith only [cap i,cap (i+1)]

def wrap (i j : I) : ℕ := if T.idx i < T.idx j then 0 else 1
def forward (i j : I) := T.center j-T.center i+T.wrap i j*(2*π)
def count (i j : I) := T.idx j + 14*T.wrap i j-T.idx i

theorem countEq (i j) : (T.count i j:ℝ) = T.idx j + 14*(T.wrap i j:ℝ)-(T.idx i:ℝ) := by
  unfold count
  rw [Nat.cast_sub (by unfold wrap;have := T.small i;split <;> omega)]
  push_cast
  rfl

theorem travel {i j} (ne : i ≠ j) : 1 ≤ T.count i j ∧
    0 ≤ T.start j-T.stop i+T.wrap i j*(2*π) ∧
    T.start j-T.stop i+T.wrap i j*(2*π) ≤ 2*((T.count i j:ℝ)-1)*M := by
  have a := T.small i
  have b := T.small j
  have c := T.ix.ne ne
  rw [T.countEq]
  unfold start stop count wrap
  split
  · have h := span A (show T.idx i+1 ≤ T.idx j by omega) (by omega)
    push_cast at h ⊢
    refine ⟨by omega,?_,?_⟩ <;> linarith only [h]
  have h := span A (show T.idx i+1 ≤ 14 by omega) le_rfl
  have k := span A (Nat.zero_le (T.idx j)) (by omega)
  push_cast at h k ⊢
  refine ⟨by omega,?_,?_⟩ <;> linarith only [h,k,A.lap]

theorem rev {i j} (ne : i ≠ j) : T.forward i j+T.forward j i = 2*π ∧
    T.count i j + T.count j i = 14 := by
  have a := T.small i
  have b := T.small j
  have c := T.ix.ne ne
  unfold forward count wrap
  split_ifs <;> try omega
  all_goals exact ⟨by push_cast;ring,by omega⟩

theorem fwdLo {i j} (ne : i ≠ j) : -T.excess ≤ T.forward i j := by
  unfold forward
  linarith only [T.pair ne,T.outside i,T.outside j,(T.travel ne).2.1]

theorem fwdHi {i j} (ne : i ≠ j) :
    T.forward i j ≤ T.W i+T.W j+2*((T.count i j:ℝ)-1)*M := by
  unfold forward
  linarith only [(T.travel ne).2.2,abs_le.mp (T.endpoints i).2,abs_le.mp (T.endpoints j).1]

theorem actual (i) : T.forward i (i+1)=T.delta i := by
  have k := T.advance i
  have a := T.fwdLo (nextNe i)
  have b := T.fwdLo (nextNe i).symm
  have c := (T.rev (nextNe i)).1
  have e : ∃ k : ℤ, T.forward i (i+1)-T.delta i=k*(2*π) := by
    obtain ⟨u,p⟩ := T.lift i
    obtain ⟨v,q⟩ := T.lift (i+1)
    obtain ⟨w,r⟩ := T.deltaLift i
    refine ⟨u-v+w+T.wrap i (i+1),?_⟩
    unfold forward
    rw [p,q,r]
    push_cast
    ring
  obtain ⟨j,u⟩ := e
  rcases lt_trichotomy j 0 with m|m|m
  · have l : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith only [k,u,a,mul_le_mul_of_nonneg_right l pi_pos.le]
  · rw [m] at u;norm_num at u;linarith only [u]
  have l : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  linarith only [k,u,b,c,mul_le_mul_of_nonneg_right l pi_pos.le]
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
