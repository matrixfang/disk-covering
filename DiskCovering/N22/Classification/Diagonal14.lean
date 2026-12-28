import DiskCovering.N22.Classification.Steps14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

open Winding

theorem commonCone {i j} (e : edge g (T.o i) (T.o j)) (hi : T.forward i j ≤ π) :
    ∃ a b, Cone (A.D.r (T.o i)) a ∧ Cone (A.D.r (T.o j)) b ∧
      T.forward i j ≤ a+b ∧ a+b ≤ 1716000*U := by
  have w := edge_distance A.wit e
  let m : P := (((z (T.o i)).1+(z (T.o j)).1)/2, ((z (T.o i)).2+(z (T.o j)).2)/2)
  obtain ⟨t,y,p,_,_,u,v⟩ := liftPolar m R 0 (by norm_num [R])
  let x k := Winding.turn (A.D.φ (T.o k)-y)
  have cone (k) (b : d m (z (T.o k)) ≤ s) :
      Cone (A.D.r (T.o k)) |x k| ∧ |x k| ≤ 858000*U := by
    have a := A.scaled u v b
    rw [← neg_sub] at a
    have f := absTurn a
    have h : Polar.Hit (A.D.r (T.o k)) t |x k| := by
      unfold Polar.Hit at f ⊢
      unfold x
      linarith only [f]
    obtain ⟨_,_,l,r⟩ := spec (A.D.φ (T.o k)-y)
    have q := abs_le.mpr ⟨l,r.le⟩
    have lo : 1.94863 ≤ A.D.r (T.o k) := by linarith [outer A.D _ (T.face k).out]
    exact ⟨coneHit lo p (abs_nonneg _) q h,maxHalf lo p h q⟩
  obtain ⟨a,f⟩ := cone i (by simp only [d,m] at w ⊢; linarith only [w])
  obtain ⟨b,h⟩ := cone j (by simp only [d,m] at w ⊢; linarith only [w])
  refine ⟨_,_,a,b,?_,by linarith only [f,h]⟩
  obtain ⟨r,α,_⟩ := spec (A.D.φ (T.o i)-y)
  obtain ⟨l,β,_⟩ := spec (A.D.φ (T.o j)-y)
  obtain ⟨k,c⟩ := T.lift i
  obtain ⟨n,d⟩ := T.lift j
  have eq : T.forward i j=x j-x i+((l-r+k-n+T.wrap i j:ℤ):ℝ)*(2*π) := by
    unfold forward x
    rw [α,β,c,d,zsmul_eq_mul,zsmul_eq_mul]
    push_cast
    ring
  by_cases q : l-r+k-n+(T.wrap i j:ℤ) ≤ 0
  · have t : ((l-r+k-n+T.wrap i j:ℤ):ℝ) ≤ 0 := by exact_mod_cast q
    linarith only [eq,mul_nonpos_of_nonpos_of_nonneg t pi_pos.le,le_abs_self (x j),neg_le_abs (x i)]
  have t : (1:ℝ) ≤ ((l-r+k-n+T.wrap i j:ℤ):ℝ) := by
    exact_mod_cast (show 1 ≤ l-r+k-n+(T.wrap i j:ℤ) by omega)
  linarith only [eq,hi,mul_le_mul_of_nonneg_right t pi_pos.le,abs_le.mp f,abs_le.mp h,Polar.cycle,up]

theorem adjacent (i) : ¬edge g (T.o i) (T.o (i+1)) := by
  intro e
  obtain ⟨a,b,l,r,h,_⟩ := T.commonCone e (by rw [T.actual];exact (T.advance i).2.le)
  rw [T.actual] at h
  have u := twoAdjust (fun j => 0.4*T.gap j + T.W j - M) i (18.15*deg)
    (13.66*deg+0.5*T.W i+0.5*M+0.17*T.right i-0.67*a)
    (13.66*deg+0.5*T.W (i+1)+0.5*M+0.17*T.left (i+1)-0.67*b)
    (fun j => (T.allow j).outerCap) (by linarith only [((T.allow i).diag l).2])
    (by linarith only [((T.allow (i+1)).diag r).1])
  have tt : ∑ j, T.gap j = 2*π := T.lap
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,tt,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at u
  have v := T.spareLe i
  simp only [spare,T.even,excess,delta,Nat.cast_ofNat,M,deg] at u h v
  linarith only [u,h,v,Polar.cycle,up]

theorem index (i) : T.idx i=(T.idx 0+2*i.val)%14 := by
  induction i using Fin.induction with
  | zero => simp [Nat.mod_eq_of_lt (T.small 0)]
  | succ i ih =>
    rw [show i.succ=(i.castSucc : I)+1 by apply Fin.ext;rw [Fin.val_add];simp;omega,
      T.stride,ih]
    simp only [Fin.val_add,Fin.val_one,Fin.val_castSucc]
    omega

theorem long {i j} (ne : i ≠ j) (k : i+1 ≠ j) : 4 ≤ T.count i j := by
  have a := (T.travel ne).1
  have b := T.index i
  have c := T.index j
  have u := T.stride i
  have d := T.ix.ne k
  unfold count wrap at a ⊢
  split_ifs at a ⊢ <;> omega

theorem noOuter (i j) (ne : i ≠ j) : ¬edge g (T.o i) (T.o j) := by
  have one {a b} (h : a ≠ b) (e : edge g (T.o a) (T.o b)) (hi : T.forward a b ≤ π) : False := by
    by_cases k : a+1=b
    · subst b; exact T.adjacent _ e
    obtain ⟨_,_,_,_,z,x⟩ := T.commonCone e hi
    have p := T.long h k
    have q := T.rev h
    have l : (T.count b a:ℝ) ≤ 10 := by exact_mod_cast (show T.count b a ≤ 10 by omega)
    have r := mul_le_mul_of_nonneg_right l (by unfold M;have := up;positivity : 0 ≤ M)
    have w := T.fwdHi h.symm
    have y := (T.allow a).top
    have t := (T.allow b).top
    simp only [M] at r w y t
    linarith only [w,r,y,t,q.1,z,x,up,Polar.cycle]
  intro e
  by_cases k : T.forward i j ≤ π
  · exact one ne e k
  obtain ⟨f,m,h,t⟩ := e
  exact one ne.symm ⟨f,m,t,h⟩ (by linarith only [k,(T.rev ne).1])
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
