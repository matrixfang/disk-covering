import DiskCovering.N22.Classification.Advance14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

def steps (i) := T.count i (i+1)
def spare (i) := T.W i+T.W (i+1)+2*((T.steps i:ℝ)-1)*M-T.delta i

theorem stepSum : ∑ i, T.steps i = 14 := by
  have e : ∑ i, T.forward i (i+1) = 2*π := by simp only [T.actual,T.totalDelta]
  have eq (f : I → ℝ) : ∑ i, f (i+1)=∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) f
  unfold forward at e
  rw [sum_add_distrib,sum_sub_distrib,eq,sub_self,zero_add,← sum_mul] at e
  have v : ∑ i, (T.wrap i (i+1):ℝ) = 1 := by
    apply mul_right_cancel₀ (by positivity : 2*π ≠ 0)
    rwa [one_mul]
  suffices (∑ i, (T.steps i:ℝ)) = 14 by exact_mod_cast this
  simp only [steps,T.countEq,sum_sub_distrib,sum_add_distrib,← mul_sum,v]
  rw [eq (fun i => T.idx i)]
  ring

theorem spareSum : ∑ i, T.spare i = 2*T.excess := by
  have e : ∑ i, T.W (i+1)=∑ i, T.W i := Equiv.sum_comp (Equiv.addRight 1) T.W
  unfold spare excess
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,e,← sum_mul,← mul_sum,
    sum_sub_distrib,← Nat.cast_sum,T.stepSum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,T.totalDelta]
  push_cast
  ring

theorem sparePos (i) : 0 ≤ T.spare i := by
  unfold spare steps
  rw [← T.actual]
  exact sub_nonneg.mpr (T.fwdHi (nextNe i))

theorem spareLe (i) : T.spare i ≤ 2*T.excess := by
  rw [← T.spareSum]
  exact single_le_sum (f:=T.spare) (fun j _ => T.sparePos j) (mem_univ i)

theorem forbid (r l) (a : T.steps r=1) (b : 3 ≤ T.steps l) : False := by
  have ne : r ≠ l := by intro e;rw [e] at a;omega
  have v := T.combine T.W T.allow r l ne
  have p := T.sparePos r
  have q := T.spareLe l
  unfold spare at p q
  rw [a,Nat.cast_one] at p
  have e : (3:ℝ) ≤ T.steps l := by exact_mod_cast b
  have n := mul_le_mul_of_nonneg_right e (by unfold M;have := up;positivity : 0 ≤ M)
  have u := T.excessLo
  unfold excess at u q
  simp only [M,deg] at v p q u n
  linarith only [v,p,q,u,n,up,Polar.cycle]

theorem even (i) : T.steps i=2 := by
  have p := T.stepSum
  have b : ∑ _j : I, (2:ℕ) = 14 := by simp
  have h : ∀ j, 2 ≤ T.steps j := by
    intro r
    by_contra! a
    have low : 1 ≤ T.steps r := (T.travel (nextNe r)).1
    have e : ∀ j, T.steps j ≤ 2 := by
      intro j
      by_contra! k
      exact T.forbid r j (by omega) k
    have k := sum_lt_sum (s:=univ) (fun j _ => e j) ⟨r,mem_univ _,a⟩
    omega
  by_contra e
  have k := sum_lt_sum (s:=univ) (fun j _ => h j) ⟨i,mem_univ _,lt_of_le_of_ne (h i) (Ne.symm e)⟩
  omega

theorem stride (i) : T.idx (i+1)=(T.idx i+2)%14 := by
  have e := T.even i
  have a := T.small i
  have b := T.small (i+1)
  unfold steps count wrap at e
  split at e <;> omega
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
