import DiskCovering.N22.Classification.NoChord14
import DiskCovering.N22.Classification.Limits14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center Winding
noncomputable section
set_option maxHeartbeats 2400000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)
def left (i : I) := Winding.turn (A.D.φ (T.o i)-A.D.φ (T.q i))
def right (i : I) := Winding.turn (A.D.φ (T.q (i+1))-A.D.φ (T.o i))
def delta (i : I) := T.right i + T.left (i+1)

theorem split (i) : T.gap i = T.left i + T.right i := by
  have f := T.face i
  obtain ⟨t,x,lo,_,a,b,c⟩ := A.tightFace f.face f.out
  have u := outer A.D _ f.out
  have co (k) (h : Polar.Hit t (A.D.r k) (x-A.D.φ k)) : 0 < cos (A.D.φ k-x) :=
    fromHit (by linarith : 1 ≤ t) (A.D.pos k) (by rwa [neg_sub])
  unfold gap left right jump
  rw [local_delta (co _ c) (co _ b),diff (co _ c) (co _ a),diff (co _ a) (co _ b)]
  ring

theorem totalDelta : ∑ i, T.delta i = 2*π := by
  have h : ∑ i, T.gap i = 2*π := T.lap
  unfold delta
  rw [sum_add_distrib,show ∑ i, T.left (i+1)=∑ i, T.left i from
    Equiv.sum_comp (Equiv.addRight 1) T.left,add_comm,← sum_add_distrib]
  simpa only [← T.split] using h

theorem deltaLift (i) : ∃ k : ℤ, T.delta i =
    A.D.φ (T.o (i+1))-A.D.φ (T.o i) - k*(2*π) := by
  obtain ⟨k,p,_⟩ := spec (A.D.φ (T.q (i+1))-A.D.φ (T.o i))
  obtain ⟨j,q,_⟩ := spec (A.D.φ (T.o (i+1))-A.D.φ (T.q (i+1)))
  refine ⟨k+j,?_⟩
  unfold delta right left
  rw [p,q,Int.cast_add,zsmul_eq_mul,zsmul_eq_mul]
  ring

structure Shape (i : I) (t x y : ℝ) : Prop where
  lo : A.D.r (T.o i)-1 ≤ t
  hi : t ≤ R
  cone : Cone t x
  pos : 0 ≤ y
  cap : y ≤ π
  hit : Polar.Hit t (A.D.r (T.o i)) y
  upper : T.gap i ≤ 2*x
  l : T.left i ≤ x+y
  r : T.right i ≤ x+y
  shortL : 0.52*T.gap i-0.23*T.left i ≤ 0.81*x+0.23*y
  shortR : 0.52*T.gap i-0.23*T.right i ≤ 0.81*x+0.23*y
  diagL : 0.4*T.gap i-0.17*T.left i ≤ 0.63*x+0.17*y
  diagR : 0.4*T.gap i-0.17*T.right i ≤ 0.63*x+0.17*y

theorem shape (i) : ∃ t x y, T.Shape i t x y := by
  have f := T.face i
  obtain ⟨t,a,lo,hi,p,q,r⟩ := A.tightFace f.face f.out
  have u := outer A.D _ f.out
  have ht : 1.94863 ≤ t := by linarith
  let k (j) := Winding.turn (A.D.φ j-a)
  have co (j) (h : Polar.Hit t (A.D.r j) (a-A.D.φ j)) :
      0 < cos (A.D.φ j-a) ∧ |k j| ≤ π ∧ Polar.Hit t (A.D.r j) |k j| ∧ Cone t |k j| := by
    obtain ⟨_,_,l,b⟩ := spec (A.D.φ j-a)
    have le : |k j| ≤ π := abs_le.mpr ⟨l,b.le⟩
    rw [← neg_sub] at h
    exact ⟨fromHit (by linarith) (A.D.pos _) h,le,absTurn h,
      coneHit ht (A.D.pos _) (abs_nonneg _) le (absTurn h)⟩
  obtain ⟨cp,p₁,p₂,_⟩ := co _ p
  obtain ⟨cq,_,_,q₁⟩ := co _ q
  obtain ⟨cr,_,_,r₁⟩ := co _ r
  let x := max |k (T.q i)| |k (T.q (i+1))|
  have z : Cone t x := by
    unfold x
    rcases le_total |k (T.q i)| |k (T.q (i+1))| with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have l : T.left i = k (T.o i)-k (T.q i) := diff cr cp
  have b : T.right i = k (T.q (i+1))-k (T.o i) := diff cp cq
  have ll : -k (T.q i) ≤ x := (neg_le_abs _).trans (le_max_left ..)
  have rr : k (T.q (i+1)) ≤ x := (le_abs_self _).trans (le_max_right ..)
  refine ⟨t,x,|k (T.o i)|,lo,hi,z,abs_nonneg _,p₁,p₂,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith only [ll,rr,l,b,T.split i,le_abs_self (k (T.o i)),neg_le_abs (k (T.o i))]

end
end DiskCover.TwentyTwo.Annulus.Band.Ring
