import DiskCovering.N22.Classification.Single14
import DiskCovering.N22.Classification.Loop14

namespace DiskCover.TwentyTwo.Annulus
open Real Plantri Plantri.FixedRim Finset Polar Polar.Center Winding
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

theorem absTurn {t r a : ℝ} (h : Polar.Hit t r (-a)) :
    Polar.Hit t r |Winding.turn a| := by
  obtain ⟨k,p,_⟩ := spec a
  unfold Polar.Hit at *
  rw [cos_abs,p,zsmul_eq_mul,cos_sub_int_mul_two_pi]
  rwa [cos_neg] at h

namespace Band
variable (A : Band g z s)

theorem shadow {a b : Label} (ho : a ∈ A.D.B) (h : edge g a b) :
    let y := Winding.turn (A.D.φ b-A.D.φ a)
    |y| ≤ 1190000*U ∧ 6*|y| ≤ 6580000*U+5*loss A.D a := by
  have d := edge_distance A.wit h
  have p (x : Label) : A.D.r x/2*cos (A.D.φ x) = R/2*(z x).1 ∧
      A.D.r x/2*sin (A.D.φ x) = R/2*(z x).2 := by
    constructor
    · linear_combination (A.xy x).1 / 2
    · linear_combination (A.xy x).2 / 2
  have bnd : (R/2)^2*(4*s)<1 := by have := A.lt;unfold cutoff at this;unfold R;linarith
  have u := Polar.scaled (R:=R/2) (by norm_num [R]) bnd d
  have j := polarHit (x:=A.D.φ a) (t:=A.D.r a/2) (p:=z b) (p b).1 (p b).2
    (by rwa [(p a).1,(p a).2])
  have t := absTurn (a:=A.D.φ b-A.D.φ a) (by rwa [neg_sub] : Polar.Hit (A.D.r a/2)
    (A.D.r b/2) (-(A.D.φ b-A.D.φ a)))
  obtain ⟨_,_,l,r⟩ := spec (A.D.φ b-A.D.φ a)
  exact pairHalf (outer A.D a ho) (A.D.rim a ho) (A.D.cap a ho).2 (A.D.pos b)
    t (abs_le.mpr ⟨l,r.le⟩)

structure Support (i j o : Label) : Prop where
  out : o ∈ A.D.B
  face : cyclic g o j i

variable {A} {i j o : Label}
theorem Support.edges (h : A.Support i j o) : edge g o i ∧ edge g o j := by
  rcases h.face with t|t|t <;> exact ⟨⟨_,t,by simp,by simp⟩,⟨_,t,by simp,by simp⟩⟩

theorem Support.bound (h : A.Support i j o) :
    Winding.turn (A.D.φ j-A.D.φ i) = A.jump i j ∧
    |A.jump i j| ≤ 1716000*U ∧ 3*A.jump i j ≤ 3970000*U+5*loss A.D o := by
  obtain ⟨t,x,u,_,_,b,c⟩ := A.tightFace h.face h.out
  have lo := outer A.D o h.out
  have ht : 1.94863 ≤ t := by linarith
  have q (a) (hit : Polar.Hit t (A.D.r a) (x-A.D.φ a)) :
      0 < cos (A.D.φ a-x) ∧ |Winding.turn (A.D.φ a-x)| ≤ 858000*U ∧
      6*|Winding.turn (A.D.φ a-x)| ≤ 3970000*U+5*loss A.D o := by
    rw [← neg_sub] at hit
    have p := absTurn hit
    obtain ⟨_,_,l,r⟩ := spec (A.D.φ a-x)
    have k := abs_le.mpr ⟨l,r.le⟩
    exact ⟨fromHit (by linarith) (A.D.pos _) hit,maxHalf ht (A.D.pos _) p k,
      Center.ordinary lo (A.D.rim o h.out) (A.D.cap o h.out).2 u (A.D.pos _) p k⟩
  obtain ⟨a,p,r⟩ := q i c
  obtain ⟨d,f,k⟩ := q j b
  unfold jump
  rw [local_delta a d,diff a d]
  refine ⟨rfl,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [abs_le.mp p,abs_le.mp f]
  · linarith only [abs_le.mp p,abs_le.mp f]
  linarith only [r,k,le_abs_self (Winding.turn (A.D.φ j-x)),neg_le_abs (Winding.turn (A.D.φ i-x))]

theorem Support.uniqueLift (h : A.Support i j o) :
    ∃ k : ℤ, A.jump i j = A.D.φ j-A.D.φ i - k*(2*π) := by
  obtain ⟨k,p,_⟩ := spec (A.D.φ j-A.D.φ i)
  exact ⟨k,by rwa [h.bound.1,zsmul_eq_mul] at p⟩

variable (A)
structure Lap (n : ℕ) (x o : ℕ → Label) : Prop where
  pos : 0 < n
  size : n ≤ 7
  simple : Circuit.simple A.belt x n
  wrap : x n = x 0
  faces : ∀ i < n, A.Support (x i) (x (i+1)) (o i)
  positive : 0 < Circuit.cost A.jump x n

theorem existsLap : ∃ n x o, A.Lap n x o := by
  obtain ⟨x,n,p,q,k,l,h,r⟩ := A.positiveLoop
  choose! o u t using (fun i m => (h i m).2.2)
  exact ⟨n,x,o,p,q,k,l,fun i m => ⟨u i m,t i m⟩,r⟩

end Band
end
end DiskCover.TwentyTwo.Annulus
