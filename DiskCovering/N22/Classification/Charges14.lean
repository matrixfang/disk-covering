import DiskCovering.N22.Classification.Split14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2500000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

def base (i : I) (w : ℝ) := 0.52*T.gap i + w - M
def adj (s l i : I) (w x : ℝ) :=
  if i=s then 0.23*(w-x)+1.635*deg else if i=l then 0.39*(x-w-2*M)+2.375*deg else 0

structure Allow (i : I) (w : ℝ) : Prop where
  pos : 0 ≤ w
  cap : w ≤ π
  hit : Polar.Hit R (A.D.r (T.o i)) w

variable {T} {i : I} {w : ℝ}
theorem Allow.top (a : T.Allow i w) : w ≤ M :=
  width (A.D.pos _) a.hit a.cap

theorem Allow.baseCap (a : T.Allow i w) : T.base i w ≤ 24.26*deg := by
  obtain ⟨t,x,y,p⟩ := T.shape i
  have k := plainLimit (outer A.D _ (T.face i).out) p.lo p.cone a.pos a.cap a.hit
  unfold base
  linarith only [k,p.upper]

theorem Allow.outerCap (a : T.Allow i w) : 0.4*T.gap i+w-M ≤ 18.15*deg := by
  obtain ⟨t,x,y,p⟩ := T.shape i
  have k := outerEdgeLimit (outer A.D _ (T.face i).out) p.lo p.cone a.pos a.cap a.hit
  linarith only [k,p.upper]

theorem Allow.direction (a : T.Allow i w) :
    0.6*T.left i+w-M ≤ 20.9*deg ∧ 0.6*T.right i+w-M ≤ 20.9*deg := by
  obtain ⟨t,x,y,p⟩ := T.shape i
  have h := outer A.D _ (T.face i).out
  have k := directionLimit h (by linarith [p.lo]) p.hi p.cone p.pos p.cap p.hit
    a.pos a.cap a.hit (zeroCone _)
  constructor <;> linarith only [k,p.l,p.r]

theorem Allow.diag (a : T.Allow i w) {h} (d : Cone (A.D.r (T.o i)) h) :
    0.4*T.gap i+0.5*w-1.5*M-0.17*T.left i+0.67*h ≤ 13.66*deg ∧
    0.4*T.gap i+0.5*w-1.5*M-0.17*T.right i+0.67*h ≤ 13.66*deg := by
  obtain ⟨t,x,y,p⟩ := T.shape i
  have l := outer A.D _ (T.face i).out
  have k := diagonalLimit l (by linarith [p.lo]) p.hi p.cone p.pos p.cap p.hit
    a.pos a.cap a.hit d
  constructor <;> linarith only [k,p.diagL,p.diagR]

theorem Allow.combo (a : T.Allow i w) (r l : I) :
    T.base i w + adj r l (i-1) w (T.left i) + adj r l i w (T.right i) ≤ 24.26*deg := by
  obtain ⟨t,x,y,p⟩ := T.shape i
  have u := outer A.D _ (T.face i).out
  have v : 1.94863 ≤ t := by linarith only [u,p.lo]
  have k := shortLimit u v p.hi p.cone p.pos p.cap p.hit a.pos a.cap a.hit (zeroCone _)
  have j := longLimit u v p.hi p.cone p.pos p.cap p.hit a.pos a.cap a.hit (zeroCone _)
  have m := bothLimit u v p.hi p.cone p.pos p.cap p.hit a.pos a.cap a.hit (zeroCone _)
  have h := a.baseCap
  have e : i-1 ≠ i := by exact (show ∀ i : I, i-1 ≠ i by decide) i
  have d : 0 ≤ deg := by unfold deg; positivity
  unfold base at *
  unfold adj
  split_ifs <;> first | grind only | linarith only [k,j,m,p.shortL,p.shortR,p.l,p.r,p.upper,h,d]

variable (T)
theorem combine (w : I → ℝ) (a : ∀ i, T.Allow i (w i)) (r l : I) (ne : r ≠ l) :
    0.52*(2*π) + (∑ i, w i) - 7*M +
      0.23*(w r+w (r+1)-T.delta r)+0.39*(T.delta l-w l-w (l+1)-4*M)
      +8.02*deg ≤ 7*(24.26*deg) := by
  have h := sum_le_sum (s:=univ) (fun i _ => (a i).combo r l)
  rw [sum_add_distrib,sum_add_distrib] at h
  have e := Equiv.sum_comp (Equiv.addRight (1:I)) (fun i => adj r l (i-1) (w i) (T.left i))
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at e
  rw [← e] at h
  have total : ∑ i, T.gap i = 2*π := T.lap
  have ad (i : I) (p q : ℝ) : adj r l i p q =
      (if i=r then 0.23*(p-q)+1.635*deg else 0) +
      (if i=l then 0.39*(q-p-2*M)+2.375*deg else 0) := by
    unfold adj
    split_ifs <;> grind
  simp only [base,ad,sum_sub_distrib,sum_add_distrib,← mul_sum,total,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sum_ite_eq',mem_univ,ite_true] at h
  unfold delta
  linarith only [h]

end
end DiskCover.TwentyTwo.Annulus.Band.Ring
