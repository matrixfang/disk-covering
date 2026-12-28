import DiskCovering.N22.Classification.Gaps22

namespace DiskCover.TwentyTwo.Polar
open Real Plantri Finset
noncomputable section
set_option maxHeartbeats 2000000

abbrev Label := Fin 22
structure Data (R : ℝ) where
  B : Finset Label
  r : Label → ℝ
  φ : Label → ℝ
  w : Label → ℝ
  pos : ∀ j, 0 ≤ r j
  lift : ∀ j, 0 ≤ φ j ∧ φ j < 2*π
  rim : ∀ j ∈ B, Hit R (r j) (w j)
  cap : ∀ j ∈ B, 0 ≤ w j ∧ w j ≤ π
  total : ∑ j ∈ B, w j = π
  cover : ∀ t x, 0 ≤ t → t ≤ R → ∃ i, Hit t (r i) (x-φ i)

theorem extractData {g : Mesh 22} {z : Layout 22} {s R : ℝ} (disk : Disk g)
    (w : Witness g z s) (lt : s < cutoff) (large : 1 < R) (small : R^2*s < 1) :
    ∃ D : Data R, D.B = g.b.image Prod.fst ∧ ∀ i,
      D.r i*cos (D.φ i) = R*(z i).1 ∧ D.r i*sin (D.φ i) = R*(z i).2 := by
  have rp : 0 < R := by linarith
  choose r φ pos lo hi a b using fun i => liftPolar (z i) R 0 rp
  obtain ⟨l,_,u,θ,_,lap,inj,edge,ar⟩ := w.1
  have arcs : Arcs z s l u θ := ar
  have e : (range l).image u = g.b.image Prod.fst := by
    ext j
    constructor
    · intro h
      obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨_,(edge _).mpr ⟨i,mem_range.mp m,rfl⟩,rfl⟩
    · intro h
      obtain ⟨p,m,rfl⟩ := mem_image.mp h
      obtain ⟨i,mi,rfl⟩ := (edge _).mp m
      exact mem_image.mpr ⟨i,mem_range.mpr mi,rfl⟩
  have iu : Set.InjOn u (↑(range l)) :=
    fun i mi j mj => inj i (mem_range.mp mi) j (mem_range.mp mj)
  let v := Function.invFunOn u (↑(range l))
  let width := fun j => (θ (v j+1)-θ (v j))/2
  have val (i) (m : i ∈ range l) : width (u i) = (θ (i+1)-θ i)/2 := by
    have q : v (u i) = i := iu.leftInvOn_invFunOn m
    simp only [width,q]
  have len (i) (m : i < l) : θ (i+1)-θ i ≤ π := by
    have h := span_sum span22 lt arcs (Nat.le_succ i) m
    push_cast at h
    unfold arc22 Grid.unit at h
    linarith [pi_pos]
  refine ⟨⟨(range l).image u,r,φ,width,pos,fun i => ⟨lo i,by simpa using hi i⟩,?_,?_,?_,
    polarCover rp small (witness_covers disk w) a b⟩,e,fun i => ⟨a i,b i⟩⟩
  · intro j h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    rw [val i m]
    obtain ⟨ord,c⟩ := ar i (mem_range.mp m)
    have hit (x : ℝ) (hx : x ∈ Set.Icc (θ i) (θ (i+1))) : Hit R (r (u i)) (x-φ (u i)) :=
      polarHit (x:=x) (t:=R) (p:=z (u i)) (a (u i)) (b (u i)) (scaled (p:=(cos x,sin x)) (c:=z (u i)) rp small (c x hx))
    exact halfWidth (l:=θ i) (r:=θ (i+1)) (φ:=φ (u i)) large (pos (u i)) (hit _ ⟨le_rfl,ord⟩) (hit _ ⟨ord,le_rfl⟩)
      ord (len _ (mem_range.mp m))
  · intro j h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    rw [val i m]
    constructor <;> linarith [len i (mem_range.mp m),(ar i (mem_range.mp m)).1,pi_pos]
  · rw [sum_image iu, sum_congr rfl val]
    simp only [div_eq_mul_inv,← sum_mul,sum_range_sub,lap]
    ring

theorem recut {R : ℝ} (D : Data R) (s : Finset Label) (card : s.card = 6) :
    ∃ (φ : Label → ℝ) (_ : Sweep s φ),
      ∀ t x, 0 ≤ t → t ≤ R → ∃ i, Hit t (D.r i) (x-φ i) := by
  obtain ⟨j,m,mn⟩ := exists_min_image s D.φ (card_pos.mp (by omega))
  let φ := fun i => if D.φ i < D.φ j then D.φ i+2*π else D.φ i
  have bounds : ∀ i, D.φ j ≤ φ i ∧ φ i < D.φ j+2*π := by
    intro i
    unfold φ
    split <;> constructor <;> linarith [D.lift i,D.lift j,pi_pos]
  obtain ⟨a⟩ := sweepExists s card φ (D.φ j) bounds ⟨j,m,by simp [φ]⟩
  refine ⟨φ,a,?_⟩
  intro t x ht lt
  obtain ⟨i,h⟩ := D.cover t x ht lt
  refine ⟨i,?_⟩
  unfold φ
  split
  · unfold Hit
    rw [← sub_sub,cos_sub_two_pi]
    exact h
  · exact h

end
end DiskCover.TwentyTwo.Polar
