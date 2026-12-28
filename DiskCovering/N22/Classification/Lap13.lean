import DiskCovering.N22.Classification.Step13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset Winding Polar
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}
def outer (g : Mesh 22) := g.b.image Prod.fst

namespace Band
variable (A : Band g z s)
include A in
theorem outgoing {a b : V} (m : (a,b) ∈ g.b) : a ∈ outer g ∧ b ∈ outer g := by
  refine ⟨mem_image.mpr ⟨_,m,rfl⟩,?_⟩
  obtain ⟨i,h,e⟩ := (A.edges _).mp m
  obtain ⟨j,hj,q,_⟩ := A.next i h
  exact mem_image.mpr ⟨_,(A.edges _).mpr ⟨j,hj,rfl⟩,q.symm.trans (congrArg Prod.snd e).symm⟩

include A in
theorem onlyRim {a b : V} (ha : a ∈ outer g) (hb : b ∈ outer g) (e : has g a b) :
    (a,b) ∈ g.b := by
  obtain ⟨⟨_,c⟩,m,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨_,d⟩,n,rfl⟩ := mem_image.mp hb
  rcases noChord13 A.card ⟨z,s,A.lt,A.wit⟩ _ m _ n with h|h|h|h
  · rw [h] at e
    exact ((good A.disk).1 _ e).elim
  · rwa [← h]
  · exact (((good A.disk).2 _ _ (h ▸ n : (_,_) ∈ g.b)).2 e).elim
  exact (h (linked e).1).elim

theorem outerEq : outer g = (range 13).image A.u := by
  ext a
  constructor
  · intro h
    obtain ⟨e,m,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,rfl⟩ := (A.edges _).mp m
    exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  intro h
  obtain ⟨i,m,rfl⟩ := mem_image.mp h
  exact (A.outgoing ((A.edges _).mpr ⟨i,mem_range.mp m,rfl⟩)).1

theorem injOn : Set.InjOn A.u (↑(range 13)) :=
  fun i hi j hj => A.inj i (mem_range.mp hi) j (mem_range.mp hj)

def wid (v : V) := A.width (Function.invFunOn A.u (↑(range 13)) v)
theorem wid_eq (i) (hi : i < 13) : A.wid (A.u i) = A.width i := by
  unfold wid
  rw [A.injOn.leftInvOn_invFunOn (mem_range.mpr hi)]

theorem rim (a : V) (m : a ∈ outer g) :
    Polar.Hit 3.948 (ρ (z a)) (A.wid a) ∧ A.wid a ≤ π ∧ A.wid a ≤ 408000*U := by
  rw [A.outerEq] at m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  have h := mem_range.mp hi
  rw [A.wid_eq _ h]
  obtain ⟨ord,c⟩ := A.arcs i h
  have hit (x : ℝ) (hx : x ∈ Set.Icc (A.θ i) (A.θ (i+1))) :
      Polar.Hit 3.948 (ρ (z (A.u i))) (x-angle (z (A.u i))) :=
    polarHit (x:=x) (t:=3.948) (p:=z (A.u i)) (polar _).1 (polar _).2
      (Polar.scaled (p:=(cos x,sin x)) (c:=z (A.u i)) (by norm_num)
        (by have := A.lt; unfold cutoff at this; linarith) (c x hx))
  have len : A.θ (i+1)-A.θ i ≤ π := by
    have u := span_sum span22 A.lt A.arcs (Nat.le_succ i) h
    norm_num [arc22,Grid.unit] at u
    linarith [pi_pos]
  have x : Polar.Hit 3.948 (ρ (z (A.u i))) (A.width i) :=
    halfWidth (l:=A.θ i) (r:=A.θ (i+1)) (φ:=angle (z (A.u i))) (by norm_num) (nneg _)
      (hit _ ⟨le_rfl,ord⟩) (hit _ ⟨ord,le_rfl⟩) ord len
  have y : A.width i ≤ π := by unfold width; linarith [pi_pos]
  exact ⟨x,y,rimWidth (nneg _) x y⟩

include A in
theorem oneLap : ∑ e ∈ g.b, δ z e.1 e.2 = 2*π := by
  let p (i) := angle (z (A.u i))
  let f (i) := A.θ i + Winding.turn (p i-A.θ i)
  have co (i) (h : i < 13) (x) (hx : x ∈ Set.Icc (A.θ i) (A.θ (i+1))) : 0 < cos (p i-x) := by
    have m := (A.edges _).mpr ⟨i,h,rfl⟩
    have t := ((good A.disk).2 _ _ m).1
    apply Winding.on_arc _ ((A.arcs i h).2 x hx)
    by_contra! k
    obtain ⟨y,l,v⟩ := t
    exact A.noCenter i h _ k ⟨y,l,by simp [sideOf,Prod.mk.injEq] at v; simp; grind,
      by simp [sideOf,Prod.mk.injEq] at v; simp; grind⟩
  have a : 0 < cos (p 0-A.θ 0) := co 0 (by decide) _ ⟨le_rfl,(A.arcs 0 (by decide)).1⟩
  have b : Winding.turn (p 13-A.θ 13) = Winding.turn (p 0-A.θ 0) := by
    obtain ⟨k,e,u,v⟩ := spec (p 0-A.θ 0)
    apply Winding.unique (by linarith [Winding.small a,pi_pos]) v (k-1)
    rw [e,show p 13=p 0 by simp [p,A.wrap],A.lap,sub_smul,one_smul]
    ring
  have eq (i) (h : i ∈ range 13) : δ z (A.key i).1 (A.key i).2 = f (i+1)-f i := by
    have k := mem_range.mp h
    have o := (A.arcs i k).1
    have l := Winding.along o (co i k)
    have q : 0 < cos (p (i+1)-A.θ (i+1)) := by
      by_cases v : i+1=13
      · rw [v,show p 13=p 0 by simp [p,A.wrap],A.lap,← sub_sub,cos_sub_two_pi]
        exact a
      exact co (i+1) (by omega) _ ⟨le_rfl,(A.arcs (i+1) (by omega)).1⟩
    change delta (p i) (p (i+1)) = _
    rw [local_delta (co i k _ ⟨o,le_rfl⟩) q]
    unfold f
    linarith only [l]
  rw [A.rimSum,sum_congr rfl eq,sum_range_sub]
  unfold f
  rw [b,A.lap]
  ring
end Band
end
end DiskCover.TwentyTwo.Area13
