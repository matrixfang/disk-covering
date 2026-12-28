import DiskCovering.N22.Classification.Annulus14

namespace DiskCover.TwentyTwo.Annulus.Band
open Real Plantri Plantri.FixedRim Finset Polar Polar.Center Winding
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)
theorem onRim (i) (h : i < 14) : A.u i ∈ A.D.B := by
  rw [A.eq]
  exact mem_image.mpr ⟨_,(A.edges _).mpr ⟨i,h,rfl⟩,rfl⟩

theorem boundaryHit (i) (h : i < 14) (x) (hx : x ∈ Set.Icc (A.θ i) (A.θ (i+1))) :
    Polar.Hit R (A.D.r (A.u i)) (x-A.D.φ (A.u i)) :=
  A.scaled (t:=R) (x:=x) (p:=Plantri.pt x) rfl rfl ((A.arcs i h).2 x hx)

theorem oneLap : ∑ e ∈ g.b, A.jump e.1 e.2 = 2*π := by
  let p (i) := A.D.φ (A.u i)
  let f (i) := A.θ i + Winding.turn (p i-A.θ i)
  have co (i) (h : i < 14) (x) (hx : x ∈ Set.Icc (A.θ i) (A.θ (i+1))) : 0 < cos (p i-x) :=
    fromHit (by norm_num [R] : 1 ≤ R) (A.D.pos (A.u i)) (by rw [neg_sub];exact A.boundaryHit i h x hx)
  have a : 0 < cos (p 0-A.θ 0) := co 0 (by decide) _ ⟨le_rfl,(A.arcs 0 (by decide)).1⟩
  have b : Winding.turn (p 14-A.θ 14) = Winding.turn (p 0-A.θ 0) := by
    obtain ⟨k,e,u,v⟩ := spec (p 0-A.θ 0)
    apply Winding.unique (by linarith [Winding.small a,pi_pos]) v (k-1)
    rw [e,show p 14=p 0 by simp [p,A.wrap],A.lap,sub_smul,one_smul]
    ring
  have eq (i) (h : i ∈ range 14) : A.jump (A.u i) (A.u (i+1)) = f (i+1)-f i := by
    have k := mem_range.mp h
    have o := (A.arcs i k).1
    have l := Winding.along o (co i k)
    have q : 0 < cos (p (i+1)-A.θ (i+1)) := by
      by_cases v : i+1=14
      · rw [v,show p 14=p 0 by simp [p,A.wrap],A.lap,← sub_sub,cos_sub_two_pi]
        exact a
      exact co (i+1) (by omega) _ ⟨le_rfl,(A.arcs (i+1) (by omega)).1⟩
    change delta (p i) (p (i+1)) = _
    rw [local_delta (co i k _ ⟨o,le_rfl⟩) q]
    unfold f
    linarith only [l]
  have im : g.b = (range 14).image (fun i => (A.u i,A.u (i+1))) := by
    ext e
    simp only [A.edges,mem_image,mem_range,eq_comm]
  rw [im,sum_image (fun i hi j hj e => A.inj i (mem_range.mp hi) j (mem_range.mp hj)
    (congrArg Prod.fst e))]
  change ∑ i ∈ range 14, A.jump (A.u i) (A.u (i+1)) = _
  rw [sum_congr rfl eq,sum_range_sub]
  unfold f
  rw [b,A.lap]
  ring

theorem anti (a b) : A.jump a b = -A.jump b a := by unfold jump Winding.delta; ring

def flow (f : Label → ℝ) (e : Pair 22) :=
  if e.1 ∈ A.D.B ∨ e.2 ∈ A.D.B then A.jump e.1 e.2 else f e.2-f e.1

theorem step (f : Label → ℝ) (h : ∀ i j, A.link i j → f i + A.jump i j ≤ f j)
    (a b c) (m : cyclic g a b c) (u : a ∈ A.D.B) :
    A.flow f (a,b)+A.flow f (b,c)+A.flow f (c,a) ≤ 0 := by
  have e := A.common m u
  by_cases v : b ∈ A.D.B ∨ c ∈ A.D.B
  · simp only [flow,ite_eq_left v,ite_eq_left (Or.inl u),ite_eq_left (Or.inr u)]
    exact e.le
  simp only [flow,ite_eq_right v,ite_eq_left (Or.inl u),ite_eq_left (Or.inr u)]
  push Not at v
  linarith only [e,A.anti c b,h c b ⟨v.2,v.1,a,u,m⟩]

theorem obstruction (f : Label → ℝ) :
    ∃ a b, A.link a b ∧ f b < f a + A.jump a b := by
  by_contra! h
  have e := flux A.disk (A.flow f) (by
    intro i j _ _
    unfold flow
    simp only
    rw [A.anti i j]
    split_ifs <;> first | ring1 | tauto)
  have b : ∑ v ∈ g.b, A.flow f v = 2*π := by
    refine Eq.trans (sum_congr rfl ?_) A.oneLap
    intro i m
    have v : i.1 ∈ A.D.B := by rw [A.eq];exact mem_image.mpr ⟨_,m,rfl⟩
    exact ite_eq_left (Or.inl v)
  rw [b] at e
  apply (show 0 < 2*π by positivity).not_ge
  rw [← e]
  apply sum_nonpos
  rintro ⟨a,b,c⟩ m
  by_cases u : a ∈ A.D.B
  · exact A.step f h a b c (.inl m) u
  by_cases v : b ∈ A.D.B
  · linarith only [A.step f h b c a (.inr (.inr m)) v]
  by_cases w : c ∈ A.D.B
  · linarith only [A.step f h c a b (.inr (.inl m)) w]
  simp [flow,u,v,w]

theorem positiveLoop :
    ∃ x n, 0 < n ∧ n ≤ 7 ∧ Circuit.simple A.belt x n ∧ x n=x 0 ∧
      (∀ i < n, A.link (x i) (x (i+1))) ∧ 0 < Circuit.cost A.jump x n := by
  simpa only [A.seven] using Circuit.positive _ _ _ A.ends A.obstruction
end
end DiskCover.TwentyTwo.Annulus.Band
