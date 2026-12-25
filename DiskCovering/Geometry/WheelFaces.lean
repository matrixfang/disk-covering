import DiskCovering.Geometry.WheelArc
open Real Set DiskCover
noncomputable section
namespace Disk8.Wheel
variable {c : Layout 8} {s t : ℝ} {σ : Equiv.Perm I}

def Near (c : Layout 8) (x : P) (i : I) := ∀ j, d x (c i) ≤ d x (c j)
theorem near_exists (c : Layout 8) (x : P) : ∃ i, Near c x i := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ (fun j => d x (c j)) Finset.univ_nonempty
  exact ⟨i,fun j => h j (Finset.mem_univ _)⟩

theorem near_hit (h : Covers c s) {x : P} (hx : x ∈ D) {i : I} (e : Near c x i) :
    d x (c i) ≤ s := by
  obtain ⟨j,hj⟩ := h x hx
  exact (e j).trans hj

theorem onD (x : ℝ) : rim x ∈ D := (unit x).le

theorem cont (v : P) : Continuous (fun x => d (rim x) v) := by
  simp only [d,rim,ray,one_mul]; fun_prop
theorem rise {i j : I} {a b : ℝ} (h : a ≤ b)
    (l : d (rim a) (c i) ≤ d (rim a) (c j)) (r : d (rim b) (c j) ≤ d (rim b) (c i)) :
    ∃ x ∈ Icc a b, d (rim x) (c i) = d (rim x) (c j) :=
  isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
    (f:=fun x => d (rim x) (c i)) (g:=fun x => d (rim x) (c j))
    (cont _).continuousOn (cont _).continuousOn l r

def seg (x y : P) (u : ℝ) : P := ((1-u)*x.1+u*y.1,(1-u)*x.2+u*y.2)
@[simp] theorem seg0 (x y : P) : seg x y 0 = x := by simp [seg]
@[simp] theorem seg1 (x y : P) : seg x y 1 = y := by simp [seg]
theorem segD {x y : P} (hx : x ∈ D) (hy : y ∈ D) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    seg x y u ∈ D := by
  have h : DiskCover.sq (seg x y u) =
      (1-u)*DiskCover.sq x + u*DiskCover.sq y - u*(1-u)*d x y := by
    unfold seg DiskCover.sq d; dsimp; ring
  change DiskCover.sq _ ≤ _
  rw [h]
  have lo := hu.1
  have hi := sub_nonneg.mpr hu.2
  have nn : 0 ≤ d x y := by unfold d; positivity
  linarith only [mul_nonneg (mul_nonneg lo hi) nn,
    mul_le_mul_of_nonneg_left (show DiskCover.sq x ≤ 1 from hx) hi,
    mul_le_mul_of_nonneg_left (show DiskCover.sq y ≤ 1 from hy) lo]

theorem seam (c : Layout 8) (i j : I) {x y : P}
    (hx : Near c x i) (ex : d x (c i) = d x (c j))
    (hy : ¬Near c y i) (ey : d y (c i) = d y (c j))
    (dx : x ∈ D) (dy : y ∈ D) :
    ∃ p ∈ D, Near c p i ∧ Near c p j ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ Near c p k := by
  let S := fun k => {u | Near c (seg x y u) k}
  have closed (k : I) : IsClosed (S k) := by
    unfold S Near
    rw [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le
      (by unfold d seg;dsimp;fun_prop) (by unfold d seg;dsimp;fun_prop)
  have eq (u : ℝ) : d (seg x y u) (c i) = d (seg x y u) (c j) := by
    unfold d seg at *
    dsimp
    linear_combination (1-u)*ex + u*ey
  let T := {k : I // k ≠ i ∧ k ≠ j}
  have both (u : ℝ) : u ∈ S i ∪ ⋃ k : T, S k.val := by
    obtain ⟨k,hk⟩ := near_exists c (seg x y u)
    by_cases a : k=i
    · exact .inl (a ▸ hk)
    by_cases b : k=j
    · subst k; exact .inl (fun l => (eq u).le.trans (hk l))
    exact .inr (mem_iUnion.mpr ⟨⟨k,a,b⟩,hk⟩)
  have yn : 1 ∉ S i := by simpa [S] using hy
  obtain ⟨u,hu,hi,hk⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Icc (a:=(0:ℝ)) (b:=1)) (S i) (⋃ k : T, S k.val) (closed i)
    (isClosed_iUnion_of_finite fun _ => closed _) (fun u _ => both u)
    ⟨0,by simp,by simpa [S] using hx⟩ ⟨1,by simp,(both 1).resolve_left yn⟩
  obtain ⟨k,kn⟩ := mem_iUnion.mp hk
  exact ⟨_,segD dx dy hu,hi,fun l => (eq u).ge.trans (hi l),k.val,k.property.1,k.property.2,kn⟩

structure Fan (c : Layout 8) (σ : Equiv.Perm I) (i : J) : Prop where
  boundary : ∃ x, DiskCover.sq x = 1 ∧ Near c x (σ (A i)) ∧ Near c x (σ (A (next i)))
  inside : ∃ x, DiskCover.sq x < 1 ∧ Near c x (σ (A i)) ∧ Near c x (σ (A (next i))) ∧ Near c x (σ 7)

theorem Order.fan_with_arc (o : Order c s t σ) (i : J) :
    Fan c σ i ∧ ∃ x ∈ Icc (mark t i) (endMark t i),
      Near c (rim x) (σ (A i)) ∧ Near c (rim x) (σ (A (next i))) := by
  let u := mark t i
  let v := endMark t i
  let a := σ (A i)
  let b := σ (A (next i))
  have ⟨lo,hi⟩ : u+146 ≤ v ∧ v ≤ u+209 := gap t i
  have uv : u ≤ v := by linarith
  have ends (x : ℝ) (hx : x ∈ Icc u v) : Near c (rim x) a ∨ Near c (rim x) b := by
    obtain ⟨k,hk⟩ := near_exists c (rim x)
    rcases o.localize i hx (near_hit o.cov (onD x) hk) with rfl|rfl
    · exact .inl hk
    · exact .inr hk
  have na : Near c (rim u) a := by
    rcases ends _ (left_mem_Icc.mpr uv) with h|h
    · exact h
    have aux : hit c s b (u+1400) := by unfold hit;rw [period];exact near_hit o.cov (onD u) h
    exact (o.away (lastMark t i) (y:=u+1400) (by change v+137 ≤ _;linarith)
      (by change _ ≤ v+1263;linarith) aux).elim
  have nb : Near c (rim v) b := by
    rcases ends _ (right_mem_Icc.mpr uv) with h|h
    · exact (o.away (i:=i) (x:=u) (y:=v) (.inl rfl) (by linarith) (by linarith)
        (near_hit o.cov (onD v) h)).elim
    · exact h
  obtain ⟨x,hx,eq⟩ := rise (c:=c) (i:=a) (j:=b) uv (na b) (nb a)
  have nx : Near c (rim x) a ∧ Near c (rim x) b := by
    rcases ends x hx with h|h
    · exact ⟨h,fun k => eq.ge.trans (h k)⟩
    · exact ⟨fun k => eq.le.trans (h k),h⟩
  refine ⟨?_,x,hx,nx⟩
  have nu : Near c (rim (u+1400)) a := by rw [period];exact na
  obtain ⟨y,hy,ey⟩ := rise (c:=c) (i:=b) (j:=a) (show v ≤ u+1400 by linarith) (nb a) (nu b)
  have ny : ¬Near c (rim y) a := by
    intro h
    have ha := near_hit o.cov (onD _) h
    exact o.exclude i hy ha (ey.le.trans ha)
  obtain ⟨p,hp,pa,pb,k,ka,kb,pk⟩ := seam c a b nx.1 eq ny ey.symm (onD _) (onD _)
  have ek := o.third i (near_hit o.cov hp pa) (near_hit o.cov hp pb)
    (near_hit o.cov hp pk) ka kb
  subst k
  refine ⟨⟨_,unit x,nx⟩,p,?_,pa,pb,pk⟩
  have hc := near_hit o.cov hp pk
  have upper := o.small
  have d0 : d p (0,0) = DiskCover.sq p := by simp [d,DiskCover.sq]
  unfold B at upper
  linarith only [hc,upper,two p (0,0) (c (σ 7)),o.inner,d0]
theorem Order.fan (o : Order c s t σ) (i : J) : Fan c σ i :=
  (o.fan_with_arc i).1
end Disk8.Wheel
