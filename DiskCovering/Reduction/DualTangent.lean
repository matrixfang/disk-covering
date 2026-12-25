import DiskCovering.Reduction.DualPorts

-- A site owning an arc at a junction has a feasible tangent. This excludes two further incident segments.
open Filter Topology
noncomputable section
namespace DiskCover.Plantri
variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)} {i j k : Fin n} {p q : P}

theorem tangentVector (hp : sq p = 1) (hq : sq q = 1) (ne : p ≠ q) (anti : p+q ≠ 0) :
    ∃ u : P, dot p u = 0 ∧ 0 < dot (p+q) u := by
  let z := dot p q
  have low : 0 < 1 + z := by
    have e := positive_d (p+q) 0 anti
    simp only [d,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at e
    unfold sq at hp hq; unfold z dot; linarith only [hp,hq,e]
  have up : 0 < 1 - z := by
    have e := positive_d p q ne
    unfold d at e; unfold sq at hp hq; unfold z dot; linarith only [hp,hq,e]
  let u : P := (q.1-z*p.1,q.2-z*p.2)
  have a : dot p u = z - z*sq p := by
    unfold dot u sq z dot; ring
  have b : dot (p+q) u = dot p u + sq q - z*z := by
    simp only [u,z,dot,sq,Prod.fst_add,Prod.snd_add]; ring
  rw [hp,mul_one,sub_self] at a
  exact ⟨u,a,by linarith only [b,hq,a,mul_pos low up]⟩

theorem tangent_ineq (one : Single c v) (hi : i ∈ v) (hj : j ∈ v)
    (hp : sq p = 1) (hq : sq q = 1) (ne : p ≠ q)
    (ip : Near c v i p) (iq : Near c v i q) (jp : Near c v j p)
    {u : P} (tangent : dot p u = 0) (up : 0 < dot (p+q) u) :
    0 ≤ dot (c i-c j) u := by
  by_contra! bad
  let y (r : ℝ) : P := (u.1-r*p.1,u.2-r*p.2)
  have cont (a : P) : Continuous (fun r => dot a (y r)) := by unfold y dot; fun_prop
  have hu : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < dot (p+q) (y r) := by
    apply ((cont _).continuousWithinAt.tendsto.eventually (lt_mem_nhds _))
    simpa [y] using up
  have hv : ∀ᶠ r in 𝓝[>] (0:ℝ), dot (c i-c j) (y r) < 0 := by
    apply ((cont _).continuousWithinAt.tendsto.eventually (gt_mem_nhds _))
    simpa [y] using bad
  obtain ⟨r,ur,vr,hr⟩ := (hu.and (hv.and eventually_mem_nhdsWithin)).exists
  change 0 < r at hr
  have inward : dot p (y r) = -r := by
    have e : dot p (y r) = dot p u - r*sq p := by unfold y dot sq; ring
    rw [e,tangent,hp]; ring
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t*sq (y r) < 2*r := by
    apply ((show Continuous (fun t : ℝ => t*sq (y r)) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds _))
    simpa using (show 0 < 2*r by positivity)
  obtain ⟨t,ht,h0⟩ := (ht.and eventually_mem_nhdsWithin).exists
  change 0 < t at h0
  let x : P := (p.1+t*(y r).1,p.2+t*(y r).2)
  have id : sq x = sq p + t*(2 * dot p (y r) + t*sq (y r)) := by unfold x sq dot; ring
  have hx : x ∈ D := by
    change sq x ≤ 1
    rw [id,hp,inward]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith only [ht]))
  have gain' (a : P) : dot a (x-p) = t * dot a (y r) := by
    simp only [dot,x,Prod.fst_sub,Prod.snd_sub]; ring
  have hs : 0 ≤ side p q x := by
    have g := gain' (p+q)
    have u' := mul_pos h0 ur
    simp only [dot,side,Prod.fst_sub,Prod.snd_sub] at g u' ⊢
    linarith only [g,u']
  have ix := (one i hi _ _ hp hq ne ip iq).2 x hx hs
  have g := gain (y := x) (le_antisymm (ip j hj) (jp i hi))
  rw [gain'] at g
  linarith only [g,ix j hj,mul_neg_of_pos_of_neg h0 vr]

theorem rim_one_ray (strict : StrictCells c v) (one : Single c v)
    (hi : i ∈ v) (hp : sq p = 1) (hq : sq q = 1) (ne : p ≠ q)
    (ip : Near c v i p) (iq : Near c v i q) (a : Ray c v p i j) (b : Ray c v p i k) :
    j = k := by
  by_contra jk
  obtain ⟨u,tan,up⟩ := tangentVector hp hq ne (one i hi p q hp hq ne ip iq).1
  have left := tangent_ineq one hi a.1 hp hq ne ip iq a.2.2.1 tan up
  have right := tangent_ineq one hi b.1 hp hq ne ip iq b.2.2.1 tan up
  obtain ⟨x,hx,nx,ax,gx⟩ := a.direction strict hi ip
  obtain ⟨y,hy,ny,by',gy⟩ := b.direction strict hi ip
  have bx := gx _ b.1 b.2.1.symm jk b.2.2.1
  have ay := gy _ a.1 a.2.1.symm (Ne.symm jk) a.2.2.1
  have inward (z : P) (hz : z ∈ D) (nz : z ≠ p) : 0 < dot (-p) (z-p) := by
    have h := positive_d _ _ nz
    change sq z ≤ 1 at hz
    simp only [sq,dot,d,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub] at hz h hp ⊢
    linarith only [hp,hz,h]
  have last : dot (-p) u = 0 := by
    simp only [dot,Prod.fst_neg,Prod.snd_neg] at tan ⊢; linarith only [tan]
  have e := rank_two (c i-c j) (c i-c k) (-p) (x-p) (y-p) u
  rw [ax,by',last] at e
  have ix := inward x hx nx
  have iy := inward y hy ny
  have lz : dot (c i-c j) u = 0 := by
    by_contra l
    linarith only [e,mul_pos (mul_pos (left.lt_of_ne (Ne.symm l)) bx) iy,
      mul_nonneg (mul_nonneg ay.le right) ix.le]
  have rz : dot (c i-c k) u = 0 := by
    by_contra r
    linarith only [e,mul_pos (mul_pos ay (right.lt_of_ne (Ne.symm r))) ix,
      mul_nonneg (mul_nonneg left bx.le) iy.le]
  have nz : u ≠ 0 := by intro z; rw [z] at up; simp [dot] at up
  have cross0 := perpendicular nz
    (show dot u (c i-c j) = 0 by unfold dot at lz ⊢; linarith only [lz])
    (show dot u (c i-c k) = 0 by unfold dot at rz ⊢; linarith only [rz])
  have id : dot (c i-c j) (y-p)*dot (c i-c k) (x-p) -
      dot (c i-c j) (x-p)*dot (c i-c k) (y-p) =
      cross (c i-c j) (c i-c k)*cross (y-p) (x-p) := by unfold cross dot; ring
  rw [cross0,ax,by'] at id
  linarith only [id,mul_pos ay bx]

#print axioms rim_one_ray
end DiskCover.Plantri
