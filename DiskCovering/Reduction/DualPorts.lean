import DiskCovering.Reduction.DualPivot

-- Bound the number of events on each bisector and the number of outgoing segments per cell at an event.
noncomputable section
namespace DiskCover.Plantri
variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)}
    {i j k : Fin n} {p q : P}

theorem strict_ne (strict : StrictCells c v) (hi : i ∈ v) (hj : j ∈ v) (ij : i ≠ j) :
    c i ≠ c j := by
  obtain ⟨x,_,h⟩ := strict i hi
  exact fun e => (h j hj ij.symm).ne (by rw [e])

theorem positive_d (p q : P) (ne : p ≠ q) : 0 < d p q := by
  unfold d
  by_contra! h
  exact ne (Prod.ext (by nlinarith [sq_nonneg (p.2-q.2)])
    (by nlinarith [sq_nonneg (p.1-q.1)]))

theorem affine_line {a b r : P} (ab : a ≠ b)
    (e : cross (b-a) (r-a) = 0) : ∃ t, r = mix a b t := by
  simp only [cross,Prod.fst_sub,Prod.snd_sub] at e
  by_cases h : a.1 = b.1
  · have h2 : b.2-a.2 ≠ 0 := sub_ne_zero.mpr (fun eq => ab (Prod.ext h eq.symm))
    refine ⟨(r.2-a.2)/(b.2-a.2), Prod.ext ?_ ?_⟩ <;> simp only [mix] <;>
      field_simp <;> linarith only [e]
  have h1 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨(r.1-a.1)/(b.1-a.1), Prod.ext ?_ ?_⟩ <;> simp only [mix] <;>
    field_simp <;> linarith only [e]

theorem perpendicular {x y z : P} (nx : x ≠ 0) (a : dot x y = 0) (b : dot x z = 0) :
    cross y z = 0 := by
  unfold dot at a b
  unfold cross
  by_cases h : x.1 = 0
  · have k : x.2 ≠ 0 := fun e => nx (Prod.ext h e)
    apply mul_left_cancel₀ k
    linear_combination y.1*b-z.1*a
  apply mul_left_cancel₀ h
  linear_combination z.2*a-y.2*b

theorem perp_tie {a b : P} (x : d p a = d p b) (y : d q a = d q b) :
    dot (q-p) (b-a) = 0 := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  unfold d at x y; linarith only [x,y]

theorem unique_event (strict : StrictCells c v) (hi : i ∈ v) (hj : j ∈ v) (hk : k ∈ v)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (ip : Near c v i p) (jp : Near c v j p) (kp : Near c v k p)
    (iq : Near c v i q) (jq : Near c v j q) (kq : Near c v k q) : p = q := by
  by_contra ne
  have a := le_antisymm (ip _ hj) (jp _ hi)
  have b := le_antisymm (ip _ hk) (kp _ hi)
  have col := perpendicular (sub_ne_zero.mpr (Ne.symm ne))
    (perp_tie a (le_antisymm (iq _ hj) (jq _ hi)))
    (perp_tie b (le_antisymm (iq _ hk) (kq _ hi)))
  have diff := strict_ne strict hi hj ij
  obtain ⟨t,eq⟩ := affine_line diff col
  have id : d p (c k) = (1-t)*d p (c i)+t*d p (c j)-t*(1-t)*d (c i) (c j) := by
    rw [eq]; unfold mix d; ring
  rw [←a,←b] at id
  have prod : t*(1-t) = 0 := by
    apply mul_right_cancel₀ (positive_d _ _ diff).ne'
    linarith only [id]
  rcases mul_eq_zero.mp prod with u|u
  · exact strict_ne strict hk hi ki (by simpa [u,mix] using eq)
  have h : t = 1 := by linarith
  exact strict_ne strict hk hj jk.symm (by simpa [h,mix] using eq)

def EventAt (c : Layout n) (v : Finset (Fin n)) (i j : Fin n) (p : P) : Prop :=
  p ∈ D ∧ Near c v i p ∧ Near c v j p ∧
  (sq p = 1 ∨ ∃ k ∈ v, k ≠ i ∧ k ≠ j ∧ Near c v k p)

theorem EventAt.extreme (strict : StrictCells c v) (hi : i ∈ v) (hj : j ∈ v)
    (ij : i ≠ j) {r : P} (e : EventAt c v i j r)
    (hp : p ∈ D) (hq : q ∈ D)
    (ip : Near c v i p) (jp : Near c v j p) (iq : Near c v i q) (jq : Near c v j q)
    {t : ℝ} (lo : 0 < t) (up : t < 1) (eq : r = mix p q t) : p = q := by
  obtain ⟨_,ir,jr,rim|⟨k,hk,ki,kj,kr⟩⟩ := e
  · by_contra ne
    have id : sq r = (1-t)*sq p + t*sq q - t*(1-t)*d p q := by
      rw [eq]; unfold sq mix d; ring
    change sq p ≤ 1 at hp
    change sq q ≤ 1 at hq
    linarith only [id,rim,mul_pos (mul_pos lo (sub_pos.mpr up)) (positive_d _ _ ne),
      mul_le_mul_of_nonneg_left hp (sub_pos.mpr up).le,mul_le_mul_of_nonneg_left hq lo.le]
  have h := aff_dist (c k) (c i) p q t
  dsimp at h
  rw [←eq,le_antisymm (kr i hi) (ir k hk)] at h
  have kp : Near c v k p := by
    have le : d p (c k) ≤ d p (c i) := by
      by_contra! bad
      linarith only [h,mul_pos (sub_pos.mpr up) (sub_pos.mpr bad),
        mul_nonneg lo.le (sub_nonneg.mpr (iq k hk))]
    exact fun l hl => le.trans (ip l hl)
  have kq : Near c v k q := by
    have le : d q (c k) ≤ d q (c i) := by
      by_contra! bad
      linarith only [h,mul_pos lo (sub_pos.mpr bad),
        mul_nonneg (sub_pos.mpr up).le (sub_nonneg.mpr (ip k hk))]
    exact fun l hl => le.trans (iq l hl)
  exact unique_event strict hi hj hk ij kj.symm ki ip jp kp iq jq kq

theorem events_two (strict : StrictCells c v) (hi : i ∈ v) (hj : j ∈ v) (ij : i ≠ j)
    {r : P} (ep : EventAt c v i j p) (eq : EventAt c v i j q)
    (er : EventAt c v i j r) (pq : p ≠ q) : r = p ∨ r = q := by
  have tie (z) (e : EventAt c v i j z) := le_antisymm (e.2.1 j hj) (e.2.2.1 i hi)
  have col := perpendicular (sub_ne_zero.mpr (strict_ne strict hj hi ij.symm))
    (show dot (c j - c i) (q-p) = 0 by
      have h := perp_tie (tie _ ep) (tie _ eq)
      unfold dot at *; linarith only [h])
    (show dot (c j - c i) (r-p) = 0 by
      have h := perp_tie (tie _ ep) (tie _ er)
      unfold dot at *; linarith only [h])
  obtain ⟨t,ht⟩ := affine_line pq col
  rcases lt_trichotomy t 0 with neg|zero|pos
  · have d : 1 < 1-t := by linarith
    have u : 0 < 1-t := by linarith
    have e : p = mix q r (1/(1-t)) := by
      rw [ht]; apply Prod.ext <;> simp only [mix] <;> field_simp <;> ring
    exact .inr (ep.extreme strict hi hj ij eq.1 er.1 eq.2.1 eq.2.2.1 er.2.1 er.2.2.1
      (one_div_pos.mpr u) ((div_lt_one u).mpr d) e).symm
  · exact .inl (by simpa [zero,mix] using ht)
  rcases lt_trichotomy t 1 with lt|e|gt
  · exact (pq (er.extreme strict hi hj ij ep.1 eq.1 ep.2.1 ep.2.2.1 eq.2.1 eq.2.2.1 pos lt ht)).elim
  · exact .inr (by simpa [e,mix] using ht)
  have e : q = mix p r (1/t) := by
    rw [ht]; apply Prod.ext <;> simp only [mix] <;> field_simp <;> ring
  exact .inl (eq.extreme strict hi hj ij ep.1 er.1 ep.2.1 ep.2.2.1 er.2.1 er.2.2.1
    (one_div_pos.mpr pos) ((div_lt_one pos).mpr gt) e).symm

def Port (c : Layout n) (v : Finset (Fin n)) (p : P) (i j : Fin n) :=
  ∃ q ∈ D, q ≠ p ∧ Near c v i q ∧ Near c v j q

theorem port_strict (strict : StrictCells c v) (hi : i ∈ v) (hj : j ∈ v) (hk : k ∈ v)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (ip : Near c v i p) (jp : Near c v j p) (kp : Near c v k p)
    (ne : q ≠ p) (iq : Near c v i q) (jq : Near c v j q) :
    d q (c i) < d q (c k) := by
  refine (iq _ hk).lt_of_ne ?_
  intro e
  exact ne (unique_event strict hi hj hk ij jk ki iq jq
    (fun a ha => e.symm.le.trans (iq _ ha)) ip jp kp)

#print axioms events_two

theorem rank_two (a b c x y z : P) :
    dot a x * dot b y * dot c z + dot a y * dot b z * dot c x +
    dot a z * dot b x * dot c y =
    dot a x * dot b z * dot c y + dot a y * dot b x * dot c z +
    dot a z * dot b y * dot c x := by
  unfold dot; ring

theorem gain {x y a b : P} (e : d x a = d x b) :
    2 * dot (a-b) (y-x) = d y b - d y a := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]; unfold d at *
  linarith only [e]

def Ray (c : Layout n) (v : Finset (Fin n)) (p : P) (i j : Fin n) :=
  j ∈ v ∧ i ≠ j ∧ Near c v j p ∧ Port c v p i j

theorem Ray.direction (strict : StrictCells c v) (hi : i ∈ v) (ip : Near c v i p)
    (h : Ray c v p i j) :
    ∃ x ∈ D, x ≠ p ∧ dot (c i-c j) (x-p) = 0 ∧
      ∀ k ∈ v, k ≠ i → j ≠ k → Near c v k p → 0 < dot (c i-c k) (x-p) := by
  obtain ⟨hj,ij,jp,x,hx,ne,ix,jx⟩ := h
  refine ⟨x,hx,ne,?_,?_⟩
  · linarith only [gain (y := x) (le_antisymm (ip j hj) (jp i hi)),ix j hj,jx i hi]
  intro k hk ki jk kp
  have gt := port_strict strict hi hj hk ij jk ki ip jp kp ne ix jx
  linarith only [gt,gain (y := x) (le_antisymm (ip k hk) (kp i hi))]

theorem rays_two (strict : StrictCells c v) (hi : i ∈ v) (ip : Near c v i p)
    {l : Fin n} (a : Ray c v p i j) (b : Ray c v p i k) (r : Ray c v p i l)
    (jk : j ≠ k) : l = j ∨ l = k := by
  by_contra! h
  obtain ⟨x,_,_,ax,gx⟩ := a.direction strict hi ip
  obtain ⟨y,_,_,by',gy⟩ := b.direction strict hi ip
  obtain ⟨z,_,_,cz,gz⟩ := r.direction strict hi ip
  have e := rank_two (c i-c j) (c i-c k) (c i-c l) (x-p) (y-p) (z-p)
  rw [ax,by',cz] at e
  have pos := mul_pos (mul_pos (gy _ a.1 a.2.1.symm jk.symm a.2.2.1)
    (gz _ b.1 b.2.1.symm h.2 b.2.2.1)) (gx _ r.1 r.2.1.symm h.1.symm r.2.2.1)
  have pos' := mul_pos (mul_pos (gz _ a.1 a.2.1.symm h.1 a.2.2.1)
    (gx _ b.1 b.2.1.symm jk b.2.2.1)) (gy _ r.1 r.2.1.symm h.2.symm r.2.2.1)
  linarith only [e,pos,pos']

#print axioms rays_two

end DiskCover.Plantri
