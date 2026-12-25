import DiskCovering.Reduction.DualThin

-- The retained graph stays connected after any one deletion. Route discarded pairs through their pivot.
open Set
noncomputable section
namespace DiskCover.Plantri
variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)} {w : Cycle c v}
    {i j k l : Fin n} {p q : P}

def Kept (w : Cycle c v) (i j : Fin n) :=
  i ∈ v ∧ j ∈ v ∧ i ≠ j ∧ Touch c v i j ∧
  (¬ Cut w i j ∨ ∃ p ∈ D, Near c v i p ∧ Near c v j p ∧ (pivot w p = i ∨ pivot w p = j))

theorem Kept.swap (e : Kept w i j) : Kept w j i := by
  obtain ⟨hi,hj,d,⟨p,hp,a,b⟩,r⟩ := e
  refine ⟨hj,hi,d.symm,⟨p,hp,b,a⟩,?_⟩
  rcases r with no|⟨q,hq,x,y,g⟩
  · exact .inl (fun cut => no (cut_swap cut))
  exact .inr ⟨q,hq,y,x,g.symm⟩

theorem Corner.kept (e : Corner w i j k p) : Kept w i j := by
  refine ⟨e.mi,e.mj,e.ij,⟨p,e.inside,e.ni,e.nj⟩,?_⟩
  rcases e.legs with ⟨_,ray⟩|⟨a,_⟩|⟨a,_⟩
  · left
    obtain ⟨q,hq,ne,u,z⟩ := ray.2.2.2
    rintro ⟨_,r,_,_,_,unique⟩
    exact ne ((unique q hq u z).trans (unique p e.inside e.ni e.nj).symm)
  · exact .inr ⟨_,e.inside,e.ni,e.nj,.inl a⟩
  exact .inr ⟨_,e.inside,e.ni,e.nj,.inr a⟩

theorem Cycle.kept (w : Cycle c v) {m : ℕ} (hm : m < w.l) : Kept w (w.u m) (w.u (m+1)) :=
  ⟨(w.runs m hm).mem,w.atEndMem hm,w.different hm,w.touch hm,
   .inl (fun h => h.1 ⟨m,hm,.inl ⟨rfl,rfl⟩⟩)⟩

theorem propagate (w : Cycle c v) (hp : p ∈ D) (hq : q ∈ D)
    (hi : i ∈ v) (hj : j ∈ v) (ip : Near c v i p) (jq : Near c v j q)
    (A : Fin n → Prop) (start : A i)
    (step : ∀ t ∈ Icc (0:ℝ) 1, ∀ a b, Near c v a (mix p q t) → Near c v b (mix p q t) →
      Kept w a b → A a → A b) : A j := by
  classical
  by_contra stop
  let L (R : Fin n → Prop) := ⋃ a ∈ v.filter R, {t | Near c v a (mix p q t)}
  have closed (R) : IsClosed (L R) := by
    apply isClosed_biUnion_finset
    intro a _
    simp only [Near,ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (by unfold d mix; fun_prop) (by unfold d mix; fun_prop)
  have mem (t : ℝ) (R) : t ∈ L R ↔ ∃ a ∈ v, R a ∧ Near c v a (mix p q t) := by
    simp only [L,mem_iUnion,Finset.mem_filter,mem_ofPred_eq]
    constructor
    · rintro ⟨a,⟨ha,r⟩,b⟩
      exact ⟨a,ha,r,b⟩
    rintro ⟨a,ha,r,b⟩
    exact ⟨a,⟨ha,r⟩,b⟩
  let B := fun a => ¬ A a
  have pair : Icc (0:ℝ) 1 ⊆ L A ∪ L B := by
    intro t _
    obtain ⟨a,ha,h⟩ := Finset.exists_min_image v (fun k => d (mix p q t) (c k)) w.nonempty
    by_cases r : A a
    · exact .inl ((mem _ A).mpr ⟨a,ha,r,h⟩)
    exact .inr ((mem _ B).mpr ⟨a,ha,r,h⟩)
  have left : (Icc (0:ℝ) 1 ∩ L A).Nonempty :=
    ⟨0,⟨le_rfl,zero_le_one⟩,(mem _ _).mpr ⟨_,hi,start,by simpa [mix] using ip⟩⟩
  have right : (Icc (0:ℝ) 1 ∩ L B).Nonempty :=
    ⟨1,⟨zero_le_one,le_rfl⟩,(mem _ _).mpr ⟨_,hj,stop,by simpa [mix] using jq⟩⟩
  obtain ⟨t,ht,hA,hB⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    _ _ (closed A) (closed B) pair left right
  obtain ⟨a,ha,ra,na⟩ := (mem t A).mp hA
  obtain ⟨b,hb,rb,nb⟩ := (mem t B).mp hB
  let z := mix p q t
  have hz := mixD hp hq ht.1 ht.2
  obtain ⟨hk,nk⟩ := pivot_mem w z
  have r : A (pivot w z) := by
    by_cases e : a = pivot w z
    · exact e ▸ ra
    exact step t ht _ _ na nk ⟨ha,hk,e,⟨z,hz,na,nk⟩,.inr ⟨z,hz,na,nk,.inr rfl⟩⟩ ra
  by_cases e : pivot w z = b
  · exact rb (e ▸ r)
  exact rb (step t ht _ _ nk nb ⟨hk,hb,e,⟨z,hz,nk,nb⟩,.inr ⟨z,hz,nk,nb,.inl rfl⟩⟩ r)

theorem boundary_escape (hp : p ∈ D) (far : d p (c i) < d p (c k)) :
    ∃ q, sq q = 1 ∧ d q (c i) < d q (c k) := by
  have e : c i ≠ c k := fun h => far.ne (by rw [h])
  let x := c i - c k
  have pos : 0 < sq x := by
    simpa [x,sq,d] using positive_d _ _ e
  let r := Real.sqrt (sq x)
  have hr : 0 < r := Real.sqrt_pos.mpr pos
  have r2 : r^2 = sq x := Real.sq_sqrt pos.le
  let q : P := (x.1/r,x.2/r)
  have norm : sq q = 1 := by
    unfold q sq
    field_simp
    exact r2.symm
  have proj : dot x q = r := by
    unfold dot q
    field_simp
    unfold sq at r2; linarith only [r2]
  have cs : dot x p ≤ r := by
    have g : (dot x p)^2 + (cross x p)^2 = sq x * sq p := by unfold dot cross sq; ring
    change sq p ≤ 1 at hp
    nlinarith only [g,sq_nonneg (cross x p),mul_le_mul_of_nonneg_left hp pos.le,r2,hr]
  refine ⟨q,norm,?_⟩
  simp only [dot,x,Prod.fst_sub,Prod.snd_sub,d] at cs proj far ⊢
  linarith only [cs,proj,far]

theorem reach_boundary (w : Cycle c v) (strict : StrictCells c v)
    (hi : i ∈ v) (hk : k ∈ v) (ik : i ≠ k)
    (A : Fin n → Prop) (start : A i)
    (step : ∀ a b, a ≠ k → b ≠ k → Kept w a b → A a → A b) :
    ∃ t < w.l, w.u t ≠ k ∧ A (w.u t) := by
  obtain ⟨p,hp,h⟩ := strict i hi
  have ip : Near c v i p := by
    intro a ha
    by_cases e : a = i
    · simp [e]
    exact (h a ha e).le
  have far := h k hk ik.symm
  obtain ⟨q,hq,lt⟩ := boundary_escape hp far
  obtain ⟨t,ht,n⟩ := w.cover q hq
  have no (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (a) (na : Near c v a (mix p q r)) : a ≠ k := by
    intro e; subst a
    have eq := aff_dist (c k) (c i) p q r
    dsimp at eq
    rcases hr.2.eq_or_lt with e|e
    · rw [e] at eq
      rw [e] at na
      linarith only [eq,lt,na i hi]
    linarith only [eq,na i hi,mul_nonneg hr.1 (sub_nonneg.mpr lt.le),
      mul_pos (sub_pos.mpr e) (sub_pos.mpr far)]
  refine ⟨t,ht,fun e => lt.not_ge (e ▸ n i hi),?_⟩
  exact propagate w hp hq.le hi (w.runs _ ht).mem ip n A start
    (fun r hr a b u z => step a b (no r hr a u) (no r hr b z))

theorem connected_delete (w : Cycle c v) (strict : StrictCells c v)
    (hi : i ∈ v) (hj : j ∈ v) (hk : k ∈ v) (ik : i ≠ k) (jk : j ≠ k)
    (A : Fin n → Prop) (start : A i)
    (step : ∀ a b, a ≠ k → b ≠ k → Kept w a b → A a → A b) : A j := by
  classical
  by_contra bad
  obtain ⟨a,ha,na,ya⟩ := reach_boundary w strict hi hk ik A start step
  obtain ⟨b,hb,nb,yb⟩ := reach_boundary w strict hj hk jk (fun t => ¬ A t) bad
    (fun r s nr ns e x y => x (step s r ns nr e.swap y))
  have path (u v' : ℕ) (le : u ≤ v') (top : v' ≤ w.l)
      (ok : ∀ r, u ≤ r → r ≤ v' → w.u r ≠ k) : A (w.u u) ↔ A (w.u v') := by
    induction v' with
    | zero => rw [show u = 0 by omega]
    | succ l ih =>
      rcases le.eq_or_lt with e|lt
      · rw [e]
      have x := ok l (by omega) (by omega)
      have y := ok (l+1) (by omega) (by omega)
      have e := w.kept (by omega : l < w.l)
      exact (ih (by omega) (by omega) (fun r hr rl => ok r hr (by omega))).trans
        ⟨step _ _ x y e,step _ _ y x e.swap⟩
  have compare (s t) (hs : s < w.l) (ht : t < w.l) (ns : w.u s ≠ k)
      (nt : w.u t ≠ k) (le : s ≤ t) : A (w.u s) ↔ A (w.u t) := by
    by_cases ok : ∀ r, s ≤ r → r ≤ t → w.u r ≠ k
    · exact path _ _ le ht.le ok
    push Not at ok
    obtain ⟨r,rs,rt,rk⟩ := ok
    have sr : s < r := rs.lt_of_ne (fun h => ns (h.symm ▸ rk))
    have tr : r < t := rt.lt_of_ne (fun h => nt (h ▸ rk))
    have no (m) (hm : m < w.l) (ne : m ≠ r) : w.u m ≠ k :=
      fun h => ne (w.inj _ hm _ (by omega) (h.trans rk.symm))
    have left := path 0 s (by omega) hs.le (fun m _ ml => no m (by omega) (by omega))
    have right := path t w.l ht.le le_rfl (by
      intro m mt ml
      rcases ml.eq_or_lt with e|h
      · rw [e,w.close]; exact no 0 (by omega) (by omega)
      exact no m h (by omega))
    rw [w.close] at right
    exact left.symm.trans right.symm
  rcases le_total a b with l|l
  · exact yb ((compare a b ha hb na nb l).mp ya)
  exact yb ((compare b a hb ha nb na l).mpr ya)
#print axioms connected_delete

def AdditiveOn (E : Fin n → Fin n → Prop) (T : Fin n → Fin n → Fin n → Prop) :=
  ∀ W : Fin n → Fin n → ℤ, (∀ i, W i i = 0) → (∀ i j, W i j = -W j i) →
    (∀ i j k, T i j k → W i j + W j k = W i k) →
    ∃ F : Fin n → ℤ, ∀ i j, E i j → W i j = F j - F i

def Tile (w : Cycle c v) (i j k : Fin n) := ∃ p, Corner w i j k p

theorem Cut.unique (h : Cut w i j) (hp : p ∈ D) (a : Near c v i p) (b : Near c v j p) :
    h.2.choose = p := (h.2.choose_spec.2.2.2 _ hp a b).symm

theorem kept_exact (w : Cycle c v) (strict : StrictCells c v) :
    AdditiveOn (Kept w) (Tile w) := by
  classical
  intro W diag rev add
  let U := fun i j => if h : Cut w i j then
    W i (pivot w h.2.choose) - W j (pivot w h.2.choose) else W i j
  have cut (i j) (h : Cut w i j) (p) (hp : p ∈ D) (a : Near c v i p) (b : Near c v j p) :
      U i j = W i (pivot w p) - W j (pivot w p) := by
    unfold U; rw [dite_eq_left h,h.unique hp a b]
  have part (p) (hp : p ∈ D) (i j) (hi : i ∈ v) (hj : j ∈ v)
      (a : Near c v i p) (b : Near c v j p) :
      U i j = W i (pivot w p) - W j (pivot w p) := by
    by_cases h : Cut w i j
    · exact cut i j h p hp a b
    rw [show U i j = W i j by simp [U,h]]
    by_cases ij : i = j
    · simp [ij,diag]
    by_cases jz : j = pivot w p
    · rw [←jz,diag,sub_zero]
    by_cases zi : pivot w p = i
    · rw [zi,diag,zero_sub,rev i j]
    obtain ⟨hz,r⟩ := pivot_mem w p
    have f : FanFace w (i,j,pivot w p) :=
      ⟨⟨hi,hj,hz,ij,jz,zi,p,hp,a,b,r⟩,h,p,hp,a,b,rfl⟩
    exact eq_sub_of_add_eq (add i j _ (fan_corner f))
  have localId (i) (hi : i ∈ v) (j) (hj : j ∈ v) (k) (hk : k ∈ v)
      (g : Common c v (i,j,k)) : U i j + U j k = U i k := by
    obtain ⟨p,hp,a,b,d⟩ := g
    rw [part p hp i j hi hj a b,part p hp j k hj hk b d,part p hp i k hi hk a d]
    abel
  obtain ⟨F,hF⟩ := exact_weights strict w.nonempty U localId
  refine ⟨F,?_⟩
  rintro i j ⟨hi,hj,_,touch,e⟩
  rw [←hF _ hi _ hj touch]
  rcases e with h|⟨p,hp,a,b,h⟩
  · simp [U,h]
  rw [part p hp i j hi hj a b]
  rcases h with h|h
  · rw [h,diag,zero_sub,rev i j]
  rw [h,diag,sub_zero]

#print axioms kept_exact
end DiskCover.Plantri
