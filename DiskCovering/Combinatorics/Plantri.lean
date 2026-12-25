import DiskCovering.Geometry.Extrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Max

namespace DiskCover.Plantri
open Finset
variable {n : ℕ}
abbrev Face (n : ℕ) := Fin n × Fin n × Fin n

-- b is the directed boundary, f the oriented inner triangles.
structure Mesh (n : ℕ) where
  v : Finset (Fin n)
  b : Finset (Fin n × Fin n)
  f : Finset (Face n)

def edge (g : Mesh n) (i j : Fin n) : Prop :=
  ∃ x ∈ g.f, i ∈ [x.1,x.2.1,x.2.2] ∧ j ∈ [x.1,x.2.1,x.2.2]

def split (g : Mesh n) (i j k a : Fin n) : Mesh n :=
  ⟨insert a g.v, g.b, insert (i,j,a) (insert (j,k,a)
    (insert (k,i,a) (g.f.erase (i,j,k))))⟩

-- A constructive presentation of simple triangulated disks.
inductive Disk : Mesh n → Prop
  | tri (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
      Disk ⟨{i,j,k}, {(i,j),(j,k),(k,i)}, {(i,j,k)}⟩
  | ear {g : Mesh n} {i j a} (ok : Disk g) (e : (i,j) ∈ g.b) (new : a ∉ g.v) :
      Disk ⟨insert a g.v, insert (i,a) (insert (a,j) (g.b.erase (i,j))),
        insert (j,i,a) g.f⟩
  | join {g : Mesh n} {i j k} (ok : Disk g) (e : (i,j) ∈ g.b) (e' : (j,k) ∈ g.b)
      (ne : i ≠ k) (fresh : ¬ edge g i k) :
      Disk ⟨g.v, insert (i,k) ((g.b.erase (i,j)).erase (j,k)), insert (k,j,i) g.f⟩
  | refineFace {g : Mesh n} {i j k a} (ok : Disk g) (face : (i,j,k) ∈ g.f)
      (new : a ∉ g.v) : Disk (split g i j k a)

def boundary (g : Mesh n) (c : Layout n) (s : ℝ) : Prop :=
  ∃ (l : ℕ) (_ : 3 ≤ l) (u : ℕ → Fin n) (θ : ℕ → ℝ),
    u l = u 0 ∧ θ l = θ 0 + 2 * Real.pi ∧
    (∀ i < l, ∀ j < l, u i = u j → i = j) ∧
    (∀ x, x ∈ g.b ↔ ∃ i < l, x = (u i, u (i+1))) ∧
    ∀ i < l, θ i ≤ θ (i+1) ∧ ∀ a ∈ Set.Icc (θ i) (θ (i+1)),
      d (Real.cos a, Real.sin a) (c (u i)) ≤ s

def meet (c : Layout n) (s : ℝ) (x : Face n) : Prop :=
  ∃ p ∈ D, d p (c x.1) ≤ s ∧ d p (c x.2.1) ≤ s ∧ d p (c x.2.2) ≤ s

def Witness (g : Mesh n) (c : Layout n) (s : ℝ) : Prop :=
  boundary g c s ∧ ∀ x ∈ g.f, meet c s x

def Improvement (n : ℕ) (t : ℝ) : Prop := ∃ (c : Layout n) (s : ℝ), s < t ∧ Covers c s

def Represented (n : ℕ) (t : ℝ) : Prop :=
  ∃ (g : Mesh n) (c : Layout n) (s : ℝ), s < t ∧ Disk g ∧ g.v = univ ∧ Witness g c s

def Target : Prop := ∀ n : ℕ, 3 ≤ n → ∀ t : ℝ, 0 < t → t ≤ 1 →
  Improvement n t → Represented n t

theorem incidence {g : Mesh n} (h : Disk g) :
    g.f.Nonempty ∧ (∀ x ∈ g.f, x.1 ∈ g.v ∧ x.2.1 ∈ g.v ∧ x.2.2 ∈ g.v) ∧
    (∀ x ∈ g.b, x.1 ∈ g.v ∧ x.2 ∈ g.v) := by
  induction h with
  | tri i j k _ _ _ =>
    refine ⟨⟨(i,j,k), by simp⟩, ?_, ?_⟩ <;> simp
  | @ear g i j a _ e _ ih =>
    obtain ⟨hi,hj⟩ := ih.2.2 _ e
    refine ⟨⟨(j,i,a), by simp⟩, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp [hi,hj]
      obtain ⟨u,v,w⟩ := ih.2.1 _ hx
      simp [u,v,w]
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp [hi]
      rcases mem_insert.mp hx with rfl|hx
      · simp [hj]
      obtain ⟨u,v⟩ := ih.2.2 _ (mem_of_mem_erase hx)
      simp [u,v]
  | @join g i j k _ e e' _ _ ih =>
    obtain ⟨hi,hj⟩ := ih.2.2 _ e
    have hk := (ih.2.2 _ e').2
    refine ⟨⟨(k,j,i), by simp⟩, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hk,hj,hi⟩
      exact ih.2.1 _ hx
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hi,hk⟩
      exact ih.2.2 _ (mem_of_mem_erase (mem_of_mem_erase hx))
  | @refineFace g i j k a _ e _ ih =>
    obtain ⟨hi,hj,hk⟩ := ih.2.1 _ e
    refine ⟨⟨(i,j,a), by simp [split]⟩, ?_, ?_⟩
    · intro x hx
      simp only [split,mem_insert,mem_erase] at hx
      rcases hx with rfl|rfl|rfl|⟨_,hx⟩
      · simp [split,hi,hj]
      · simp [split,hj,hk]
      · simp [split,hk,hi]
      obtain ⟨u,v,w⟩ := ih.2.1 _ hx
      simp [split,u,v,w]
    · intro x hx
      obtain ⟨u,v⟩ := ih.2.2 _ hx
      simp [split,u,v]

theorem pad {g : Mesh n} {c : Layout n} {s : ℝ} (ok : Disk g) (w : Witness g c s) :
    ∃ (h : Mesh n) (z : Layout n), Disk h ∧ h.v = univ ∧ Witness h z s := by
  by_cases full : g.v = univ
  · exact ⟨g,c,ok,full,w⟩
  have miss : ∃ a, a ∉ g.v := by
    by_contra! h
    exact full (eq_univ_of_forall h)
  obtain ⟨a,ha⟩ := miss
  obtain ⟨⟨i,j,k⟩,e⟩ := (incidence ok).1
  obtain ⟨p,hp,hi,hj,hk⟩ := w.2 _ e
  let z : Layout n := fun b => if b = a then p else c b
  have same (b) (hb : b ∈ g.v) : z b = c b :=
    ite_eq_right (show b ≠ a from fun h => ha (h ▸ hb))
  have pp : d p (z a) ≤ s := by
    have pos : 0 ≤ s := le_trans (by unfold d; positivity) hi
    simpa [z,d] using pos
  obtain ⟨vi,vj,vk⟩ := (incidence ok).2.1 _ e
  have wi : d p (z i) ≤ s := (same i vi).symm ▸ hi
  have wj : d p (z j) ≤ s := (same j vj).symm ▸ hj
  have wk : d p (z k) ≤ s := (same k vk).symm ▸ hk
  have step : Witness (split g i j k a) z s := by
    constructor
    · obtain ⟨l,hl,u,θ,hu,ht,inj,b,arcs⟩ := w.1
      refine ⟨l,hl,u,θ,hu,ht,inj,b,fun r hr => ?_⟩
      have mem := ((incidence ok).2.2 _ ((b _).mpr ⟨r,hr,rfl⟩)).1
      rw [same (u r) mem]
      exact arcs r hr
    · intro x hx
      simp only [split,mem_insert,mem_erase] at hx
      rcases hx with rfl|rfl|rfl|⟨_,hx⟩
      · exact ⟨p,hp,wi,wj,pp⟩
      · exact ⟨p,hp,wj,wk,pp⟩
      · exact ⟨p,hp,wk,wi,pp⟩
      obtain ⟨u,v,r⟩ := (incidence ok).2.1 _ hx
      unfold meet
      rw [same _ u, same _ v, same _ r]
      exact w.2 _ hx
  exact pad (.refineFace ok e ha) step
termination_by n - g.v.card
decreasing_by
  have h := card_lt_univ_of_notMem ha
  rw [Fintype.card_fin] at h
  simp only [split,card_insert_of_notMem ha]
  omega

def Subcover (c : Layout n) (s : ℝ) (v : Finset (Fin n)) :=
  ∀ p ∈ D, ∃ i ∈ v, d p (c i) ≤ s

def Private (c : Layout n) (s : ℝ) (v : Finset (Fin n)) :=
  ∀ i ∈ v, ∃ p ∈ D, d p (c i) ≤ s ∧ ∀ j ∈ v, j ≠ i → s < d p (c j)

theorem minimal {c : Layout n} {s : ℝ} (cov : Covers c s) :
    ∃ v, Subcover c s v ∧ Private c s v := by
  classical
  let sets := (univ : Finset (Fin n)).powerset.filter (Subcover c s)
  have all : Subcover c s univ := by simpa [Subcover,Covers] using cov
  have mem (v) : v ∈ sets ↔ Subcover c s v := by simp [sets]
  obtain ⟨v,hv,small⟩ := exists_min_image sets Finset.card ⟨univ,(mem _).mpr all⟩
  have sub := (mem _).mp hv
  refine ⟨v,sub,fun i hi => ?_⟩
  have bad : ¬ Subcover c s (v.erase i) := by
    intro good
    exact (card_erase_lt_of_mem hi).not_ge (small _ ((mem _).mpr good))
  unfold Subcover at bad
  push Not at bad
  obtain ⟨p,hp,h⟩ := bad
  obtain ⟨j,hj,hc⟩ := sub p hp
  have eq : j = i := by
    by_contra ne
    exact (h j (mem_erase.mpr ⟨ne,hj⟩)).not_ge hc
  subst j
  exact ⟨p,hp,hc,fun k hk ne => h k (mem_erase.mpr ⟨ne,hk⟩)⟩


noncomputable def mix (x y : P) (u : ℝ) : P :=
  ((1-u)*x.1+u*y.1,(1-u)*x.2+u*y.2)

theorem mixD {x y : P} (hx : x ∈ D) (hy : y ∈ D) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    mix x y u ∈ D := by
  change sq _ ≤ 1
  have eq : sq (mix x y u) = (1-u)*sq x+u*sq y-u*(1-u)*d x y := by
    unfold mix sq d; ring
  rw [eq]
  have pos : 0 ≤ d x y := by unfold d; positivity
  have v := sub_nonneg.mpr hv
  change sq x ≤ 1 at hx
  change sq y ≤ 1 at hy
  nlinarith only [mul_le_mul_of_nonneg_left hx v,mul_le_mul_of_nonneg_left hy hu,
    mul_nonneg (mul_nonneg hu v) pos]

def Aff (F : P → ℝ) := ∀ (x y : P) (u : ℝ), F (mix x y u) = (1-u)*F x + u*F y

noncomputable def side (a b x : P) := dot (a+b) x - dot (a+b) a

theorem chord {a b z : P} (ha : sq a = 1) (hb : sq b = 1) (ne : a ≠ b)
    (nonanti : a+b ≠ 0) (hz : z ∈ D) (h : side a b z = 0) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, z = mix a b u := by
  have col : (a.1-b.1)*(z.2-a.2) = (a.2-b.2)*(z.1-a.1) := by
    have ort : (a.1+b.1)*(z.1-a.1)+(a.2+b.2)*(z.2-a.2) = 0 := by
      simp only [side,dot,Prod.fst_add,Prod.snd_add] at h
      linarith only [h]
    have ab : (a.1+b.1)*(a.1-b.1)+(a.2+b.2)*(a.2-b.2) = 0 := by
      unfold sq at ha hb; linarith only [ha,hb]
    by_cases e : a.1+b.1 = 0
    · have e' : a.2+b.2 ≠ 0 := fun he => nonanti (Prod.ext e he)
      apply mul_left_cancel₀ e'
      linear_combination (a.1-b.1)*ort - (z.1-a.1)*ab
    · apply mul_left_cancel₀ e
      linear_combination (z.2-a.2)*ab - (a.2-b.2)*ort
  obtain ⟨u,eq⟩ : ∃ u, z = mix a b u := by
    by_cases e : a.1 = b.1
    · have h2 : b.2-a.2 ≠ 0 := sub_ne_zero.mpr (fun eq => ne (Prod.ext e eq.symm))
      refine ⟨(z.2-a.2)/(b.2-a.2), Prod.ext ?_ ?_⟩ <;> simp only [mix] <;>
        field_simp <;> linarith only [col]
    · have h1 := sub_ne_zero.mpr (Ne.symm e)
      refine ⟨(z.1-a.1)/(b.1-a.1), Prod.ext ?_ ?_⟩ <;> simp only [mix] <;>
        field_simp <;> linarith only [col]
  have pos : 0 < d a b := by
    unfold d
    by_contra! nn
    exact ne (Prod.ext (by nlinarith [sq_nonneg (a.2-b.2)]) (by nlinarith [sq_nonneg (a.1-b.1)]))
  have id : sq z = (1-u)*sq a+u*sq b-u*(1-u)*d a b := by
    rw [eq]; unfold sq mix d; ring
  rw [ha,hb] at id
  change sq z ≤ 1 at hz
  have nonneg : 0 ≤ u*(1-u) := nonneg_of_mul_nonneg_left (by linarith only [id,hz]) pos
  exact ⟨u,⟨by nlinarith, by nlinarith⟩,eq⟩


theorem cap {a b x y : P} (ha : sq a = 1) (hb : sq b = 1) (ne : a ≠ b)
    (nonanti : a+b ≠ 0) (hx : x ∈ D) (hy : y ∈ D)
    (sx : 0 ≤ side a b x) (sy : side a b y < 0)
    {F : P → ℝ} (aff : Aff F) (fa : 0 ≤ F a) (fb : 0 ≤ F b) (fy : F y ≤ 0) :
    0 ≤ F x := by
  have pos : 0 < side a b x - side a b y := by linarith
  let u := side a b x / (side a b x - side a b y)
  have hu : 0 ≤ u := div_nonneg sx pos.le
  have hv : u < 1 := (div_lt_one pos).mpr (by linarith)
  have fs : Aff (side a b) := by intro x y u; unfold side dot mix; ring
  have h : side a b (mix x y u) = 0 := by
    rw [fs]; unfold u; field_simp; ring
  obtain ⟨v,⟨v0,v1⟩,e⟩ := chord ha hb ne nonanti (mixD hx hy hu hv.le) h
  have eq := congrArg F e
  rw [aff,aff] at eq
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hv)
  linarith only [eq,mul_nonpos_of_nonneg_of_nonpos hu fy,
    mul_nonneg (sub_nonneg.mpr v1) fa,mul_nonneg v0 fb]

def Near (c : Layout n) (v : Finset (Fin n)) (i : Fin n) (p : P) :=
  ∀ j ∈ v, d p (c i) ≤ d p (c j)

def Single (c : Layout n) (v : Finset (Fin n)) := ∀ i ∈ v,
  ∀ a b : P, sq a = 1 → sq b = 1 → a ≠ b → Near c v i a → Near c v i b →
  a + b ≠ 0 ∧ ∀ x ∈ D, 0 ≤ side a b x → Near c v i x

theorem single {c : Layout n} {v : Finset (Fin n)} {s : ℝ} (lt : s < 1)
    (sub : Subcover c s v) (priv : Private c s v) : Single c v := by
  intro i hi a b ha hb ne na nb
  have bound (x : P) (hx : sq x = 1) (nx : Near c v i x) : d x (c i) ≤ s := by
    obtain ⟨j,hj,h⟩ := sub x hx.le
    exact (nx j hj).trans h
  have da := bound a ha na
  have db := bound b hb nb
  have nonanti : a+b ≠ 0 := by
    intro e
    have e1 : a.1+b.1 = 0 := congrArg Prod.fst e
    have e2 : a.2+b.2 = 0 := congrArg Prod.snd e
    unfold sq at ha hb
    unfold d at da db
    linarith only [lt,ha,hb,da,db,sq_nonneg (c i).1,sq_nonneg (c i).2,
      congrArg (fun z => z*(c i).1) e1,congrArg (fun z => z*(c i).2) e2]
  have so : side a b 0 < 0 := by
    have sp : 0 < sq (a+b) := by
      unfold sq
      by_contra! h
      exact nonanti (Prod.ext (by change (a+b).1 = 0; nlinarith [sq_nonneg (a+b).2])
        (by change (a+b).2 = 0; nlinarith [sq_nonneg (a+b).1]))
    simp only [sq,side,dot,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at *
    linarith only [ha,hb,sp]
  refine ⟨nonanti,fun x hx sx j hj => ?_⟩
  by_cases eq : j = i
  · simp [eq]
  obtain ⟨y,hy,dy,py⟩ := priv j hj
  have far := py i hi (Ne.symm eq)
  have sy : side a b y < 0 := by
    by_contra! h
    let F := fun p : P => s-1+sq p-d p (c i)
    have af : Aff F := by intro x y u; unfold F sq d mix; ring
    have h0 : F 0 ≤ 0 := by
      simp [F,sq,d]
      nlinarith [sq_nonneg (c i).1,sq_nonneg (c i).2]
    have good := cap ha hb ne nonanti hy (show (0:P) ∈ D by simp [D,sq]) h so af
      (by unfold F; linarith) (by unfold F; linarith) h0
    change sq y ≤ 1 at hy
    unfold F at good
    linarith
  have af : Aff (fun p => d p (c j) - d p (c i)) := by intro x y u; unfold d mix; ring
  exact sub_nonneg.mp (cap ha hb ne nonanti hx hy sx sy af
    (sub_nonneg.mpr (na j hj)) (sub_nonneg.mpr (nb j hj))
    (sub_nonpos.mpr (dy.trans far.le)))


-- The remaining geometric lemma is independent of radii and of the catalogue.
def StrictCells (c : Layout n) (v : Finset (Fin n)) :=
  ∀ i ∈ v, ∃ p ∈ D, ∀ j ∈ v, j ≠ i → d p (c i) < d p (c j)

def Dual (c : Layout n) (v : Finset (Fin n)) (g : Mesh n) : Prop :=
  g.v = v ∧ Disk g ∧
  (∃ (l : ℕ) (_ : 3 ≤ l) (u : ℕ → Fin n) (θ : ℕ → ℝ),
    u l = u 0 ∧ θ l = θ 0 + 2 * Real.pi ∧
    (∀ i < l, ∀ j < l, u i = u j → i = j) ∧
    (∀ x, x ∈ g.b ↔ ∃ i < l, x = (u i, u (i+1))) ∧
    ∀ i < l, θ i ≤ θ (i+1) ∧ ∀ a ∈ Set.Icc (θ i) (θ (i+1)),
      Near c v (u i) (Real.cos a, Real.sin a)) ∧
  ∀ x ∈ g.f, ∃ p ∈ D, Near c v x.1 p ∧ Near c v x.2.1 p ∧ Near c v x.2.2 p

def Dualization : Prop :=
  ∀ (n : ℕ) (c : Layout n) (v : Finset (Fin n)), v.Nonempty →
    StrictCells c v → Single c v → ∃ g, Dual c v g

theorem prepare {c : Layout n} {s : ℝ} (cov : Covers c s) (lt : s < 1) :
    ∃ v, v.Nonempty ∧ StrictCells c v ∧ Single c v ∧ Subcover c s v := by
  obtain ⟨v,sub,priv⟩ := minimal cov
  obtain ⟨i,hi,_⟩ := sub 0 (by simp [D,sq])
  refine ⟨v,⟨i,hi⟩,?_,single lt sub priv,sub⟩
  intro j hj
  obtain ⟨p,hp,h,other⟩ := priv j hj
  exact ⟨p,hp,fun k hk ne => h.trans_lt (other k hk ne)⟩

theorem extract {c : Layout n} {v : Finset (Fin n)} {g : Mesh n} {s : ℝ}
    (sub : Subcover c s v) (du : Dual c v g) : Witness g c s := by
  have bound {i : Fin n} {p : P} (hp : p ∈ D) (h : Near c v i p) : d p (c i) ≤ s := by
    obtain ⟨j,hj,e⟩ := sub p hp
    exact (h j hj).trans e
  obtain ⟨_,_,⟨l,hl,u,θ,e,t,inj,b,arcs⟩,faces⟩ := du
  constructor
  · refine ⟨l,hl,u,θ,e,t,inj,b, fun i hi => ⟨(arcs i hi).1,fun a ha => ?_⟩⟩
    exact bound (by change Real.cos a ^ 2 + Real.sin a ^ 2 ≤ 1
                    linarith only [Real.sin_sq_add_cos_sq a]) ((arcs i hi).2 a ha)
  · intro x hx
    obtain ⟨p,hp,h1,h2,h3⟩ := faces x hx
    exact ⟨p,hp,bound hp h1,bound hp h2,bound hp h3⟩

theorem target_of_dualization (dualize : Dualization) : Target := by
  rintro n _ t _ ht ⟨c,s,lt,cov⟩
  obtain ⟨v,ne,strict,arc,sub⟩ := prepare cov (lt.trans_le ht)
  obtain ⟨g,du⟩ := dualize n c v ne strict arc
  obtain ⟨h,z,ok,full,w⟩ := pad du.2.1 (extract sub du)
  exact ⟨h,z,s,lt,ok,full,w⟩

-- A catalogue may use any representatives up to relabelling and reflection.
-- An orientation-reversing representative can first have its orientation
-- reversed globally. The following interface uses the resulting oriented maps.
def MapsFace (σ : Equiv.Perm (Fin n)) (y x : Face n) :=
  x = (σ y.1, σ y.2.1, σ y.2.2) ∨ x = (σ y.2.1, σ y.2.2, σ y.1) ∨
  x = (σ y.2.2, σ y.1, σ y.2.1)

def Relabel (g h : Mesh n) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ x y, (σ x, σ y) ∈ h.b ↔ (x,y) ∈ g.b) ∧
  (∀ x ∈ h.f, ∃ y ∈ g.f, MapsFace σ y x) ∧
  (∀ y ∈ g.f, ∃ x ∈ h.f, MapsFace σ y x)

theorem transfer {g h : Mesh n} {c : Layout n} {s : ℝ} {σ : Equiv.Perm (Fin n)}
    (iso : Relabel g h σ) (w : Witness g c s) : Witness h (c ∘ σ.symm) s := by
  obtain ⟨⟨l,hl,u,θ,e,t,inj,b,arcs⟩,faces⟩ := w
  constructor
  · refine ⟨l,hl,σ ∘ u,θ,congrArg σ e,t,fun i hi j hj he => inj i hi j hj
      (σ.injective he),?_,?_⟩
    · rintro ⟨x,y⟩
      obtain ⟨a,rfl⟩ := σ.surjective x
      obtain ⟨d,rfl⟩ := σ.surjective y
      simp only [iso.1, b, Function.comp_apply, Prod.mk.injEq, σ.injective.eq_iff]
    · simpa using arcs
  · intro x hx
    obtain ⟨y,hy,eq⟩ := iso.2.1 x hx
    obtain ⟨p,hp,a,b',d'⟩ := faces y hy
    rcases eq with rfl|rfl|rfl <;>
      exact ⟨p,hp,by simp [a,b',d']⟩

def Complete (cat : Finset (Mesh n)) :=
  ∀ g : Mesh n, Disk g → g.v = univ → ∃ h ∈ cat, ∃ σ, Relabel g h σ

def CatalogueTarget : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ cat : Finset (Mesh n),
    Complete cat → Improvement n t →
    ∃ g ∈ cat, ∃ (z : Layout n) (s : ℝ), s < t ∧ Witness g z s

theorem catalogue_of_target (h : Target) : CatalogueTarget := by
  intro m hm t ht le cat complete better
  obtain ⟨g,c,s,lt,ok,full,w⟩ := h m hm t ht le better
  obtain ⟨k,hk,σ,iso⟩ := complete g ok full
  exact ⟨k,hk,c ∘ σ.symm,s,lt,transfer iso w⟩

#print axioms prepare
#print axioms extract
#print axioms pad
#print axioms target_of_dualization
#print axioms catalogue_of_target
end DiskCover.Plantri
