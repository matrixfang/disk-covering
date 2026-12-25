import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
open Filter Topology
namespace DiskCover
abbrev P := ℝ × ℝ
abbrev Layout (n : ℕ) := Fin n → P
def sq (p : P) := p.1^2 + p.2^2
def d (p c : P) := (p.1-c.1)^2 + (p.2-c.2)^2
def D : Set P := {p | sq p ≤ 1}
variable {n : ℕ} [NeZero n]
def f (c : Layout n) (p : P) := Finset.univ.inf' Finset.univ_nonempty (fun i => d p (c i))
def Covers (c : Layout n) (s : ℝ) := ∀ p ∈ D, ∃ i, d p (c i) ≤ s

theorem compactD : IsCompact D := by
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact ((Set.Icc (-1:ℝ) 1) ×ˢ (Set.Icc (-1:ℝ) 1))).of_isClosed_subset
  · exact isClosed_le (by unfold sq; fun_prop : Continuous sq) continuous_const
  intro p hp
  change p.1^2 + p.2^2 ≤ 1 at hp
  exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
         ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩

theorem max_exists (c : Layout n) : ∃ p ∈ D, IsMaxOn (f c) D p := by
  apply compactD.exists_isMaxOn ⟨(0,0), by simp [D,sq]⟩
  have hc := Continuous.finset_inf' (s := (Finset.univ : Finset (Fin n)))
    (f := fun i p => d p (c i)) Finset.univ_nonempty (by intros; unfold d; fun_prop)
  have he : f c = Finset.univ.inf' Finset.univ_nonempty (fun i p => d p (c i)) := by
    funext p
    simp [f, Finset.inf'_apply]
  rw [he]
  exact hc.continuousOn

theorem near_le (c : Layout n) (p : P) (i : Fin n) : f c p ≤ d p (c i) :=
  Finset.inf'_le (fun j => d p (c j)) (Finset.mem_univ i)

variable {c : Layout n} {p : P}

-- Inactive sites have a strict margin along every continuous path through p.
private theorem no_ascent (hm : IsMaxOn (f c) D p) (g : ℝ → P)
    (hg : ContinuousAt g 0) (h0 : g 0 = p)
    (hd : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ∈ D)
    (ha : ∀ i, f c p = d p (c i) → ∀ᶠ t in 𝓝[>] (0:ℝ), d p (c i) < d (g t) (c i)) :
    False := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, f c p < d (g t) (c i) := by
    apply eventually_all.mpr
    intro i
    rcases (near_le c p i).eq_or_lt with e | e
    · exact (ha i e).mono fun t ht => e.trans_lt ht
    have hc : ContinuousAt (fun t => d (g t) (c i)) 0 := by unfold d; fun_prop (disch := positivity)
    exact (continuousAt_const.eventually_lt hc (by simpa [h0] using e :
      (fun _ : ℝ => f c p) 0 < d (g 0) (c i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hi⟩ := (hd.and h).exists
  exact (hm ht).not_gt ((Finset.lt_inf'_iff _).2 fun i _ => hi i)

def dot (x y : P) := x.1*y.1 + x.2*y.2
def cross (x y : P) := x.1*y.2 - x.2*y.1

private theorem uphill (hm : IsMaxOn (f c) D p) (hp : sq p < 1)
    (v : P) (hv : 0 < sq v)
    (h : ∀ i, f c p = d p (c i) → 0 ≤ dot (p - c i) v) : False := by
  let g : ℝ → P := fun t => (p.1 + t*v.1, p.2 + t*v.2)
  have h0 : g 0 = p := by simp [g]
  apply no_ascent hm g (by unfold g; fun_prop) h0
  · have hc : ContinuousAt (fun t => sq (g t)) 0 := by unfold sq g; fun_prop
    exact ((hc.eventually_lt continuousAt_const (show sq (g 0) < 1 by rwa [h0])).filter_mono
      nhdsWithin_le_nhds).mono fun t ht => ht.le
  intro i hi
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have pos := mul_pos (sq_pos_of_pos ht) hv
  have nn := mul_nonneg ht.le (h i hi)
  simp only [dot, Prod.fst_sub, Prod.snd_sub, sq, d, g] at pos nn ⊢
  linarith only [pos,nn]

-- No nonzero vector can have constant projection on all nearest centers.
private theorem spread (hm : IsMaxOn (f c) D p) (hp : sq p < 1)
    (v : P) (hv : 0 < sq v) (a : ℝ) :
    ∃ i, f c p = d p (c i) ∧ dot (c i) v ≠ a := by
  by_contra hn
  have he (i) (hi : f c p = d p (c i)) : dot (c i) v = a :=
    by_contra fun h => hn ⟨i,hi,h⟩
  rcases le_total a (dot p v) with h | h
  · apply uphill hm hp v hv
    intro i hi
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    unfold dot at h
    linarith only [h, show (c i).1*v.1 + (c i).2*v.2 = a from he i hi]
  apply uphill hm hp (-v) (by simpa [sq] using hv)
  intro i hi
  simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  unfold dot at h
  linarith only [h, show (c i).1*v.1 + (c i).2*v.2 = a from he i hi]

def Triple (c : Layout n) (p : P) :=
  ∃ i j k, cross (c j - c i) (c k - c i) ≠ 0 ∧
    d p (c i) = d p (c j) ∧ d p (c i) = d p (c k)

theorem interior (hm : IsMaxOn (f c) D p) (hp : sq p < 1) : Triple c p := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun i => d p (c i))
  change f c p = d p (c i) at hi
  obtain ⟨j,hj,hn⟩ := spread hm hp (1,0) (by simp [sq]) (c i).1
  simp [dot] at hn
  let v : P := ((c i).2 - (c j).2, (c j).1 - (c i).1)
  have hv : 0 < sq v := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  obtain ⟨k,hk,hne⟩ := spread hm hp v hv (dot (c i) v)
  refine ⟨i,j,k,?_,hi.symm.trans hj, hi.symm.trans hk⟩
  intro h
  apply hne
  simp only [cross, Prod.fst_sub, Prod.snd_sub] at h
  simp only [dot,v]
  linarith only [h]

-- Rational parametrization of rotation through twice arctan u.
noncomputable def turn (p : P) (u : ℝ) : P :=
  (((1-u^2)*p.1 - 2*u*p.2)/(1+u^2), ((1-u^2)*p.2 + 2*u*p.1)/(1+u^2))

theorem turn_sq (p : P) (u : ℝ) : sq (turn p u) = sq p := by
  have hd : 0 < 1 + u^2 := by positivity
  simp only [sq,turn]
  field_simp
  ring

private theorem gain (p a : P) (t : ℝ) (ht : 0 < t)
    (h : 0 < cross p a ^ 2 + t * (cross p a ^ 2 * dot p a)) :
    d p a < d (turn p (-cross p a * t)) a := by
  let u := -cross p a * t
  have hd : 0 < 1 + u^2 := by positivity
  have he : (dot p a - dot (turn p u) a) * (1 + u^2) =
      2 * t * (cross p a ^ 2 + t * (cross p a ^ 2 * dot p a)) := by
    simp only [dot,turn]
    field_simp
    unfold u cross
    ring
  have hpos := pos_of_mul_pos_left (he.symm ▸ mul_pos (mul_pos (by norm_num) ht) h :
      0 < (dot p a - dot (turn p u) a) * (1 + u^2)) hd.le
  have hs := turn_sq p u
  change d p a < d (turn p u) a
  unfold sq at hs
  unfold dot at hpos
  unfold d
  linarith only [hs,hpos]

def PairEvent (c : Layout n) (p : P) :=
  ∃ i j, c i ≠ c j ∧ d p (c i) = d p (c j)

-- A fixed extra direction resolves a flat arc with nearest site at zero.
def axis : P := (1,0)
def Stationary (c : Layout n) (p : P) :=
  cross p axis = 0 ∨ ∃ i, c i ≠ 0 ∧ cross p (c i) = 0

private theorem turn_gain {a : P} (h : cross p a ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), d p a < d (turn p (-cross p a * t)) a := by
  let k := cross p a
  have hc : ContinuousAt (fun t : ℝ => k^2 + t*(k^2 * dot p a)) 0 := by fun_prop
  have he := continuousAt_const.eventually_lt hc
    (show 0 < k^2 + 0*(k^2 * dot p a) by simpa using sq_pos_of_ne_zero h)
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht he'
  exact gain p a t ht he'

set_option maxHeartbeats 800000 in
private theorem boundary (hm : IsMaxOn (f c) D p) (hp : sq p = 1)
    (tie : ∀ q ∈ D, f c p ≤ f c q → d q axis ≤ d p axis) :
    PairEvent c p ∨ Stationary c p := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun i => d p (c i))
  change f c p = d p (c i) at hi
  by_contra hn
  have eq (j) (hj : f c p = d p (c j)) : c i = c j :=
    by_contra fun ne => hn (.inl ⟨i,j,ne,hi.symm.trans hj⟩)
  by_cases z : c i = 0
  · let g := fun t : ℝ => turn p (-cross p axis * t)
    have hg : ContinuousAt g 0 := by
      unfold g turn
      fun_prop (disch := positivity)
    have eg : g 0 = p := by simp [g,turn]
    have big : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, f c p ≤ d (g t) (c j) := by
      apply eventually_all.mpr
      intro j
      rcases (near_le c p j).eq_or_lt with h | h
      · apply Eventually.of_forall
        intro t
        rw [h, ← eq j h,z]
        simpa [g,d,sq] using (turn_sq p (-cross p axis * t)).symm.le
      have hc : ContinuousAt (fun t => d (g t) (c j)) 0 :=
        (show Continuous (fun y => d y (c j)) by unfold d; fun_prop).continuousAt.comp hg
      exact ((continuousAt_const.eventually_lt hc (by simpa [eg] using h :
        (fun _ : ℝ => f c p) 0 < d (g 0) (c j))).filter_mono
          nhdsWithin_le_nhds).mono fun _ ht => ht.le
    obtain ⟨t,ht,hg'⟩ := (big.and (turn_gain (show cross p axis ≠ 0 from
      fun e => hn (.inr (.inl e))))).exists
    exact hg'.not_ge (tie (g t) ((turn_sq p _).trans_le hp.le)
      (Finset.le_inf' _ _ fun j _ => ht j))
  have nz : cross p (c i) ≠ 0 := fun e => hn (.inr (.inr ⟨i,z,e⟩))
  let g := fun t : ℝ => turn p (-cross p (c i) * t)
  have hg : ContinuousAt g 0 := by
    unfold g turn
    fun_prop (disch := positivity)
  apply no_ascent hm g hg (by simp [g,turn])
  · exact Eventually.of_forall fun t => show sq (g t) ≤ 1 from (turn_sq p _).trans_le hp.le
  intro j hj
  rw [← eq j hj]
  exact turn_gain nz

def Event (c : Layout n) (p : P) :=
  (sq p < 1 ∧ Triple c p) ∨ (sq p = 1 ∧ (PairEvent c p ∨ Stationary c p))

theorem event_iff (c : Layout n) (s : ℝ) :
    Covers c s ↔ ∀ p, Event c p → ∃ i, d p (c i) ≤ s := by
  constructor
  · intro h p he
    exact h p (he.elim (fun a => a.1.le) (fun b => b.1.le))
  intro h x hx
  obtain ⟨a,ha,hm⟩ := max_exists c
  have hc : Continuous (f c) := by
    have he : f c = Finset.univ.inf' Finset.univ_nonempty (fun i p => d p (c i)) := by
      funext p
      simp [f, Finset.inf'_apply]
    rw [he]
    exact Continuous.finset_inf' _ (by intros; unfold d; fun_prop)
  have hk := compactD.inter_right (isClosed_le (continuous_const (y := f c a)) hc)
  obtain ⟨p,⟨hp,hle⟩,tie⟩ := hk.exists_isMaxOn ⟨a,ha,le_refl (f c a)⟩
    (show Continuous (fun q => d q axis) by unfold d; fun_prop).continuousOn
  change f c a ≤ f c p at hle
  have hm' : IsMaxOn (f c) D p := fun _ hq => (hm hq).trans hle
  have ev : Event c p := by
    rcases lt_or_eq_of_le (show sq p ≤ 1 from hp) with e | e
    · exact Or.inl ⟨e, interior hm' e⟩
    exact Or.inr ⟨e, boundary hm' e (fun _ hq ge => tie ⟨hq,hle.trans ge⟩)⟩
  obtain ⟨i,hi⟩ := h p ev
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun j => d x (c j))
  exact ⟨j,hj.ge.trans ((hm' hx).trans ((near_le c p i).trans hi))⟩

end DiskCover
