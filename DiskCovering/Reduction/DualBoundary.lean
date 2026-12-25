import DiskCovering.Combinatorics.Plantri

-- Enumerate the successive maximal arcs. A turn ends exactly at the first repeated junction.
open Real Set Filter Topology
noncomputable section
namespace DiskCover.Plantri

variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)}
def pt (t : ℝ) : P := (cos t, sin t)
@[simp] theorem onCircle (t : ℝ) : sq (pt t) = 1 := cos_sq_add_sin_sq t
@[simp] theorem wrap (t : ℝ) : pt (t + 2*π) = pt t := by simp [pt]
theorem unitD (t : ℝ) : pt t ∈ D := (onCircle _).le

theorem cap_angle {a b u : ℝ} (_ab : a < b) (len : b < a + π)
    (au : a < u) (ub : u < b) : 0 < side (pt a) (pt b) (pt u) := by
  have h : 0 < cos ((a-b)/2) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith [pi_pos]⟩
  have w : cos ((b-a)/2) < cos ((a+b)/2-u) := by
    rw [← cos_abs ((a+b)/2-u)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
      (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have e (x : ℝ) : dot (pt a + pt b) (pt x) = 2*cos ((a+b)/2-x)*cos ((a-b)/2) := by
    have q := cos_add_cos (a-x) (b-x)
    rw [show (a-x+(b-x))/2 = (a+b)/2-x by ring,
        show (a-x-(b-x))/2 = (a-b)/2 by ring, cos_sub a x,cos_sub b x] at q
    simp only [dot,pt,Prod.fst_add,Prod.snd_add]
    linarith only [q]
  rw [side,e,e,show (a+b)/2-a = (b-a)/2 by ring]
  nlinarith only [mul_pos (sub_pos.mpr w) h]

theorem pt_ne {a b : ℝ} (ab : a < b) (len : b < a + 2*π) : pt a ≠ pt b := by
  intro eq
  have e : cos (b-a) = 1 := by
    have h : cos b = cos a := congrArg Prod.fst eq.symm
    have k : sin b = sin a := congrArg Prod.snd eq.symm
    rw [cos_sub,h,k,←pow_two,←pow_two,cos_sq_add_sin_sq]
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith) : cos (b-a) = 1 ↔ _).mp e
  linarith

def Hit (c : Layout n) (v : Finset (Fin n)) (i : Fin n) (a : ℝ) := Near c v i (pt a)

variable {i j : Fin n} {a b : ℝ}

theorem short_span (one : Single c v) (hi : i ∈ v)
    (ha : Hit c v i a) (hb : Hit c v i b) (ab : a < b) (len : b < a + π) :
    ∀ x ∈ Icc a b, Hit c v i x := by
  intro x hx
  rcases hx.1.eq_or_lt with e|ax
  · exact e ▸ ha
  rcases hx.2.eq_or_lt with e|xb
  · exact e.symm ▸ hb
  exact (one i hi _ _ (onCircle a) (onCircle b)
    (pt_ne ab (by linarith [pi_pos])) ha hb).2 _ (unitD _) (cap_angle ab len ax xb).le

theorem no_half (one : Single c v) (hi : i ∈ v)
    (ha : Hit c v i a) : ¬ Hit c v i (a+π) := by
  intro hb
  have h := (one i hi _ _ (onCircle a) (onCircle (a+π))
    (pt_ne (by linarith [pi_pos]) (by linarith [pi_pos])) ha hb).1
  exact h (by simp [pt,Prod.mk_add_mk])

theorem one_owner (one : Single c v) (strict : StrictCells c v) (hi : i ∈ v) (hj : j ∈ v)
    (ab : a < b) (len : b < a + π)
    (ia : Hit c v i a) (ib : Hit c v i b) (ja : Hit c v j a) (jb : Hit c v j b) : i = j := by
  by_contra ne
  obtain ⟨p,hp,sp⟩ := strict i hi
  let x := pt ((a+b)/2)
  have hx : 0 < side (pt a) (pt b) x := cap_angle ab len (by linarith) (by linarith)
  have key : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < side (pt a) (pt b) (mix x p r) := by
    have co : Continuous (fun r => side (pt a) (pt b) (mix x p r)) := by
      unfold side dot mix; fun_prop
    apply (co.continuousWithinAt.tendsto.eventually (lt_mem_nhds _))
    simpa [mix] using hx
  obtain ⟨r,hr,h0,h1⟩ := (key.and (eventually_mem_nhdsWithin.and
    (Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))))).exists
  have hne := pt_ne ab (by linarith [pi_pos])
  have inD := mixD (unitD ((a+b)/2)) hp (le_of_lt (show 0 < r from h0)) h1.le
  have hjm := (one j hj _ _ (onCircle a) (onCircle b) hne ja jb).2 _ inD hr.le i hi
  have him := (one i hi _ _ (onCircle a) (onCircle b) hne ia ib).2 x (unitD _) hx.le j hj
  have af : Aff (fun q => d q (c j) - d q (c i)) := by intro y z u; unfold d mix; ring
  have he := af x p r
  dsimp at he
  linarith only [he,hjm,mul_pos (show 0 < r from h0) (sub_pos.mpr (sp j hj (Ne.symm ne))),
    mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr him)]

structure Run (c : Layout n) (v : Finset (Fin n)) (i : Fin n) (a b : ℝ) : Prop where
  mem : i ∈ v
  inc : a < b
  small : b < a+π
  own : ∀ x ∈ Icc a b, Hit c v i x
  stop : ∀ x ∈ Ioo b (a+π), ¬ Hit c v i x

theorem step (one : Single c v) (ne : v.Nonempty) (x : ℝ) :
    ∃ i y, Run c v i x y := by
  have freq : ∃ᶠ t in 𝓝[>] x, ∃ i : Fin n, i ∈ v ∧ Hit c v i t := by
    apply Eventually.frequently
    exact Eventually.of_forall (fun t => Finset.exists_min_image v (fun i => d (pt t) (c i)) ne)
  obtain ⟨k,hk⟩ := frequently_exists.mp freq
  have mem := hk.exists.choose_spec.1
  have closed : IsClosed {t | Hit c v k t} := by
    simp only [Hit,Near,ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by unfold pt d; fun_prop) (by unfold pt d; fun_prop)
  have hx : Hit c v k x := closed.mem_of_frequently_of_tendsto
    (hk.mono fun _ h => h.2) nhdsWithin_le_nhds
  obtain ⟨u,⟨_,hu⟩,lo,up⟩ := (hk.and_eventually (eventually_mem_nhdsWithin.and
    (Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (show x < x+π by linarith [pi_pos]))))).exists
  change x < u at lo
  obtain ⟨y,⟨⟨_,le⟩,hy⟩,maxi⟩ := (isCompact_Icc.inter_right closed).exists_isMaxOn
    ⟨u,⟨lo.le,up.le⟩,hu⟩ continuous_id.continuousOn
  have lt : x < y := lo.trans_le (maxi ⟨⟨lo.le,up.le⟩,hu⟩)
  have sm := le.lt_of_ne (fun h => no_half one mem hx (h ▸ (show Hit c v k y from hy)))
  exact ⟨k,y,mem,lt,sm,short_span one mem hx hy lt sm, fun z hz hit =>
    hz.1.not_ge (maxi ⟨⟨(lt.trans hz.1).le,hz.2.le⟩,hit⟩)⟩

theorem Run.first (r : Run c v i a b) : Hit c v i a := r.own a ⟨le_rfl,r.inc.le⟩
theorem Run.last (r : Run c v i a b) : Hit c v i b := r.own b ⟨r.inc.le,le_rfl⟩

theorem Run.gap (one : Single c v) (r : Run c v i a b) {x : ℝ}
    (after : b < x) (before : x ≤ b+π) (own : Hit c v i x) : False := by
  rcases before.eq_or_lt with e|e
  · exact no_half one r.mem r.last (e ▸ own)
  obtain ⟨y,hy,lt⟩ := exists_between (lt_min after r.small)
  exact r.stop y ⟨hy,(lt_min_iff.mp lt).2⟩
    (short_span one r.mem r.last own after e y ⟨hy.le,(lt_min_iff.mp lt).1.le⟩)

theorem Run.next (one : Single c v) (r : Run c v i a b) {x y : ℝ}
    (q : Run c v i x y) (le : b ≤ x) : b + 2*π ≤ y := by
  by_contra! h
  by_cases k : y ≤ b+π
  · exact r.gap one (le.trans_lt q.inc) k q.last
  have back : Hit c v i (b+2*π) := by simpa [Hit] using r.last
  exact q.gap one h (by linarith) back

theorem Run.not_inside (one : Single c v) (strict : StrictCells c v)
    (r : Run c v i a b) {x y : ℝ} (q : Run c v j x y) (lo : x < b) (up : b ≤ y) :
    b = y := by
  by_contra ne
  obtain ⟨z,low,high⟩ := exists_between (max_lt r.inc lo)
  obtain ⟨a1,a2⟩ := max_lt_iff.mp low
  have same := one_owner one strict r.mem q.mem high
    (by linarith [r.small]) (r.own z ⟨a1.le,high.le⟩) r.last
    (q.own z ⟨a2.le,high.le.trans up⟩) (q.own b ⟨lo.le,up⟩)
  subst j
  exact r.gap one (up.lt_of_ne ne) (by linarith [q.small]) q.last

theorem Run.shift (r : Run c v i a b) : Run c v i (a+2*π) (b+2*π) := by
  refine ⟨r.mem,by linarith [r.inc],by linarith [r.small],?_,?_⟩
  · intro x hx
    obtain ⟨u,w⟩ := hx
    have h := r.own (x-2*π) ⟨by linarith,by linarith⟩
    simpa [Hit,pt,cos_sub_two_pi,sin_sub_two_pi] using h
  · intro x hx
    obtain ⟨u,w⟩ := hx
    have h := r.stop (x-2*π) ⟨by linarith,by linarith⟩
    simpa [Hit,pt,cos_sub_two_pi,sin_sub_two_pi] using h

structure Cycle (c : Layout n) (v : Finset (Fin n)) where
  l : ℕ
  big : 3 ≤ l
  u : ℕ → Fin n
  θ : ℕ → ℝ
  close : u l = u 0
  turn : θ l = θ 0 + 2*π
  inj : ∀ i < l, ∀ j < l, u i = u j → i = j
  runs : ∀ i < l, Run c v (u i) (θ i) (θ (i+1))

theorem cycle_exists (one : Single c v) (strict : StrictCells c v) (ne : v.Nonempty) :
    Nonempty (Cycle c v) := by
  classical
  choose label nextAngle hh using step one ne
  let θ : ℕ → ℝ := fun k => nextAngle^[k] (nextAngle 0)
  let u : ℕ → Fin n := fun k => label (θ k)
  have run (k : ℕ) : Run c v (u k) (θ k) (θ (k+1)) := by
    change Run c v _ _ (nextAngle^[k+1] (nextAngle 0))
    rw [Function.iterate_succ_apply']
    exact hh _
  have mono : StrictMono θ := strictMono_nat_of_lt_succ (fun k => (run k).inc)
  have cross : ∃ k, θ 0 + 2*π ≤ θ k := by
    obtain ⟨p,q,h,e⟩ := Finite.exists_ne_map_eq_of_infinite u
    have aux (i j : ℕ) (ij : i < j) (eq : u i = u j) : θ 0 + 2*π ≤ θ (j+1) := by
      have r := run i
      rw [eq] at r
      exact le_trans (add_le_add_left (mono.monotone (Nat.zero_le (i+1))) _)
        (r.next one (run j) (mono.monotone ij))
    rcases lt_or_gt_of_ne h with lt|gt
    · exact ⟨q+1,aux p q lt e⟩
    · exact ⟨p+1,aux q p gt e.symm⟩
  let l := Nat.find cross
  have top : θ 0 + 2*π ≤ θ l := Nat.find_spec cross
  have prior (k : ℕ) (hk : k < l) : θ k < θ 0 + 2*π :=
    lt_of_not_ge (Nat.find_min cross hk)
  have big : 3 ≤ l := by
    by_contra! h
    have le : θ l ≤ θ 2 := mono.monotone (by omega)
    linarith only [top,le,(run 0).small,(run 1).small]
  have turn : θ l = θ 0 + 2*π := by
    have r : Run c v (label 0) 0 (θ 0) := hh 0
    have q := run (l-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at q
    exact (r.shift.not_inside one strict q (prior _ (by omega)) top).symm
  have unique (i j : ℕ) (ij : i < j) (hj : j < l) (eq : u i = u j) : False := by
    have r := run i
    rw [eq] at r
    have h := r.next one (run j) (mono.monotone ij)
    linarith only [h,mono.monotone (show j+1 ≤ l from hj),turn,mono (Nat.zero_lt_succ i)]
  let w : ℕ → Fin n := fun k => if k = l then u 0 else u k
  have hw (k : ℕ) (hk : k < l) : w k = u k := ite_eq_right hk.ne
  refine ⟨l,big,w,θ,?_,turn,?_,?_⟩
  · rw [hw 0 (by omega)]; simp [w]
  · intro i hi j hj e
    rw [hw i hi, hw j hj] at e
    rcases lt_trichotomy i j with h|h|h
    · exact (unique i j h hj e).elim
    · exact h
    · exact (unique j i h hi e.symm).elim
  · intro i hi
    rw [hw i hi]; exact run i

theorem Cycle.size (w : Cycle c v) : w.l ≤ v.card := by
  have h := Finset.card_le_card_of_injOn w.u (s := Finset.range w.l) (t := v)
    (fun i h => (w.runs i (Finset.mem_range.mp h)).mem)
    (fun i hi j hj => w.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
  simpa using h

theorem Cycle.atEnd (w : Cycle c v) {m : ℕ} (hm : m < w.l) :
    Hit c v (w.u (m+1)) (w.θ (m+1)) := by
  rcases (show m+1 ≤ w.l from hm).eq_or_lt with e|lt
  · rw [e,w.close,w.turn,Hit,wrap]
    exact (w.runs 0 (by have := w.big; omega)).first
  exact (w.runs _ lt).first

theorem Cycle.different (w : Cycle c v) {m : ℕ} (hm : m < w.l) :
    w.u m ≠ w.u (m+1) := by
  rcases (show m+1 ≤ w.l from hm).eq_or_lt with e|lt
  · rw [e,w.close]
    intro h
    have := w.inj m hm 0 (by omega) h
    have := w.big
    omega
  exact fun h => (Nat.ne_of_lt (Nat.lt_succ_self m)) (w.inj _ hm _ lt h)

theorem Cycle.atEndMem (w : Cycle c v) {m : ℕ} (hm : m < w.l) :
    w.u (m+1) ∈ v := by
  rcases (show m+1 ≤ w.l from hm).eq_or_lt with e|lt
  · rw [e,w.close]
    exact (w.runs 0 (by omega)).mem
  exact (w.runs _ lt).mem

def Common (c : Layout n) (v : Finset (Fin n)) (x : Face n) :=
  ∃ p ∈ D, Near c v x.1 p ∧ Near c v x.2.1 p ∧ Near c v x.2.2 p

def Filling (w : Cycle c v) (g : Mesh n) :=
  g.v = v ∧ Disk g ∧
  (∀ x, x ∈ g.b ↔ ∃ m < w.l, x = (w.u m,w.u (m+1))) ∧
  ∀ x ∈ g.f, Common c v x

theorem Filling.dual {w : Cycle c v} {g : Mesh n} (h : Filling w g) : Dual c v g :=
  ⟨h.1,h.2.1,⟨w.l,w.big,w.u,w.θ,w.close,w.turn,w.inj,h.2.2.1,
    fun i hi => ⟨(w.runs i hi).inc.le,(w.runs i hi).own⟩⟩,h.2.2.2⟩

#print axioms cycle_exists
#print axioms Filling.dual
end DiskCover.Plantri
