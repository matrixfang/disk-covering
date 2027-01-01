import Extrema
open Filter Topology
set_option maxHeartbeats 2400000
namespace DiskCover.Gap24
variable {c : Layout 24} {s : ℝ} {p z : P}
def U (c : Layout 24) (s : ℝ) : Set P :=
  {x | x ∈ D ∧ ∀ i, i ≠ 19 → s < d x (c i)}
def active (c : Layout 24) (s : ℝ) (p : P) (i : Fin 24) :=
  i ≠ 19 ∧ d p (c i) = s
def outside (c : Layout 24) (s : ℝ) (p : P) :=
  ∀ i, i ≠ 19 → s ≤ d p (c i)
def freeDir (c : Layout 24) (s : ℝ) (p v : P) :=
  0 < sq v ∧ ∀ i, active c s p i → 0 ≤ dot (p - c i) v

theorem advance (hp : sq p < 1) (ho : outside c s p) {v : P}
    (hv : freeDir c s p v) (hz : 0 ≤ dot (p-z) v ∨ s < d p z) :
    ∃ x ∈ U c s, (0 ≤ dot (p-z) v → d p z < d x z) ∧ (s < d p z → s < d x z) := by
  let g := fun t : ℝ => (p.1+t*v.1,p.2+t*v.2)
  have he : g 0 = p := by simp [g]
  have inc (a : P) (ha : 0 ≤ dot (p-a) v) (t : ℝ) (ht : 0 < t) : d p a < d (g t) a := by
    have pos := mul_pos (sq_pos_of_pos ht) hv.1
    have nn := mul_nonneg ht.le ha
    simp only [dot, Prod.fst_sub, Prod.snd_sub, sq, d, g] at pos nn ⊢
    linarith only [pos,nn]
  have stay (a : P) (h : s < d p a) : ∀ᶠ t in 𝓝[>] (0:ℝ), s < d (g t) a := by
    have hc : ContinuousAt (fun t => d (g t) a) 0 := by unfold d g; fun_prop (disch := positivity)
    exact (continuousAt_const.eventually_lt hc (by simpa [he] using h :
      (fun _ : ℝ => s) 0 < d (g 0) a)).filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), sq (g t) < 1 := by
    have hc : ContinuousAt (fun t => sq (g t)) 0 := by unfold sq g; fun_prop
    exact (hc.eventually_lt continuousAt_const (show sq (g 0) < 1 by rwa [he])).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, i ≠ 19 → s < d (g t) (c i) := by
    apply eventually_all.mpr
    intro i
    by_cases h : i = 19
    · exact Eventually.of_forall fun _ e => (e h).elim
    rcases (ho i h).eq_or_lt with e|e
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun _ => e.trans_lt (inc _ (hv.2 i ⟨h,e.symm⟩) t ht)
    exact (stay _ e).mono fun _ ht _ => ht
  have hz' : ∀ᶠ t in 𝓝[>] (0:ℝ), s < d p z → s < d (g t) z := by
    rcases hz with h|h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun e => e.trans (inc _ h t ht)
    exact (stay _ h).mono fun _ ht _ => ht
  have posT : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hd',hi',hz''⟩ := (posT.and (hd.and (hi.and hz'))).exists
  exact ⟨g t,⟨hd'.le,hi'⟩,fun h => inc _ h t ht,hz''⟩

theorem two (hs : 0 < s) (hp : sq p < 1) (ho : outside c s p)
    (hm : ∀ x ∈ U c s, d x z ≤ d p z) :
    ∃ i j, i ≠ j ∧ active c s p i ∧ active c s p j := by
  by_contra hn
  have tan : ∃ v, 0 < sq v ∧ ∀ i, active c s p i → dot (p-c i) v = 0 := by
    by_cases ex : ∃ i, active c s p i
    · obtain ⟨i,hi⟩ := ex
      refine ⟨(p.2-(c i).2,(c i).1-p.1),?_,?_⟩
      · have e := hi.2
        unfold sq
        unfold d at e
        dsimp
        linarith
      intro j hj
      have eq : i = j := by_contra fun ne => hn ⟨i,j,ne,hi,hj⟩
      subst j
      simp only [dot,Prod.fst_sub,Prod.snd_sub]
      ring
    exact ⟨(1,0),by norm_num [sq],fun i hi => (ex ⟨i,hi⟩).elim⟩
  obtain ⟨v,hv,h⟩ := tan
  have impossible (w : P) (hw : freeDir c s p w) (e : 0 ≤ dot (p-z) w) : False := by
    obtain ⟨x,hx,k,_⟩ := advance hp ho hw (.inl e)
    exact (hm x hx).not_gt (k e)
  rcases le_total 0 (dot (p-z) v) with e|e
  · exact impossible v ⟨hv,fun i hi => (h i hi).ge⟩ e
  apply impossible (-v)
  · refine ⟨by simpa [sq] using hv,?_⟩
    intro i hi
    have q := h i hi
    simp only [dot,Prod.fst_neg,Prod.snd_neg] at q ⊢
    linarith
  simp only [dot,Prod.fst_neg,Prod.snd_neg] at e ⊢
  linarith

def replace (c : Layout 24) (z : P) : Layout 24 := fun i => if i = 19 then z else c i

theorem fill : Covers (replace c z) s ↔ ∀ x ∈ U c s, d x z ≤ s := by
  constructor
  · intro cov x hx
    obtain ⟨i,hi⟩ := cov x hx.1
    by_cases e : i = 19
    · simpa [replace,e] using hi
    exact ((hx.2 i e).not_ge (by simpa [replace,e] using hi)).elim
  intro h x hx
  by_cases e : ∃ i, i ≠ 19 ∧ d x (c i) ≤ s
  · obtain ⟨i,hi,k⟩ := e
    exact ⟨i,by simpa [replace,hi] using k⟩
  push Not at e
  exact ⟨19,by simpa [replace] using h x ⟨hx,e⟩⟩

theorem five (V : Fin 5 → P) (hs : 0 < s) (cov : Covers c s)
    (inside : ∀ x, d x (c 19) ≤ s → sq x < 1)
    (necessary : ∀ k, sq (V k) < 1 ∧ outside c s (V k) ∧ ∃ v, freeDir c s (V k) v)
    (pairs : ∀ x, d x (c 19) ≤ s → outside c s x →
      ∀ i j, i ≠ j → active c s x i → active c s x j → ∃ k, x = V k) :
    Covers (replace c z) s ↔ ∀ k, d (V k) z ≤ s := by
  rw [fill]
  constructor
  · intro h k
    obtain ⟨a,b,v,hv⟩ := necessary k
    by_contra! e
    obtain ⟨x,hx,_,t⟩ := advance a b hv (.inr e)
    exact (h x hx).not_gt (t e)
  intro h x hx
  have sub : closure (U c s) ⊆ D :=
    closure_minimal (fun _ e => e.1) compactD.isClosed
  have comp := compactD.of_isClosed_subset isClosed_closure sub
  have cont (a : P) : Continuous (fun q => d q a) := by unfold d; fun_prop
  obtain ⟨p,hp,hm⟩ := comp.exists_isMaxOn ⟨x,subset_closure hx⟩ (cont z).continuousOn
  have old : d p (c 19) ≤ s := by
    apply closure_minimal (s := U c s) (t := {q | d q (c 19) ≤ s}) _ (isClosed_le (cont _) continuous_const) hp
    intro q hq
    obtain ⟨i,hi⟩ := cov q hq.1
    by_cases e : i = 19
    · subst i
      exact hi
    exact ((hq.2 i e).not_ge hi).elim
  have ho : outside c s p := by
    intro i hi
    exact closure_minimal (s := U c s) (t := {q | s ≤ d q (c i)})
      (fun _ e => (e.2 i hi).le) (isClosed_le continuous_const (cont _)) hp
  obtain ⟨i,j,ne,a,b⟩ := two (z := z) hs (inside p old) ho (fun _ e => hm (subset_closure e))
  obtain ⟨k,eq⟩ := pairs p old ho i j ne a b
  exact (hm (subset_closure hx)).trans (eq.symm ▸ h k : d p z ≤ s)

#print axioms five
end DiskCover.Gap24


