import DiskCovering.Reduction.DualBoundary

-- Restrict the nearest-site decomposition to a segment. At the first exit a strictly better endpoint label ties.
open Real Set Filter Topology
noncomputable section
namespace DiskCover.Plantri
variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)} {i j : Fin n} {x y : P}

theorem aff_dist (a b : P) : Aff (fun z => d z a - d z b) := by
  intro x y t; unfold d mix; ring

theorem Cycle.cover (w : Cycle c v) (x : P) (hx : sq x = 1) :
    ∃ i < w.l, Near c v (w.u i) x := by
  obtain ⟨a,e⟩ : ∃ a, pt a = x := by
    unfold sq at hx
    have a1 : x.1 ∈ Icc (cos π) (cos 0) := by
      rw [cos_pi,cos_zero]; constructor <;> nlinarith [sq_nonneg x.2]
    obtain ⟨t,_,hu⟩ := intermediate_value_Icc' pi_pos.le continuous_cos.continuousOn a1
    have ht := sin_sq_add_cos_sq t
    rw [hu] at ht
    have : (sin t-x.2)*(sin t+x.2) = 0 := by linarith
    rcases mul_eq_zero.mp this with l|r
    · exact ⟨t,Prod.ext hu (sub_eq_zero.mp l)⟩
    exact ⟨-t,Prod.ext (cos_neg t |>.trans hu) (by change sin (-t) = x.2; rw [sin_neg]; linarith)⟩
  obtain ⟨k,hk⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) a (w.θ 0) |>.exists
  let t := a - k • (2*π)
  have tx : pt t = x := by simpa [t,pt, zsmul_eq_mul,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi] using e
  have ex : ∃ i, t < w.θ i := ⟨w.l,by rw [w.turn]; exact hk.2⟩
  classical
  let m := Nat.find ex
  have ml : m ≤ w.l := Nat.find_min' ex (by rw [w.turn]; exact hk.2)
  have up : t < w.θ m := Nat.find_spec ex
  have pos : m ≠ 0 := by
    intro h
    rw [h] at up; exact up.not_ge hk.1
  have h : m-1 < w.l := by omega
  rw [←tx]
  exact ⟨m-1,h,(w.runs _ h).own t ⟨le_of_not_gt (Nat.find_min ex (show m-1 < m by omega)),
    by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact up.le⟩⟩

theorem blocked (hp : p ∈ D) (hq : q ∈ D) (ip : Near c v i p) (iq : ¬ Near c v i q) :
    ∃ t ∈ Icc (0:ℝ) 1, mix p q t ∈ D ∧ Near c v i (mix p q t) ∧
    ∃ k ∈ v, Near c v k (mix p q t) ∧ d q (c k) < d q (c i) := by
  have co : IsClosed {t | Near c v i (mix p q t)} := by
    simp only [Near,ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (by unfold d mix; fun_prop) (by unfold d mix; fun_prop)
  have at0 : Near c v i (mix p q 0) := by simpa [mix] using ip
  obtain ⟨t,⟨⟨lo,up⟩,it⟩,maxi⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right co).exists_isMaxOn
    ⟨0,⟨le_rfl,zero_le_one⟩,at0⟩ continuous_id.continuousOn
  change Near c v i (mix p q t) at it
  have sm : t < 1 := up.lt_of_ne (by
    intro h; subst t; apply iq; simpa [mix] using it)
  have event : ∀ᶠ u in 𝓝[>] t, ∃ k : Fin n, k ∈ v ∧
      d (mix p q u) (c k) < d (mix p q u) (c i) ∧ d q (c k) < d q (c i) := by
    filter_upwards [eventually_mem_nhdsWithin, Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_lt_nhds sm)] with u hu h1
    change t < u at hu
    have miss : ¬ Near c v i (mix p q u) := fun h => hu.not_ge (maxi ⟨⟨lo.trans hu.le,h1.le⟩,h⟩)
    unfold Near at miss
    push Not at miss
    obtain ⟨k,hk,lt⟩ := miss
    refine ⟨k,hk,lt,?_⟩
    by_contra! h
    have af := aff_dist (c k) (c i) p q u
    dsimp at af
    linarith only [lt,af,mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr (ip k hk)),
      mul_nonneg (lo.trans hu.le) (sub_nonneg.mpr h)]
  obtain ⟨k,freq⟩ := frequently_exists.mp event.frequently
  obtain ⟨u,hk,_,lt⟩ := freq.exists
  have ck : IsClosed {u | d (mix p q u) (c k) ≤ d (mix p q u) (c i)} :=
    isClosed_le (by unfold d mix; fun_prop) (by unfold d mix; fun_prop)
  have tk : d (mix p q t) (c k) ≤ d (mix p q t) (c i) :=
    ck.mem_of_frequently_of_tendsto (freq.mono fun _ h => h.2.1.le) nhdsWithin_le_nhds
  exact ⟨t,⟨lo,up⟩,mixD hp hq lo up,it,k,hk,fun l hl => tk.trans (it l hl),lt⟩

def Touch (c : Layout n) (v : Finset (Fin n)) (i j : Fin n) :=
  ∃ p ∈ D, Near c v i p ∧ Near c v j p

#print axioms blocked
end DiskCover.Plantri
