import DiskCovering.Geometry.WheelGeo
open Real Set DiskCover
noncomputable section
namespace Disk8.Wheel
def A (i : J) : I := ⟨i.val, by omega⟩
def m (i : J) : ℝ := 209*i.val + 73
structure Order (c : Layout 8) (s t : ℝ) (σ : Equiv.Perm I) : Prop where
  cov : Covers c s
  small : s ≤ B
  inner : d (0,0) (c (σ 7)) ≤ s
  left : ∀ i, hit c s (σ (A i)) (t+m i-72)
  right : ∀ i, hit c s (σ (A i)) (t+m i+73)

theorem labels (i : I) : i = 7 ∨ ∃ j, i = A j := by
  by_cases h : i.val < 7
  · exact .inr ⟨⟨i.val,h⟩,rfl⟩
  · left; apply Fin.ext; change i.val = 7; omega

variable {c : Layout 8} {s t : ℝ} {σ : Equiv.Perm I}

set_option maxHeartbeats 600000
theorem pick (cov : Covers c s) (hs : s ≤ B) :
    ∃ t σ, Order c s t σ := by
  obtain ⟨e,o,t,ho,he,stop⟩ := endpoint cov hs
  have ex (x : ℝ) : ∃ i, hit c s i x := cov _ (by simp [D,unit])
  choose g hg using ex
  let r : I → I := fun i => if i = 7 then o else if i = 6 then e else g (t+(209*i.val+73)-72)
  have ro : r 7 = o := by simp [r]
  have re : r (A 6) = e := rfl
  have bound (i : J) (h : i.val < 6) : (i.val:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
  have l (i : J) (h : i.val < 6) : hit c s (r (A i)) (t+m i-72) := by
    have ne : A i ≠ 7 := by intro eq; have := congrArg Fin.val eq; simp [A] at this; omega
    have nf : A i ≠ 6 := by intro eq; have := congrArg Fin.val eq; simp [A] at this; omega
    unfold r; rw [ite_eq_right ne,ite_eq_right nf]
    exact hg (t+m i-72)
  have no (i : J) (h : i.val < 6) : r (A i) ≠ e := by
    intro eq
    have p := l i h
    rw [eq] at p
    exact stop (m i-72) (by unfold m; linarith [Nat.cast_nonneg (α:=ℝ) i.val]) (by unfold m; linarith [bound i h])
      (by rw [←add_sub_assoc];exact p)
  have diff (i j : J) (k : i < j) : r (A i) ≠ r (A j) := by
    have hi : i.val < 6 := by have := j.isLt; change i.val < j.val at k; omega
    by_cases w : j.val < 6
    · intro eq
      have p := l i hi
      rw [eq] at p
      have d : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from k)
      exact notBoth hs p (l j w) (by unfold m; linarith)
        (by unfold m; linarith [bound j w,Nat.cast_nonneg (α:=ℝ) i.val])
    · rw [show j = 6 by apply Fin.ext; change j.val = 6; omega,re]
      exact no i hi
  have out (i : J) : r (A i) ≠ r 7 := by
    rw [ro]
    intro eq
    by_cases w : i.val < 6
    · exact noOrigin hs ho _ (eq ▸ l i w)
    · rw [show i = 6 by apply Fin.ext; change i.val = 6; omega,re] at eq
      exact noOrigin hs ho _ (eq ▸ he)
  have inj : Function.Injective r := by
    intro i j eq
    rcases labels i with rfl|⟨u,rfl⟩ <;> rcases labels j with rfl|⟨v,rfl⟩
    · rfl
    · exact (out _ eq.symm).elim
    · exact (out _ eq).elim
    · rcases lt_trichotomy u v with h|h|h
      · exact (diff _ _ h eq).elim
      · rw [h]
      · exact (diff _ _ h eq.symm).elim
  let σ := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  have any (x : ℝ) : ∃ j, hit c s (r (A j)) x := by
    obtain ⟨i,hi⟩ := σ.surjective (g x)
    change r i = g x at hi
    have p := hg x
    rw [←hi] at p
    rcases labels i with rfl|⟨j,rfl⟩
    · rw [ro] at p
      exact (noOrigin hs ho x p).elim
    · exact ⟨j,p⟩
  have rt (i : J) : hit c s (r (A i)) (t+m i+73) := by
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      by_cases w : i.val < 6
      · obtain ⟨j,p⟩ := any (t+m i+73)
        by_cases v : j.val < 6
        · rcases lt_trichotomy i j with k|k|k
          · have d : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from k)
            exact (notBoth hs p (ih j k) (by unfold m;linarith)
              (by unfold m;linarith [bound j v,Nat.cast_nonneg (α:=ℝ) i.val])).elim
          · subst j; exact p
          · have d : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from k)
            exact (notBoth hs (l j v) p (by unfold m;linarith)
              (by unfold m;linarith [bound i w,Nat.cast_nonneg (α:=ℝ) j.val])).elim
        · rw [show j = 6 by apply Fin.ext; change j.val = 6; omega,re] at p
          exact (stop (m i+73) (by unfold m; positivity) (by unfold m;linarith [bound i w])
            (by rwa [←add_assoc])).elim
      · rw [show i = 6 by apply Fin.ext; change i.val = 6; omega,re]
        rw [show t+m 6+73=t+1400 by norm_num [m]; ring]; exact he
  refine ⟨t,σ,cov,hs,show d (0,0) (c (r 7)) ≤ s from by rw [ro]; exact ho,?_,rt⟩
  intro i
  by_cases w : i.val < 6
  · exact l i w
  rw [show i = 6 by apply Fin.ext; change i.val = 6; omega]
  obtain ⟨j,p⟩ := any (t+m 6-72)
  by_cases v : j.val < 6
  · by_cases k : j.val = 0
    · exact (notBoth hs (rt j) p (by norm_num [m,k]; linarith) (by norm_num [m,k]; linarith)).elim
    have d : (1:ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val by omega)
    exact (notBoth hs (l j v) p (by norm_num [m]; linarith [bound j v])
      (by norm_num [m];linarith)).elim
  · rw [show j = 6 by apply Fin.ext; change j.val = 6; omega] at p
    exact p
