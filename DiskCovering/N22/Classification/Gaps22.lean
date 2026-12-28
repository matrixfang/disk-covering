import DiskCovering.N22.Classification.Polar22

namespace DiskCover.TwentyTwo.Polar
open Real Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- Intervals covering the open interval have enough total length, even when
the centers are repeated. Pick a point in the putative deficit and erase
its covering interval. -/
theorem intervals {ι : Type} [DecidableEq ι] (s : Finset ι) (p r : ι → ℝ)
    (pos : ∀ j ∈ s, 0 ≤ r j) (a b : ℝ)
    (cov : ∀ x, a < x → x < b → ∃ j ∈ s, |x-p j| ≤ r j) :
    b-a ≤ 2 * ∑ j ∈ s, r j := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_contra! bad
    have non := sum_nonneg pos
    let x := (a+b-2*∑ j ∈ s, r j)/2
    have ax : a < x := by unfold x; linarith
    obtain ⟨j,m,h⟩ := cov x ax (by unfold x; linarith)
    have k := ih _ (erase_ssubset m) (fun i hi => pos i (mem_of_mem_erase hi)) (x+2*r j) (by
      intro y l u
      obtain ⟨i,mi,ci⟩ := cov y (by linarith [pos j m]) u
      refine ⟨i,mem_erase.mpr ⟨?_,mi⟩,ci⟩
      rintro rfl
      linarith [abs_le.mp h,abs_le.mp ci])
    unfold x at k
    linarith [sum_erase_add s r m]

/-- A cyclic list of inner directions cut at its least direction. -/
structure Sweep (s : Finset (Fin 22)) (φ : Fin 22 → ℝ) where
  a : ℕ → ℝ
  lap : a 6 = a 0 + 2*π
  mono : ∀ i j, i ≤ j → j ≤ 6 → a i ≤ a j
  all : ∀ i, a 0 ≤ φ i ∧ φ i ≤ a 6
  empty : ∀ k < 6, ∀ i ∈ s, φ i ≤ a k ∨ a (k+1) ≤ φ i

theorem sweepExists (s : Finset (Fin 22)) (card : s.card = 6) (φ : Fin 22 → ℝ)
    (base : ℝ) (all : ∀ i, base ≤ φ i ∧ φ i < base + 2*π)
    (first : ∃ i ∈ s, φ i = base) : Nonempty (Sweep s φ) := by
  let e := (equivFinOfCardEq card).symm
  let f : Fin 6 → ℝ := fun i => φ (e i)
  let v := f ∘ Tuple.sort f
  have mon : Monotone v := Tuple.monotone_sort f
  have get (i) (hi : i ∈ s) : ∃ j, v j = φ i := by
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (Tuple.sort f).surjective k
    exact ⟨j,by simp [v,f,hj,hk]⟩
  have rangeV (j) : base ≤ v j ∧ v j < base + 2*π := all _
  have zero : v 0 = base := by
    obtain ⟨i,hi,eq⟩ := first
    obtain ⟨j,hj⟩ := get i hi
    exact le_antisymm ((mon (Fin.zero_le j)).trans_eq (hj.trans eq)) (rangeV 0).1
  let a (i : ℕ) := if hi : i < 6 then v ⟨i,hi⟩ else base+2*π
  have z : a 0 = base := zero
  have last : a 6 = base+2*π := by simp [a]
  have mono (i j : ℕ) (h : i ≤ j) (_ : j ≤ 6) : a i ≤ a j := by
    unfold a
    split
    · split
      · exact mon h
      · exact (rangeV _).2.le
    · split
      · omega
      · exact le_rfl
  refine ⟨a,by rw [z,last],mono,fun i => by rw [z,last]; exact ⟨(all i).1,(all i).2.le⟩,?_⟩
  intro k hk i hi
  obtain ⟨j,hj⟩ := get i hi
  rw [← hj,show v j = a j.val by simp [a]]
  rcases le_or_gt j.val k with m|m
  · exact .inl (mono _ _ m (by omega))
  · exact .inr (mono _ _ m (by omega))

/-- Directions outside the open gap cannot approach an interior direction
more closely by wrapping around the cut. -/
theorem outside {a b x φ r : ℝ} (l : a+r ≤ x) (u : x ≤ b-r)
    (lo : b-2*π ≤ φ) (hi : φ ≤ a+2*π) (p : 0 ≤ r)
    (out : φ ≤ a ∨ b ≤ φ) : cos (x-φ) ≤ cos r := by
  apply farCos p
  · rcases out with t|t
    · linarith [le_abs_self (x-φ)]
    · linarith [neg_le_abs (x-φ)]
  rw [abs_le]; constructor <;> linarith

theorem tight {x φ a b : ℝ} (l : a+π/8 ≤ x) (u : x ≤ b-π/8)
    (lo : b-2*π ≤ φ) (hi : φ ≤ a+2*π)
    (c : cos (π/8) < cos (x-φ)) : a < φ ∧ φ < b ∧ |x-φ| < π/8 := by
  have inside : ¬(φ ≤ a ∨ b ≤ φ) := fun h =>
    c.not_ge (outside l u lo hi (by positivity) h)
  push Not at inside
  refine ⟨inside.1,inside.2,?_⟩
  by_contra! no
  exact c.not_ge (farCos (by positivity) no (by rw [abs_le]; constructor <;> linarith))

theorem outerClose {t d x : ℝ} (ht : 0 ≤ t) (hd : 2.948 ≤ d)
    (h : Hit t d x) : cos (π/8) < cos x := by
  by_contra! no
  have b := cosBound 625000 924000000 (by decide +kernel)
  rw [show π/8 = (625000:ℤ)*U by norm_num; linarith [cycle]] at no
  have g : Hit d t x := by unfold Hit at *; linarith only [h]
  have z := tangent (by linarith) ht g (no.trans b)
  norm_num at z
  nlinarith

theorem centerClose {t d x : ℝ} (ht : 1.948 ≤ t) (hd : 0 ≤ d) (small : d ≤ 1)
    (h : Hit t d x) : cos (π/8) < cos x := by
  by_contra! no
  have b := cosBound 625000 924000000 (by decide +kernel)
  rw [show π/8 = (625000:ℤ)*U by norm_num; linarith [cycle]] at no
  have e := no.trans b
  norm_num at e
  unfold Hit at h
  have v := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*t*d by have : 0 ≤ t := by linarith
                                                           positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 2*t*0.924-1-d by linarith)]

end
end DiskCover.TwentyTwo.Polar
