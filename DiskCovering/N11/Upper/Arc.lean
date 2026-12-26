import DiskCovering.N11.Upper.Contacts
import DiskCovering.N11.Lower.Aligned
namespace DiskCover.Plantri.Grid
open Real Cover11
noncomputable section
set_option maxHeartbeats 1600000

theorem close_angle11 {p : P} {a : ℝ} (one : sq p = 1)
    (close : d p (pt a) ≤ 1/1000000) :
    ∃ t, pt t = p ∧ |t-a| ≤ 100000*unit := by
  let u := cos a*p.1+sin a*p.2
  let v := cos a*p.2-sin a*p.1
  have sum : u^2+v^2=1 := by
    unfold u v
    unfold sq at one
    linear_combination (p.1^2+p.2^2)*cos_sq_add_sin_sq a + one
  have hu : 9999/10000 ≤ u := by
    unfold d pt at close; dsimp at close
    unfold sq at one
    unfold u
    linarith [cos_sq_add_sin_sq a]
  have eq := cos_arccos (show -1 ≤ u by linarith) (show u ≤ 1 by nlinarith [sq_nonneg v])
  have small : arccos u ≤ 100000*unit := by
    by_contra! h
    have m := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 100000*unit by unfold unit; positivity)
      (arccos_le_pi u) h
    have b := cosUpper 100000 (by decide) 9990 (by decide +kernel)
    norm_num at b
    linarith
  have sv : sin (arccos u)^2 = v^2 := by linarith [sin_sq_add_cos_sq (arccos u),congrArg (· ^ 2) eq]
  have ang : ∃ b, cos b=u ∧ sin b=v ∧ |b| ≤ 100000*unit := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sv with h|h
    · exact ⟨_,eq,h,by rwa [abs_of_nonneg (arccos_nonneg _)]⟩
    exact ⟨-arccos u,by rwa [cos_neg],by rw [sin_neg,h,neg_neg],by rwa [abs_neg,abs_of_nonneg (arccos_nonneg _)]⟩
  obtain ⟨b,h,k,l⟩ := ang
  refine ⟨a+b,?_,by simpa using l⟩
  ext <;> simp only [pt,cos_add,sin_add,h,k,u,v]
  · linear_combination p.1 * cos_sq_add_sin_sq a
  · linear_combination p.2 * cos_sq_add_sin_sq a

theorem arc_inside11 {a b s : ℝ} {c : P} (len : b-a < π) (cap : s ≤ 1)
    (ha : d (pt a) c ≤ s) (hb : d (pt b) c ≤ s) :
    ∀ t ∈ Set.Icc a b, d (pt t) c ≤ s := by
  intro t ht
  have draw (x : ℝ) : d (pt x) c = 1+sq c-2*(c.1*cos x+c.2*sin x) := by
    simp only [pt,d,sq]
    linarith [cos_sq_add_sin_sq x]
  rw [draw] at ha hb ⊢
  have h := Force.sector c.1 c.2 ((1+sq c-s)/2) ht.1 ht.2 len
    (by have : 0 ≤ sq c := by unfold sq; positivity
        linarith) (by linarith) (by linarith)
  simp only [pt] at h
  linarith
end
end DiskCover.Plantri.Grid
