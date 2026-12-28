import DiskCovering.N22.Classification.Single14

namespace DiskCover.TwentyTwo.Polar.Center
open Real
noncomputable section
set_option maxHeartbeats 1200000

def Offer (u g l : ℝ) :=
  (0 ≤ l ∧ 3*g ≤ 3970000*U+5*l) ∧
  ∃ d w t v x y, Hit R d w ∧ 2.94863 ≤ d ∧ w ≤ π ∧ l = M-w ∧ d-1 ≤ t ∧
    0 ≤ v ∧ x ≤ π ∧ y ≤ π ∧ Hit t u x ∧ Hit t v y ∧ g ≤ x+y

def Price (u : ℝ) (a b : ℝ) :=
  ∀ g l, Offer u g l → 3*g ≤ a*U+5*l ∧ g ≤ b*U+5*l

theorem closer {t u l x : ℝ} (hit : Hit t u x) (lo : l ≤ t) (a : 0 ≤ u)
    (b : u ≤ l) : Hit l u x := by
  have h := mul_le_mul_of_nonneg_left (cos_le_one x) a
  unfold Hit at *
  linarith only [hit,mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ t+l-2*u*cos x by linarith)]

theorem costTail {u : ℝ} (_hu : 1.76 ≤ u) :
    Price u 3970000 1324000 := by
  intro g l h
  exact ⟨h.1.2,by linarith only [h.1,up]⟩
end
end DiskCover.TwentyTwo.Polar.Center
