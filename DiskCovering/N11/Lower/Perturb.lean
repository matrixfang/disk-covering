import DiskCovering.N11.Lower.Minor
import DiskCovering.N11.Exact.Input
namespace DiskCover.Plantri.Grid
noncomputable section

def Close (x a : ℝ) := |x-a| ≤ 1/10^13 ∧ |a| ≤ 2
private theorem prod {x a y b w t k : ℝ} (hx : Close x a) (hy : Close y b)
    (hw : Close w t) (hk : |k| ≤ 2) :
    |10^10*w*(k+20*x*y)-10^10*t*(k+20*a*b)| ≤ 100 := by
  have bx : |x| ≤ 3 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hx.1,abs_le.mp hx.2])
  have byy : |y| ≤ 3 := (abs_le.mpr (by constructor <;> linarith [abs_le.mp hy.1,abs_le.mp hy.2]))
  have p : |k+20*x*y| ≤ 182 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<20)]
    nlinarith [mul_le_mul bx byy (abs_nonneg y) (by norm_num)]
  have h₁ := mul_le_mul hw.1 p (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul hw.2 hx.1 (abs_nonneg _) (by norm_num)) byy (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (mul_le_mul hw.2 hx.2 (abs_nonneg _) (by norm_num)) hy.1 (abs_nonneg _) (by norm_num)
  simp only [← abs_mul] at h₁ h₂ h₃
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem verifyMinor {v : P} {k w a b c x y t : ℝ} (hx : Close v.1 x) (hy : Close v.2 y)
    (hw : Close w t) (hk : |k| ≤ 2)
    (h₁ : |10^10*t*(0+20*x*y)-b| ≤ 100)
    (h₂ : a+400 ≤ 10^10*t*(k+20*x*x)) (h₃ : c+400 ≤ 10^10*t*(k+20*y*y)) :
    Minor k w v a b c := by
  have p := abs_le.mp (prod hx hy hw (k:=0) (by norm_num))
  have q := abs_le.mp (prod hx hx hw hk)
  have r := abs_le.mp (prod hy hy hw hk)
  unfold Minor
  dsimp only
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [p,q,r,abs_le.mp h₁,h₂,h₃]

theorem narrow {x a : ℝ} (h : |x-a| ≤ 1/10^14) (b : |a| ≤ 2) : Close x a :=
  ⟨h.trans (by norm_num),b⟩

theorem narrowSub {x a y b : ℝ} (h : |x-a| ≤ 1/10^14) (g : |y-b| ≤ 1/10^14)
    (u : |a-b| ≤ 2) : Close (x-y) (a-b) := by
  refine ⟨abs_le.mpr ?_,u⟩
  constructor <;> linarith [abs_le.mp h,abs_le.mp g]
end
end DiskCover.Plantri.Grid
