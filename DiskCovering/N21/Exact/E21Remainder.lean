import DiskCovering.N21.Exact.E21Jacobian
namespace Cover21.Newton

theorem term_error {x z : Z} (hx : x ∈ box) (hz : z ∈ box) (j k : I) :
    |x j * x k - z j * z k - mid k * (x j - z j) - mid j * (x k - z k)| ≤
    2 / 10^65 * ‖x-z‖ := by
  have h1 := mul_le_mul (hx k) (coord (x-z) j) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (hz j) (coord (x-z) k) (abs_nonneg _) (by norm_num)
  simp only [Pi.sub_apply,← abs_mul] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2]

end Cover21.Newton
