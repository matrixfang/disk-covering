import DiskCovering.N21.Classification.RotateSix
import DiskCovering.N21.Classification.Tables.Block4458
import DiskCovering.N21.Classification.Tables.Block4700
import DiskCovering.N21.Classification.Tables.Block4800
import DiskCovering.N21.Classification.Tables.Block4900
import DiskCovering.N21.Classification.Tables.Block5000
import DiskCovering.N21.Classification.Tables.Block5050
import DiskCovering.N21.Classification.Tables.Block5100
import DiskCovering.N21.Classification.Tables.Block5150
import DiskCovering.N21.Classification.Tables.Block5200
import DiskCovering.N21.Classification.Tables.Block5225
import DiskCovering.N21.Classification.Tables.Block5250
import DiskCovering.N21.Classification.Tables.Block5275
import DiskCovering.N21.Classification.Tables.Block5300
import DiskCovering.N21.Classification.Tables.Block5325
import DiskCovering.N21.Classification.Tables.Block5350
import DiskCovering.N21.Classification.Tables.Block5400
import DiskCovering.N21.Classification.Tables.Block5450
import DiskCovering.N21.Classification.Tables.Block5500

namespace DiskCover.Probe
set_option maxHeartbeats 4000000
theorem eliminate (a : ℝ) (y : Layout 5) (first : 44580000 ≤ a) (last : a ≤ 55420000)
    (cov : ∀ l h : ℤ, l ≤ a → a ≤ h → Cover l h y) : False := by
  by_cases h0 : a ≤ 47000000
  · obtain ⟨z,c,f⟩ := order (cov 44580000 47000000 (by norm_num; linarith) (by norm_num; exact h0)) (by decide +kernel)
    exact block44580000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h1 : a ≤ 48000000
  · obtain ⟨z,c,f⟩ := order (cov 47000000 48000000 (by norm_num; linarith) (by norm_num; exact h1)) (by decide +kernel)
    exact block47000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h2 : a ≤ 49000000
  · obtain ⟨z,c,f⟩ := order (cov 48000000 49000000 (by norm_num; linarith) (by norm_num; exact h2)) (by decide +kernel)
    exact block48000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h3 : a ≤ 50000000
  · obtain ⟨z,c,f⟩ := order (cov 49000000 50000000 (by norm_num; linarith) (by norm_num; exact h3)) (by decide +kernel)
    exact block49000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h4 : a ≤ 50500000
  · obtain ⟨z,c,f⟩ := order (cov 50000000 50500000 (by norm_num; linarith) (by norm_num; exact h4)) (by decide +kernel)
    exact block50000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h5 : a ≤ 51000000
  · obtain ⟨z,c,f⟩ := order (cov 50500000 51000000 (by norm_num; linarith) (by norm_num; exact h5)) (by decide +kernel)
    exact block50500000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h6 : a ≤ 51500000
  · obtain ⟨z,c,f⟩ := order (cov 51000000 51500000 (by norm_num; linarith) (by norm_num; exact h6)) (by decide +kernel)
    exact block51000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h7 : a ≤ 52000000
  · obtain ⟨z,c,f⟩ := order (cov 51500000 52000000 (by norm_num; linarith) (by norm_num; exact h7)) (by decide +kernel)
    exact block51500000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h8 : a ≤ 52250000
  · obtain ⟨z,c,f⟩ := order (cov 52000000 52250000 (by norm_num; linarith) (by norm_num; exact h8)) (by decide +kernel)
    exact block52000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h9 : a ≤ 52500000
  · obtain ⟨z,c,f⟩ := order (cov 52250000 52500000 (by norm_num; linarith) (by norm_num; exact h9)) (by decide +kernel)
    exact block52250000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h10 : a ≤ 52750000
  · obtain ⟨z,c,f⟩ := order (cov 52500000 52750000 (by norm_num; linarith) (by norm_num; exact h10)) (by decide +kernel)
    exact block52500000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h11 : a ≤ 53000000
  · obtain ⟨z,c,f⟩ := order (cov 52750000 53000000 (by norm_num; linarith) (by norm_num; exact h11)) (by decide +kernel)
    exact block52750000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h12 : a ≤ 53250000
  · obtain ⟨z,c,f⟩ := order (cov 53000000 53250000 (by norm_num; linarith) (by norm_num; exact h12)) (by decide +kernel)
    exact block53000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h13 : a ≤ 53500000
  · obtain ⟨z,c,f⟩ := order (cov 53250000 53500000 (by norm_num; linarith) (by norm_num; exact h13)) (by decide +kernel)
    exact block53250000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h14 : a ≤ 54000000
  · obtain ⟨z,c,f⟩ := order (cov 53500000 54000000 (by norm_num; linarith) (by norm_num; exact h14)) (by decide +kernel)
    exact block53500000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h15 : a ≤ 54500000
  · obtain ⟨z,c,f⟩ := order (cov 54000000 54500000 (by norm_num; linarith) (by norm_num; exact h15)) (by decide +kernel)
    exact block54000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h16 : a ≤ 55000000
  · obtain ⟨z,c,f⟩ := order (cov 54500000 55000000 (by norm_num; linarith) (by norm_num; exact h16)) (by decide +kernel)
    exact block54500000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  by_cases h17 : a ≤ 55420000
  · obtain ⟨z,c,f⟩ := order (cov 55000000 55420000 (by norm_num; linarith) (by norm_num; exact h17)) (by decide +kernel)
    exact block55000000 z c (f 0) (f 1) (f 2) (f 3) (f 4)
  exact h17 last
#print axioms eliminate
end DiskCover.Probe
