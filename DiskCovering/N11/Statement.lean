import DiskCovering.N11.Optimal
open DiskCover.Plantri.FixedRim.Eleven
set_option maxRecDepth 16000

theorem global11 :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388:ℝ)/10^60 < R ∧
      R < 379983853119838689722261606136093214308718956152215317016389/10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R := by
  refine ⟨radius11,?_,?_,optimum⟩
  all_goals have h := radius_interval; norm_num [digits] at h ⊢; linarith only [h]
#print axioms global11
