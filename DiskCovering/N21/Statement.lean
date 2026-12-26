import DiskCovering.N21.Optimal

namespace Cover21
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Closed unit disk, arbitrary placements, and the isolated optimal radius.
All distances in the predicate are squared. -/
theorem global21 :
    ∃ R : ℝ,
      262845072403584580653861950178999493509063772851358688245421/10^60 < R ∧
      R < 262845072403584580653861950178999493509063772851358688245422/10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} R :=
  ⟨candidate, interval.1, interval.2, optimum⟩

#print axioms global21
#print axioms optimum
#print axioms interval
#print axioms realized
#print axioms minimum_eq
end Cover21
