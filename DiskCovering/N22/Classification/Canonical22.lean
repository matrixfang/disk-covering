import DiskCovering.N22.Classification.Reduce22
import DiskCovering.N21.Classification.Start21

namespace DiskCover.TwentyTwo
open TwentyOne Plantri Plantri.FixedRim Finset Real
noncomputable section

-- Labels 0,...,l-1 follow the boundary. Every partial face set passes
-- the rotation test, so this test can be applied before completing a mesh.
def retained (l : ℕ) (t : ℝ) : Prop :=
  ∃ h ∈ layer 22 l 10, ∃ (z : Layout 22) (s : ℝ) (u : ℕ → Fin 22) (θ : ℕ → ℝ),
    s < t ∧ Witness h z s ∧ Arcs z s l u θ ∧ θ l = θ 0 + 2*π ∧
    (∀ i < l, (u i).val = i) ∧ (∀ A ⊆ h.f, TwentyOne.first l A = true) ∧
    (∀ i j, i < j → j < l → edge h (u i) (u j) →
      min (j-i) (l-(j-i)) + 12 ≤ l) ∧
    (∀ i j, i < j → j < l → ∀ v, edge h (u i) v → edge h v (u j) →
      min (j-i) (l-(j-i)) + 10 ≤ l)

theorem canonical {t : ℝ} (le : t ≤ cutoff) (imp : Improvement 22 t) :
    retained 13 t ∨ retained 14 t ∨ retained 15 t := by
  obtain ⟨c,s,lt,cov⟩ := imp
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [cutoff])))
  have b := range22 d w (lt.trans_le le)
  have sub : SpanBound t arc22 10 :=
    ⟨span22.pos,by linarith [span22.arc],span22.cap,by linarith [span22.gap]⟩
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,rot⟩ :=
    generate_best d ⟨z,s,lt,w⟩ sub (by omega) (by omega)
  have a : Arcs (y ∘ σ.symm) r g.b.card (σ ∘ u) θ := by
    simpa [Arcs] using arcs
  have wh := transfer iso f
  have ok : retained g.b.card t := by
    refine ⟨h,m,_,_,_,_,small,wh,a,lap,seq,rot,?_,?_⟩
    · intro i j ij jl e
      exact diagonal_span sub small wh a lap ij jl e (by omega)
    · intro i j ij jl v e q
      have rl : r < limit := small.trans_le (le.trans (by norm_num [cutoff,limit]))
      exact shared rl wh a lap ij jl e q b.2
  rcases (show g.b.card = 13 ∨ g.b.card = 14 ∨ g.b.card = 15 by omega) with e|e|e
  · exact .inl (e ▸ ok)
  · exact .inr (.inl (e ▸ ok))
  · exact .inr (.inr (e ▸ ok))

end
end DiskCover.TwentyTwo
