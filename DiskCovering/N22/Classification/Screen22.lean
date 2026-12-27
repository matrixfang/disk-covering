import DiskCovering.N22.Classification.Orbit22
import DiskCovering.N22.Upper.Exact22
import DiskCovering.N22.Classification.Tables.BatchProj13_000
import DiskCovering.N22.Classification.Tables.BatchProj14_003
import DiskCovering.N22.Classification.Tables.BatchProj15_007

namespace DiskCover.TwentyTwo
open Plantri Plantri.FixedRim TwentyOne Real Project22B13
noncomputable def book (l : ℕ) : List Pattern := match l with
  | 13 => Project22B13.Core13Part0.patterns ++ Project22B13.Core13Part1.patterns ++ Project22B13.Core13Part2.patterns ++ Project22B13.Core13Part3.patterns ++ Project22B13.Deep13Part0.patterns ++ Project22B13.Deep13Part1.patterns ++ Project22B13.End13Part0.patterns ++ Project22B13.Rim13Part0.patterns
  | 14 => Project22B14.Rim14Part0.patterns
  | 15 => Project22B15.Rim15Part0.patterns ++ Project22B15.Rim15Part1.patterns ++ Project22B15.Rim15Part2.patterns ++ Project22B15.Rim15Part3.patterns ++ Project22B15.Rim15Part4.patterns ++ Project22B15.Rim15Part5.patterns ++ Project22B15.Rim15Part6.patterns ++ Project22B15.Rim15Part7.patterns
  | _ => []

theorem book_ok (l : ℕ) : ∀ F ∈ book l, forbids l F := by
  unfold book
  split
  · intro F m
    simp only [List.mem_append] at m
    rcases m with ((((((m|m)|m)|m)|m)|m)|m)|m
    · exact Project22B13.excludeAll Project22B13.Core13Part0.verified F m
    · exact Project22B13.excludeAll Project22B13.Core13Part1.verified F m
    · exact Project22B13.excludeAll Project22B13.Core13Part2.verified F m
    · exact Project22B13.excludeAll Project22B13.Core13Part3.verified F m
    · exact Project22B13.excludeAll Project22B13.Deep13Part0.verified F m
    · exact Project22B13.excludeAll Project22B13.Deep13Part1.verified F m
    · exact Project22B13.excludeAll Project22B13.End13Part0.verified F m
    · exact Project22B13.excludeAll Project22B13.Rim13Part0.verified F m
  · intro F m
    · exact Project22B14.excludeAll Project22B14.Rim14Part0.verified F m
  · intro F m
    simp only [List.mem_append] at m
    rcases m with ((((((m|m)|m)|m)|m)|m)|m)|m
    · exact Project22B15.excludeAll Project22B15.Rim15Part0.verified F m
    · exact Project22B15.excludeAll Project22B15.Rim15Part1.verified F m
    · exact Project22B15.excludeAll Project22B15.Rim15Part2.verified F m
    · exact Project22B15.excludeAll Project22B15.Rim15Part3.verified F m
    · exact Project22B15.excludeAll Project22B15.Rim15Part4.verified F m
    · exact Project22B15.excludeAll Project22B15.Rim15Part5.verified F m
    · exact Project22B15.excludeAll Project22B15.Rim15Part6.verified F m
    · exact Project22B15.excludeAll Project22B15.Rim15Part7.verified F m
  · simp

def avoids (l : ℕ) (g : Mesh 22) (u : ℕ → Fin 22) :=
  ∀ F ∈ book l, ∀ j < l, ∀ rev : Bool, ∀ f : ℕ → Fin 22,
    (∀ i < l, f i = u (index22 l j rev i)) → ¬ Occurs g f F

def survivor (l : ℕ) (t : ℝ) : Prop :=
  ∃ h ∈ layer 22 l 10, ∃ (z : Layout 22) (s : ℝ) (u : ℕ → Fin 22) (θ : ℕ → ℝ),
    s < t ∧ Witness h z s ∧ Arcs z s l u θ ∧ θ l = θ 0 + 2*π ∧
    avoids l h u ∧ (∃ v, d (0,0) (z v) ≤ s) ∧
    (∀ i < l, (u i).val = i) ∧ (∀ A ⊆ h.f, TwentyOne.first l A = true) ∧
    (∀ i j, i < j → j < l → edge h (u i) (u j) →
      min (j-i) (l-(j-i)) + 12 ≤ l) ∧
    (∀ i j, i < j → j < l → ∀ v, edge h (u i) v → edge h v (u j) →
      min (j-i) (l-(j-i)) + 10 ≤ l)

theorem screened {t : ℝ} (le : t ≤ cutoff) (imp : Improvement 22 t) :
    survivor 13 t ∨ survivor 14 t ∨ survivor 15 t := by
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
  have under := small.trans_le le
  have origin : ∃ v, DiskCover.d (0,0) ((y ∘ σ.symm) v) ≤ r := by
    obtain ⟨v,hv⟩ := witness_covers d f (0,0) (by norm_num [D,sq])
    exact ⟨σ v,by simpa using hv⟩
  have ok : survivor g.b.card t := by
    refine ⟨h,m,_,_,_,_,small,wh,a,lap,?_,origin,seq,rot,?_,?_⟩
    · intro F m j hj rev v same
      exact orbit (book_ok _ F m) under wh a lap hj rev v same
    · intro i j ij jl e
      exact diagonal_span sub small wh a lap ij jl e (by omega)
    · intro i j ij jl v e q
      have rl : r < limit := small.trans_le (le.trans (by norm_num [cutoff,limit]))
      exact shared rl wh a lap ij jl e q b.2
  rcases (show g.b.card = 13 ∨ g.b.card = 14 ∨ g.b.card = 15 by omega) with e|e|e
  · exact .inl (e ▸ ok)
  · exact .inr (.inl (e ▸ ok))
  · exact .inr (.inr (e ▸ ok))


theorem finishScreened (a : ¬ survivor 13 (candidate^2))
    (b : ¬ survivor 14 (candidate^2)) (c : ¬ survivor 15 (candidate^2)) :
    IsLeast radii candidate := by
  refine ⟨exactMem,?_⟩
  rintro u ⟨hu,z,h⟩
  by_contra! lt
  have e : u^2 < candidate^2 := by nlinarith
  exact (screened candidateCut ⟨z,u^2,e,h⟩).elim a (fun q => q.elim b c)
end DiskCover.TwentyTwo
