import Start21
namespace DiskCover.TwentyOne
open Finset Plantri Plantri.FixedRim Real
variable {n k : ℕ} {α t : ℝ}
-- Adapted from SpanGenerate.generate_ordered, choosing the starting
-- side before normalization so that every subpack passes the test.
theorem generate_fixed {g : Mesh n} (d : Disk g) {z : Layout n} {s : ℝ} (lt : s < t) (w : Witness g z s)
    (bound : SpanBound t α k) (size : g.b.card ≤ 2*k) (hn : g.b.card ≤ n) :
    ∃ h ∈ layer n g.b.card k, ∃ (σ : Equiv.Perm (Fin n)) (u : ℕ → Fin n)
        (θ : ℕ → ℝ) , Relabel g h σ ∧
        (∀ i, i < g.b.card → (σ (u i)).val = i) ∧ s < t ∧ Witness g z s ∧
        Arcs z s g.b.card u θ ∧ θ g.b.card = θ 0 + 2*π ∧
        ∀ A ⊆ h.f, first g.b.card A = true := by
  obtain ⟨l,hl,u₀,θ₀,c₀,l₀,i₀,e₀,a₀⟩ := w.1
  obtain ⟨tag,ht⟩ := tagExists d
  let f := fun i => tag (u₀ i) (u₀ (i+1))
  obtain ⟨r,hr,top⟩ := best_shift f (show 0 < l by omega)
  let u := fun i => u₀ ((r+i)%l)
  obtain ⟨close,inj,edges,θ,arcs,lap⟩ := roll (g:=g) (z:=z) (s:=s) hr c₀ l₀ i₀ e₀ a₀
  have card : l = g.b.card := by
    rw [← card_range l]
    apply card_bij (fun i _ => (u i,u (i+1)))
    · exact fun i h => (edges _).mpr ⟨i,mem_range.mp h,rfl⟩
    · exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
    intro x m
    obtain ⟨i,h,rfl⟩ := (edges _).mp m
    exact ⟨i,mem_range.mpr h,rfl⟩
  rw [← card] at size hn ⊢
  obtain ⟨σ,seq,b⟩ := normalize hn close inj edges
  have ok : ∀ i j, has g i j → permitted n l k (σ i) (σ j) = true := by
    intro i j h
    rw [permitted,decide_eq_true_eq]
    by_cases x : l ≤ (σ i).val
    · exact .inl x
    by_cases y : l ≤ (σ j).val
    · exact .inr (.inl y)
    refine .inr (.inr ⟨fun p => ((good d).2 j i ((b j i).mp p)).2 h,?_⟩)
    have neq : (σ i).val ≠ (σ j).val := by
      intro e
      obtain rfl := σ.injective (Fin.ext e)
      exact (good d).1 _ h
    have p : u (σ i).val = i := σ.injective (Fin.ext (seq _ (by omega)))
    have q : u (σ j).val = j := σ.injective (Fin.ext (seq _ (by omega)))
    have a : Arcs z s l u θ := arcs
    rcases lt_or_gt_of_ne neq with r|r
    · simp only [max_eq_right r.le,min_eq_left r.le]
      exact diagonal_span bound lt w a lap r (by omega) (by rw [p,q]; exact (linked h).1) size
    simp only [max_eq_left r.le,min_eq_right r.le]
    exact diagonal_span bound lt w a lap r (by omega) (by rw [p,q]; exact (linked h).2) size
  obtain ⟨h,m,e⟩ := generated d σ b ok
  refine ⟨h,m,σ,u,θ,e,seq,lt,w,arcs,lap,?_⟩
  intro A sub
  let F := fun i => σ (f ((r+i)%l))
  have best : Best l F := by
    unfold Best F
    simpa [Best] using top
  apply first_ok (by omega : 0 < l) best
  intro i hi v hv
  unfold tips at hv
  split at hv
  · rename_i i₁
    split at hv
    · rename_i i₂
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨m,p⟩ := mem_filter.mp hx
      have h₁ : σ (u i) = ⟨i,i₁⟩ := Fin.ext (seq i hi)
      have h₂ : σ (u (i+1)) = ⟨(i+1)%l,i₂⟩ := by
        by_cases small : i+1<l
        · exact Fin.ext ((seq _ small).trans (Nat.mod_eq_of_lt small).symm)
        apply Fin.ext
        change (σ (u (i+1))).val = (i+1)%l
        rw [show i+1=l by omega,show u l = u 0 from close,Nat.mod_self]
        exact seq 0 (by omega)
      rw [← h₁,← h₂] at p
      rw [← h₁,tagMap d e ht _ _ x (sub m) p]
      have step : u (i+1) = u₀ ((r+i)%l+1) := by
        unfold u
        rw [← Nat.add_assoc,← Nat.mod_add_mod]
        have q := Nat.mod_lt (r+i) (show 0<l by omega)
        by_cases t : (r+i)%l+1 < l
        · rw [Nat.mod_eq_of_lt t]
        rw [show (r+i)%l+1=l by omega,Nat.mod_self,c₀]
      rw [step]
    contradiction
  contradiction


end DiskCover.TwentyOne
