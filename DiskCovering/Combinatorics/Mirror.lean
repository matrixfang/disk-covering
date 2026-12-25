import DiskCovering.Reduction.Dualization

namespace DiskCover.Plantri
open Finset
variable {n : ℕ}

-- Compare fields independently so equality of reordered finsets reduces in the kernel.
instance : DecidableEq (Mesh n) := fun x y =>
  decidable_of_iff (x.v = y.v ∧ x.b = y.b ∧ x.f = y.f) (by
    cases x; cases y; simp)

def mirror (g : Mesh n) : Mesh n :=
  ⟨g.v, g.b.image Prod.swap, g.f.image fun (i,j,k) => (i,k,j)⟩

def Both (cat : Finset (Mesh n)) := cat ∪ cat.image mirror

def CompleteUpToMirror (cat : Finset (Mesh n)) :=
  ∀ g : Mesh n, Disk g → g.v = univ →
    ∃ h ∈ cat, ∃ σ, Relabel g h σ ∨ Relabel g (mirror h) σ

theorem both_iff (cat : Finset (Mesh n)) :
    Complete (Both cat) ↔ CompleteUpToMirror cat := by
  constructor
  · intro all g ok full
    obtain ⟨h,m,σ,e⟩ := all g ok full
    rcases mem_union.mp m with m|m
    · exact ⟨h,m,σ,.inl e⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp m
    exact ⟨k,hk,σ,.inr e⟩
  · intro all g ok full
    obtain ⟨h,m,σ,e|e⟩ := all g ok full
    · exact ⟨h,mem_union_left _ m,σ,e⟩
    · exact ⟨mirror h,mem_union_right _ (mem_image_of_mem _ m),σ,e⟩

def reflY (p : P) : P := (p.1,-p.2)

theorem refl_dist (p q : P) : d (reflY p) (reflY q) = d p q := by
  simp only [d,reflY]
  ring

theorem reflect_witness {g : Mesh n} {c : Layout n} {s : ℝ}
    (w : Witness (mirror g) c s) : Witness g (reflY ∘ c) s := by
  obtain ⟨⟨l,L,u,t,close,turn,inj,edges,arcs⟩,faces⟩ := w
  let v := fun i : ℕ => if i = l then u (l-1) else u (l-1-i)
  have vi (i : ℕ) (hi : i < l) : v i = u (l-1-i) := ite_eq_right (by omega)
  have rev (i : ℕ) (hi : i < l) :
      ∃ j < l, (v i,v (i+1)) = (u (j+1),u j) := by
    rw [vi i hi]
    by_cases e : i+1 = l
    · refine ⟨l-1,by omega,?_⟩
      rw [show l-1+1 = l by omega, close, show l-1-i = 0 by omega,e]
      simp [v]
    · refine ⟨l-1-(i+1),by omega,?_⟩
      rw [vi _ (by omega), show l-1-(i+1)+1 = l-1-i by omega]
  constructor
  · refine ⟨l,L,v,fun i => -t (l-i),?_,?_,?_,?_,?_⟩
    · rw [vi 0 (by omega)]
      simp [v]
    · simp only [Nat.sub_self, Nat.sub_zero]
      linarith
    · intro i hi j hj e
      rw [vi i hi,vi j hj] at e
      have := inj _ (by omega : l-1-i < l) _ (by omega : l-1-j < l) e
      omega
    · intro x
      constructor
      · intro hx
        obtain ⟨j,hj,eq⟩ := (edges x.swap).mp (mem_image_of_mem Prod.swap hx)
        have eq' : x = (u (j+1),u j) := congrArg Prod.swap eq
        by_cases e : j+1 = l
        · refine ⟨l-1,by omega,?_⟩
          rw [eq', e, close, vi _ (by omega), show l-1-(l-1) = 0 by omega,
            show l-1+1 = l by omega, show j = l-1 by omega]
          simp [v]
        · refine ⟨l-2-j,by omega,?_⟩
          rw [eq', vi _ (by omega), vi _ (by omega),
            show l-1-(l-2-j) = j+1 by omega, show l-1-(l-2-j+1) = j by omega]
      · rintro ⟨i,hi,rfl⟩
        obtain ⟨j,hj,e⟩ := rev i hi
        rw [e]
        have m := (edges _).mpr ⟨j,hj,rfl⟩
        obtain ⟨p,hp,eq⟩ := mem_image.mp m
        exact (show p = (u (j+1),u j) from congrArg Prod.swap eq) ▸ hp
    · intro i hi
      obtain ⟨ord,arc⟩ := arcs (l-1-i) (by omega)
      rw [show l-1-i+1 = l-i by omega] at ord arc
      simp only [Function.comp_apply,vi i hi,show l-(i+1) = l-1-i by omega]
      refine ⟨neg_le_neg ord,fun a ha => ?_⟩
      have m := arc (-a) ⟨le_neg.mp ha.2, neg_le.mp ha.1⟩
      rw [Real.cos_neg, Real.sin_neg] at m
      have eq := refl_dist (Real.cos a,-Real.sin a) (c (u (l-1-i)))
      rw [show reflY (Real.cos a,-Real.sin a) = (Real.cos a,Real.sin a) by simp [reflY]] at eq
      exact eq.le.trans m
  · rintro ⟨i,j,k⟩ h
    obtain ⟨p,hp,a,b,d'⟩ := faces (i,k,j) (mem_image_of_mem (fun (i,j,k) => (i,k,j)) h)
    refine ⟨reflY p,?_,?_,?_,?_⟩
    · simpa [D,sq,reflY] using hp
    all_goals simp only [Function.comp_apply,refl_dist]; assumption

theorem unoriented_target {cat : Finset (Mesh n)} (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (le : t ≤ 1) (all : CompleteUpToMirror cat)
    (better : Improvement n t) :
    ∃ g ∈ cat, ∃ (z : Layout n) (s : ℝ), s < t ∧ Witness g z s := by
  obtain ⟨g,m,z,s,lt,w⟩ := catalogue_target n hn t ht le _ ((both_iff cat).mpr all) better
  rcases mem_union.mp m with m|m
  · exact ⟨g,m,z,s,lt,w⟩
  obtain ⟨h,hh,rfl⟩ := mem_image.mp m
  exact ⟨h,hh,_,s,lt,reflect_witness w⟩

#print axioms both_iff
#print axioms reflect_witness
#print axioms unoriented_target
end DiskCover.Plantri
