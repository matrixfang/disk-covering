import DiskCovering.Reduction.PrunedSafe

namespace DiskCover.Plantri
open Finset Real
variable {n m : ℕ} {g h : Mesh n} {t α : ℝ}

-- Even if every remaining site becomes a boundary vertex, the final
-- boundary cannot have more than this many edges.
def rimCapacity (g : Mesh n) := g.b.card + (n - g.v.card)

theorem rimCapacity_step {r : Row n} (d : Disk r.mesh) (m : h ∈ r.children) :
    rimCapacity h ≤ rimCapacity r.mesh := by
  have decrease := (child_progress d m).2
  have size : h.v.card ≤ r.mesh.v.card + 1 := by
    simp only [Row.children,List.mem_append] at m
    rcases m with (m|m)|m
    · obtain ⟨⟨i,j⟩,_,u⟩ := List.mem_flatMap.mp m
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp u
      exact card_insert_le _ _
    · obtain ⟨⟨i,j⟩,_,u⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨l,k⟩,_,v⟩ := List.mem_filterMap.mp u
      split at v
      · cases v
        exact Nat.le_succ _
      · contradiction
    · obtain ⟨⟨i,j,k⟩,_,u⟩ := List.mem_flatMap.mp m
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp u
      exact card_insert_le _ _
  unfold budget at decrease
  unfold rimCapacity
  omega

theorem Shift.rimCapacity_le {σ} (p : Shift g h σ) : rimCapacity g ≤ rimCapacity h := by
  have b : g.b.card ≤ h.b.card := by
    apply card_le_card_of_injOn (fun x => (σ x.1,σ x.2))
    · exact fun x u => (p.2.1 _ _).mpr u
    · exact fun _ _ _ _ e => Prod.ext (σ.injective (congrArg Prod.fst e))
        (σ.injective (congrArg Prod.snd e))
  have v : h.v.card ≤ g.v.card := by
    apply card_le_card_of_injOn σ.symm
    · intro i hi
      exact (p.1 _).mp (by simpa using hi)
    · exact σ.symm.injective.injOn
  unfold rimCapacity
  omega

theorem chord_length (a α : ℝ) :
    d (pt a) (pt (a+α)) = 2 - 2 * cos α := by
  have c := cos_sub (a+α) a
  rw [add_sub_cancel_left] at c
  simp only [d,pt]
  nlinarith only [c,cos_sq_add_sin_sq a,cos_sq_add_sin_sq (a+α)]

theorem diameter_sq {p q z : P} {s : ℝ} (u : d p z ≤ s) (v : d q z ≤ s) :
    d p q ≤ 4*s := by
  unfold d at *
  nlinarith only [u,v,sq_nonneg (p.1+q.1-2*z.1),sq_nonneg (p.2+q.2-2*z.2)]

-- A closed responsible arc cannot contain a chord of length ≥ 2√t.
theorem rim_required (angle : 0 < α) (total : (m : ℝ)*α ≤ 2*π)
    (chord : 4*t ≤ 2 - 2*cos α) (w : FeasibleBelow t g) : m < g.b.card := by
  obtain ⟨z,s,lt,⟨l,hl,u,θ,_,turn,inj,edges,arcs⟩,_⟩ := w
  have span (i : ℕ) (hi : i < l) : θ (i+1) < θ i + α := by
    obtain ⟨ord,cover⟩ := arcs i hi
    by_contra! no
    have bound : d (pt (θ i)) (pt (θ i+α)) ≤ 4*s :=
      diameter_sq (cover _ ⟨le_rfl,ord⟩) (cover _ ⟨by linarith,no⟩)
    rw [chord_length] at bound
    linarith
  have sum (i : ℕ) (pos : 0 < i) (hi : i ≤ l) : θ i < θ 0 + i*α := by
    induction i with
    | zero => omega
    | succ i ih =>
      have one := span i hi
      rw [Nat.cast_succ,add_mul,one_mul]
      by_cases e : i = 0
      · subst i
        simpa using one
      linarith [ih (by omega) (by omega)]
  have big : m < l := by
    by_contra! small
    have le : (l : ℝ) ≤ m := by exact_mod_cast small
    linarith [sum l (by omega) le_rfl,mul_le_mul_of_nonneg_right le angle.le]
  apply lt_of_lt_of_le big
  conv_lhs => rw [← card_range l]
  apply card_le_card_of_injOn (fun i => (u i,u (i+1)))
  · exact fun i hi => (edges _).mpr ⟨i,mem_range.mp hi,rfl⟩
  · exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)

theorem dead_rim (angle : 0 < α) (total : (m : ℝ)*α ≤ 2*π)
    (chord : 4*t ≤ 2 - 2*cos α) (small : rimCapacity h ≤ m) : Dead t h := by
  apply dead_of_invariant (fun g => rimCapacity g ≤ m)
  · exact fun _ _ _ e => e.rimCapacity_le.trans small
  · exact fun _ d p _ q => (rimCapacity_step d q).trans p
  · intro g _ p _ w
    have b := rim_required angle total chord w
    unfold rimCapacity at p
    omega

#print axioms rim_required
#print axioms dead_rim
end DiskCover.Plantri
