import DiskCovering.N21.Classification.RimMatching
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n B : ℕ} {g : Mesh n} {L : List (Face n)} {i j k : Fin n}

theorem fixesCycle (σ : Equiv.Perm (Fin n))
    (r : ∀ e ∈ cycle n B, σ e.1=e.1 ∧ σ e.2=e.2)
    (v : Fin n) (hv : v.val < B) : σ v=v := by
  have m : (v,if u : v.val+1 < B ∧ v.val+1 < n then ⟨v.val+1,u.2⟩ else ⟨0,by omega⟩) ∈
      cycle n B := by
    unfold cycle
    exact List.mem_filterMap.mpr ⟨v.val,List.mem_range.mpr hv,by rw [dite_eq_left v.isLt]⟩
  exact (r _ m).1

theorem side_ok {A : Pack n} (poolOK : g.f ⊆ pool (permitted n B 9))
    (emb : embeds g (cycle n B) A) {x} (m : x ∈ A) (t : (i,j) ∈ sides x) :
    permitted n B 9 i j = true := by
  by_cases p : B ≤ i.val
  · exact decide_eq_true (.inl p)
  by_cases q : B ≤ j.val
  · exact decide_eq_true (.inr (.inl q))
  obtain ⟨σ,r,ok⟩ := emb
  obtain ⟨y,k,l⟩ := ok _ m
  have e := (side_relabel σ _ _).mpr t
  rw [← l,fixesCycle σ r i (by omega),fixesCycle σ r j (by omega),sides_mem] at e
  obtain ⟨a,b,c⟩ := y
  obtain ⟨_,_,_,_,e1,e2,e3⟩ := mem_filter.mp (poolOK k)
  rcases e with e|e|e <;> simp only [Prod.mk.injEq] at e <;>
    obtain ⟨rfl,rfl⟩ := e <;> assumption

def domain (B : ℕ) (L : List (Face n)) (i j : Fin n) (m : ℕ) (ks : List (Fin n)) :=
  demand (cycle n B) L i j && below (cycle n B) L m &&
  (List.finRange n).all fun k =>
    !(decide (k.val ≤ m ∧ j ≠ k ∧ k ≠ i) && permitted n B 9 j k && permitted n B 9 k i &&
      !hasSide L j k && !hasSide L k i) || ks.contains k

theorem domain_ok {m} {ks : List (Fin n)} (surf : Surface g)
    (bd : g.b=(cycle n B).toFinset) (poolOK : g.f ⊆ pool (permitted n B 9))
    (test : domain B L i j m ks) (emb : embeds g (cycle n B) L.toFinset) :
    ∃ k ∈ ks, embeds g (cycle n B) ((i,j,k)::L).toFinset := by
  simp only [domain,Bool.and_eq_true,List.all_eq_true] at test
  obtain ⟨⟨p,b⟩,c⟩ := test
  have take (v : Fin n) (le : v.val ≤ m) (jv : j ≠ v) (vi : v ≠ i)
      (a : embeds g (cycle n B) (insert (i,j,v) L.toFinset)) : v ∈ ks := by
    have d := c v (by simp)
    have h := compatible_ok surf a
    have s (x y) (e : (x,y) ∈ sides (i,j,v)) :
        permitted n B 9 x y = true ∧ hasSide L x y = false :=
      ⟨side_ok poolOK a (mem_insert_self _ _) e,
       Bool.eq_false_iff.mpr fun r => new_side p h e (has_iff.mp r)⟩
    obtain ⟨l,t⟩ := s j v (by simp [sides])
    obtain ⟨r,u⟩ := s v i (by simp [sides])
    simpa [le,jv,vi,l,t,r,u] using d
  simp only [List.toFinset_cons]
  obtain ⟨σ,rim,h⟩ := emb
  obtain ⟨k,_,jk,ki,x⟩ := extend surf bd (demand_ok p) rim h
  by_cases small : k.val ≤ m
  · have a : embeds g (cycle n B) (insert (i,j,k) L.toFinset) := by
      refine ⟨σ,rim,?_⟩
      intro f m
      rcases mem_insert.mp m with rfl|m
      · exact x
      exact h _ m
    exact ⟨k,take k small jk ki a,a⟩
  have e : (j,i) ∈ occupied (cycle n B) L.toFinset := occ_iff.mp ((Bool.and_eq_true _ _).mp p).1
  let v : Fin n := ⟨m,by omega⟩
  have q : k ∉ used (cycle n B) L.toFinset := fun t => small (below_ok b t).le
  have w : v ∉ used (cycle n B) L.toFinset := fun t => Nat.lt_irrefl m (below_ok b t)
  have a := fresh q w rim h e x
  have jv : j ≠ v := by
    intro t
    exact w (mem_union_left _ (mem_image.mpr ⟨_,e,t⟩))
  have vi : v ≠ i := by
    intro t
    exact w (mem_union_right _ (mem_image.mpr ⟨_,e,t.symm⟩))
  exact ⟨v,take v le_rfl jv vi a,a⟩

#print axioms domain_ok
end DiskCover.Frontier
