import DiskCovering.N21.Classification.FastBranch
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {i j k : Fin n} {L : List (Face n)}

def Counted (L : List (Face n)) := (L.toFinset.biUnion sides).card = 3*L.length

theorem counted_nil : Counted ([] : List (Face n)) := by simp [Counted]

theorem counted_cons (p : demand R L i j) (a : j ≠ k) (b : k ≠ i)
    (ok : simple (insert (i,j,k) L.toFinset)) (old : Counted L) :
    Counted ((i,j,k)::L) := by
  have c := (Bool.and_eq_true _ _).mp ok |>.1
  have dis : Disjoint (sides (i,j,k)) (L.toFinset.biUnion sides) :=
    disjoint_left.mpr fun _ m => new_side p c m
  have count : (sides (i,j,k)).card = 3 := by
    simp [sides,a,b,Ne.symm b]
  unfold Counted at *
  rw [List.toFinset_cons,biUnion_insert,card_union_of_disjoint dis,count,old,List.length_cons]
  omega

def exhausted (R : List (Pair n)) (L : List (Face n)) (fuel : ℕ) (jobs : List (Pair n)) :=
  decide (3*fuel < 3*L.length + jobs.length) && decide jobs.Nodup &&
    jobs.all fun e => demand R L e.1 e.2

theorem exhausted_ok {fuel} {jobs : List (Pair n)} (surf : Surface g)
    (boundary : g.b=R.toFinset) (size : g.f.card ≤ fuel) (count : Counted L)
    (h : exhausted R L fuel jobs) : ¬ embeds g R L.toFinset := by
  intro emb
  have q := outstanding surf boundary emb
  simp only [exhausted,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have sub : jobs.toFinset ⊆ pending (occupied R L.toFinset) := by
    rintro ⟨i,j⟩ p
    exact demand_ok (h.2 _ (List.mem_toFinset.mp p))
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup h.1.2] at le
  rw [show _ = 3*L.length from count] at q
  have := h.1.1
  omega

def viable (g : Mesh n) (R : List (Pair n)) (L : List (Face n)) :=
  Counted L ∧ embeds g R L.toFinset

def splitCheck (R : List (Pair n)) (L : List (Face n)) (i j : Fin n)
    (m : ℕ) (ks : List (Fin n)) :=
  expand R L i j m ks && ks.all fun k => decide (j ≠ k ∧ k ≠ i)

theorem split_ok {m} {ks : List (Fin n)} (surf : Surface g) (boundary : g.b=R.toFinset)
    (valid : ∀ A, embeds g R A → simple A = true)
    (h : splitCheck R L i j m ks) (emb : viable g R L) :
    ∃ k ∈ ks, viable g R ((i,j,k)::L) := by
  simp only [splitCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨k,t,e⟩ := branch surf boundary valid h.1 emb.2
  refine ⟨k,t,?_,e⟩
  rw [List.toFinset_cons] at e
  have p := h.1
  simp only [expand,Bool.and_eq_true] at p
  exact counted_cons p.1.1 (h.2 k t).1 (h.2 k t).2 (valid _ e) emb.1

#print axioms split_ok
#print axioms counted_cons
#print axioms exhausted_ok
end DiskCover.Frontier
