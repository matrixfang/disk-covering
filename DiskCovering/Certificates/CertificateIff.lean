import DiskCovering.Combinatorics.Closure

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {cat : Finset (Mesh n)} {g : Mesh n}

-- A bound on the number of further moves. It still decreases when all sites
-- are present and the only remaining moves are boundary joins.
def budget (g : Mesh n) := 2 * (n - g.v.card) + g.b.card

theorem child_progress {r : Row n} (d : Disk r.mesh) (h : g ∈ r.children) :
    Disk g ∧ budget g < budget r.mesh := by
  have space (a) (fresh : a ∉ r.mesh.v) : r.mesh.v.card < n := by
    have le := card_le_univ (insert a r.mesh.v)
    rw [card_insert_of_notMem fresh,Fintype.card_fin] at le
    exact le
  simp only [Row.children,List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨⟨i,j⟩,m,u⟩ := List.mem_flatMap.mp h
    obtain ⟨a,f,rfl⟩ := List.mem_map.mp u
    have fresh : a ∉ r.mesh.v := of_decide_eq_true (List.mem_filter.mp f).2
    have e : (i,j) ∈ r.mesh.b := List.mem_toFinset.mpr m
    refine ⟨d.ear e fresh,?_⟩
    have := space a fresh
    have := card_insert_le (i,a) (insert (a,j) (r.mesh.b.erase (i,j)))
    have := card_insert_le (a,j) (r.mesh.b.erase (i,j))
    have := card_erase_add_one e
    simp only [budget,addEar,card_insert_of_notMem fresh]
    omega
  · obtain ⟨⟨i,j⟩,m,u⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨l,k⟩,p,v⟩ := List.mem_filterMap.mp u
    split at v
    · rename_i ok
      obtain ⟨rfl,ne,fresh⟩ := ok
      cases v
      have e : (i,j) ∈ r.mesh.b := List.mem_toFinset.mpr m
      have f : (j,k) ∈ r.mesh.b := List.mem_toFinset.mpr p
      refine ⟨d.join e f ne fresh,?_⟩
      have diff : (j,k) ≠ (i,j) := fun eq =>
        ne ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq).symm)
      have := card_erase_add_one e
      have := card_erase_add_one (mem_erase.mpr ⟨diff,f⟩ : (j,k) ∈ r.mesh.b.erase (i,j))
      have := card_insert_le (i,k) ((r.mesh.b.erase (i,j)).erase (j,k))
      simp only [budget,addJoin]
      omega
    · contradiction
  · obtain ⟨⟨i,j,k⟩,m,u⟩ := List.mem_flatMap.mp h
    obtain ⟨a,f,rfl⟩ := List.mem_map.mp u
    have fresh : a ∉ r.mesh.v := of_decide_eq_true (List.mem_filter.mp f).2
    have e : (i,j,k) ∈ r.mesh.f := List.mem_toFinset.mpr m
    refine ⟨d.refineFace e fresh,?_⟩
    have := space a fresh
    simp only [budget,split,card_insert_of_notMem fresh]
    omega

-- For existence, use every child itself as its representative.
theorem safe_of_complete {g : Mesh n} (all : CompleteUpToMirror cat) (d : Disk g) : Safe cat g := by
  let r : Row n := ⟨g.v,g.b.toList,g.f.toList⟩
  have e : r.mesh = g := by simp [r,Row.mesh]
  have dr : Disk r.mesh := e.symm ▸ d
  rw [← e]
  apply Safe.node r (clean dr) (all _ dr) r.children
  · exact fun x m => ⟨x,m,Equiv.refl _,fun _ => Iff.rfl,.refl _⟩
  · intro x m
    obtain ⟨dx,lt⟩ := child_progress dr m
    exact safe_of_complete all dx
termination_by budget g
decreasing_by rwa [← e]

theorem certificate_iff {a b c : Fin n} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    Safe cat (seedTri a b c) ↔ CompleteUpToMirror cat :=
  ⟨closure_complete ab bc ca,fun all => safe_of_complete all (.tri a b c ab bc ca)⟩

#print axioms certificate_iff
end DiskCover.Plantri
