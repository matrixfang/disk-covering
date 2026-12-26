import DiskCovering.N21.Classification.SideCount
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {i j k : Fin n} {L : List (Face n)}

-- Use lists in the kernel, exposing finite sets only to the semantics.
def hasSide (L : List (Face n)) (i j : Fin n) :=
  L.any fun x => decide (sideOf (i,j) x)

theorem has_iff : hasSide L i j = true ↔ (i,j) ∈ L.toFinset.biUnion sides := by
  simp [hasSide,sides_mem]

def occ (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) :=
  hasSide L i j || decide ((j,i) ∈ R)

theorem occ_iff : occ R L i j = true ↔ (i,j) ∈ occupied R L.toFinset := by
  simp only [occ,Bool.or_eq_true,has_iff,decide_eq_true_eq,occupied,mem_union]
  have eq : (i,j) ∈ R.toFinset.image Prod.swap ↔ (j,i) ∈ R := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,p,e⟩ := mem_image.mp h
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact List.mem_toFinset.mp p
    intro h
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr h,rfl⟩
  rw [eq]

def demand (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) :=
  occ R L j i && !occ R L i j

theorem demand_ok (p : demand R L i j) : (i,j) ∈ pending (occupied R L.toFinset) := by
  simp [demand] at p
  exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,occ_iff.mp p.1,rfl⟩,
    fun h => Bool.eq_false_iff.mp p.2 (occ_iff.mpr h)⟩

def below (R : List (Pair n)) (L : List (Face n)) (m : ℕ) :=
  (R.all fun e => decide (e.1.val < m ∧ e.2.val < m)) &&
  L.all fun x => decide (x.1.val < m ∧ x.2.1.val < m ∧ x.2.2.val < m)

theorem below_ok {m : ℕ} (h : below R L m) (p : i ∈ used R L.toFinset) :
    i.val < m := by
  simp only [below,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have q (e) (k : e ∈ occupied R L.toFinset) : e.1.val < m ∧ e.2.val < m := by
    rcases mem_union.mp k with side|side
    · obtain ⟨x,t,v⟩ := mem_biUnion.mp side
      obtain ⟨a,b,c⟩ := h.2 _ (List.mem_toFinset.mp t)
      rcases sides_mem.mp v with rfl|rfl|rfl
      · exact ⟨a,b⟩
      · exact ⟨b,c⟩
      exact ⟨c,a⟩
    obtain ⟨x,r,rfl⟩ := mem_image.mp side
    exact (h.1 x (List.mem_toFinset.mp r)).symm
  rcases mem_union.mp p with t|t <;> obtain ⟨e,r,rfl⟩ := mem_image.mp t
  · exact (q _ r).1
  exact (q _ r).2

-- Checking only the two new sides suffices. Existing sides cannot
-- already belong to this same triangle, since the job is pending.
theorem new_side {L : List (Face n)} (p : demand R L i j)
    (c : compatible (insert (i,j,k) L.toFinset)) {e : Pair n}
    (t : e ∈ sides (i,j,k)) : e ∉ L.toFinset.biUnion sides := by
  intro m
  obtain ⟨x,r,a⟩ := mem_biUnion.mp m
  rw [compatible,decide_eq_true_eq] at c
  have v := c _ (mem_insert_self _ _) _ (mem_insert_of_mem r) _ t a
  apply (mem_sdiff.mp (demand_ok p)).2
  exact mem_union_left _ (mem_biUnion.mpr ⟨x,r,v ▸ (show (i,j) ∈ sides (i,j,k) by simp [sides])⟩)

def legal (L : List (Face n)) (i j k : Fin n) :=
  decide (j ≠ k ∧ k ≠ i) && permitted n 14 9 j k && permitted n 14 9 k i &&
    !hasSide L j k && !hasSide L k i

theorem legal_ok (p : demand R L i j) (a : j ≠ k) (b : k ≠ i)
    (ok : simple (insert (i,j,k) L.toFinset)) : legal L i j k := by
  simp only [simple,Bool.and_eq_true,decide_eq_true_eq] at ok
  have w := ok.2 _ (mem_insert_self _ _)
  simp [legal]
  simp only [Bool.eq_false_iff]
  exact ⟨⟨⟨⟨⟨a,b⟩,w (j,k) (by simp [sides])⟩,w (k,i) (by simp [sides])⟩,
    fun h => new_side p ok.1 (e:=(j,k)) (by simp [sides]) (has_iff.mp h)⟩,fun h => new_side p ok.1 (e:=(k,i)) (by simp [sides]) (has_iff.mp h)⟩


def expand (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) (m : ℕ)
    (ks : List (Fin n)) :=
  demand R L i j && below R L m &&
    (List.finRange n).all fun k => !(decide (k.val ≤ m) && legal L i j k) || ks.contains k

def children (L : List (Face n)) (i j : Fin n) (ks : List (Fin n)) :=
  ks.map fun k => insert (i,j,k) L.toFinset

theorem expand_ok {m} {ks : List (Fin n)} (h : expand R L i j m ks) (lt : m < n) :
    choices R L.toFinset i j (some ⟨m,lt⟩)
      simple (children L i j ks) = true := by
  simp only [expand,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨p,b⟩,c⟩ := h
  rw [choices,decide_eq_true_eq]
  refine ⟨demand_ok p,?_,?_⟩
  · intro k missing
    exact ⟨_,rfl,fun u => (Nat.lt_irrefl m) (below_ok b u)⟩
  intro k e jk ki test
  have l : k.val ≤ m := by
    rcases e with u|u
    · exact (below_ok b u).le
    obtain rfl := Option.some.inj u
    exact le_rfl
  have v := c k (by simp)
  rw [decide_eq_true l,legal_ok p jk ki test] at v
  have mem : k ∈ ks := by simpa using v
  exact List.mem_map.mpr ⟨k,mem,rfl⟩

theorem branch {m} {ks : List (Fin n)} (surf : Surface g) (boundary : g.b=R.toFinset)
    (valid : ∀ A, embeds g R A → simple A = true)
    (h : expand R L i j m ks) (emb : embeds g R L.toFinset) :
    ∃ k ∈ ks, embeds g R ((i,j,k)::L).toFinset := by
  simp only [List.toFinset_cons]
  by_cases lt : m<n
  · obtain ⟨y,p,q⟩ := (rules surf boundary simple valid).sound
      L.toFinset ((i,j),some ⟨m,lt⟩) (children L i j ks) (expand_ok h lt) emb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp p
    exact ⟨k,hk,q⟩
  simp only [expand,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨σ,rim,ok⟩ := emb
  obtain ⟨k,_,jk,ki,x⟩ := extend surf boundary (demand_ok h.1.1) rim ok
  have a : embeds g R (insert (i,j,k) L.toFinset) := by
    refine ⟨σ,rim,?_⟩
    intro f t
    rcases mem_insert.mp t with rfl|t
    · exact x
    exact ok _ t
  have v := h.2 k (by simp)
  rw [decide_eq_true (show k.val ≤ m by omega),legal_ok h.1.1 jk ki (valid _ a)] at v
  exact ⟨k,by simpa using v,a⟩

#print axioms branch
#print axioms expand_ok
end DiskCover.Frontier
