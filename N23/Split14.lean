import FastOrder
import Window13
import FastCross

namespace DiskCover.Independent23.Tree14
open Finset Plantri Plantri.FixedRim TwentyOne Real Frontier
variable {n : ℕ} {g : Mesh n} {R : List (Pair n)} {u : ℕ → Fin n}
variable {i j k : Fin n} {L : List (Face n)}
def Aligned14 (R : List (Pair n)) (u : ℕ → Fin n) :=
  ∀ i < 14, (u i).val=i ∧ ∃ e ∈ R, e.1=u i

def simple14 (A : Pack n) :=
  compatible A && decide (∀ x ∈ A, ∀ e ∈ sides x, permitted n 14 10 e.1 e.2 = true)

theorem simple_ok (surf : Surface g) (poolOK : g.f ⊆ pool (permitted n 14 10))
    (seq : Aligned14 (cycle n 14) u) (A : Pack n) (h : embeds g (cycle n 14) A) :
    simple14 A = true := by
  rw [simple14,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨compatible_ok surf h,?_⟩
  obtain ⟨σ,rim,ok⟩ := h
  have fix (i : Fin n) (b : i.val < 14) : σ i=i := by
    obtain ⟨v,e,m,l⟩ := seq _ b
    have q : e.1=i := l.trans (Fin.ext v)
    exact q ▸ (rim _ m).1
  rintro x a ⟨i,j⟩ b
  by_cases p : 14 ≤ i.val
  · exact decide_eq_true (.inl p)
  by_cases q : 14 ≤ j.val
  · exact decide_eq_true (.inr (.inl q))
  obtain ⟨y,k,r⟩ := ok _ a
  have e := (side_relabel σ _ _).mpr b
  rw [← r,fix i (by omega),fix j (by omega),sides_mem] at e
  obtain ⟨i',j',k'⟩ := y
  obtain ⟨_,_,_,_,e1,e2,e3⟩ := mem_filter.mp (poolOK k)
  rcases e with e|e|e <;> rw [e] <;> assumption

theorem align14 (seq : ∀ i < 14, (u i).val=i) :
    Aligned14 (cycle _ 14) u := by
  intro i hi
  have h := seq _ hi
  have hn := (u i).isLt
  refine ⟨h,?_⟩
  have b : i < n := by omega
  unfold cycle
  refine ⟨(⟨i,b⟩,if q : i+1 < 14 ∧ i+1 < n then ⟨i+1,q.2⟩ else ⟨0,by omega⟩),List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩,?_⟩
  · rw [dite_eq_left b]
  · exact Fin.ext h.symm

def legal14 (L : List (Face n)) (i j k : Fin n) :=
  decide (j ≠ k ∧ k ≠ i) && permitted n 14 10 j k && permitted n 14 10 k i &&
    !hasSide L j k && !hasSide L k i

theorem legal_ok (p : demand R L i j) (a : j ≠ k) (b : k ≠ i)
    (ok : simple14 (insert (i,j,k) L.toFinset)) : legal14 L i j k := by
  simp only [simple14,Bool.and_eq_true,decide_eq_true_eq] at ok
  have w := ok.2 _ (mem_insert_self _ _)
  simp [legal14]
  simp only [Bool.eq_false_iff]
  exact ⟨⟨⟨⟨⟨a,b⟩,w (j,k) (by simp [sides])⟩,w (k,i) (by simp [sides])⟩,
    fun h => new_side p ok.1 (e:=(j,k)) (by simp [sides]) (has_iff.mp h)⟩,fun h => new_side p ok.1 (e:=(k,i)) (by simp [sides]) (has_iff.mp h)⟩


def expand14 (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) (m : ℕ)
    (ks : List (Fin n)) :=
  demand R L i j && below R L m &&
    (List.finRange n).all fun k => !(decide (k.val ≤ m) && legal14 L i j k) || ks.contains k

def children14 (L : List (Face n)) (i j : Fin n) (ks : List (Fin n)) :=
  ks.map fun k => insert (i,j,k) L.toFinset

theorem expand_ok {m} {ks : List (Fin n)} (h : expand14 R L i j m ks) (lt : m < n) :
    choices R L.toFinset i j (some ⟨m,lt⟩)
      simple14 (children14 L i j ks) = true := by
  simp only [expand14,Bool.and_eq_true,List.all_eq_true] at h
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

theorem branch14 {m} {ks : List (Fin n)} (surf : Surface g) (boundary : g.b=R.toFinset)
    (valid : ∀ A, embeds g R A → simple14 A = true)
    (h : expand14 R L i j m ks) (emb : embeds g R L.toFinset) :
    ∃ k ∈ ks, embeds g R ((i,j,k)::L).toFinset := by
  simp only [List.toFinset_cons]
  by_cases lt : m<n
  · obtain ⟨y,p,q⟩ := (rules surf boundary simple14 valid).sound
      L.toFinset ((i,j),some ⟨m,lt⟩) (children14 L i j ks) (expand_ok h lt) emb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp p
    exact ⟨k,hk,q⟩
  simp only [expand14,Bool.and_eq_true,List.all_eq_true] at h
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


theorem counted_cons14 (p : demand R L i j) (a : j ≠ k) (b : k ≠ i)
    (ok : simple14 (insert (i,j,k) L.toFinset)) (old : Counted L) :
    Counted ((i,j,k)::L) := by
  have c := (Bool.and_eq_true _ _).mp ok |>.1
  have dis : Disjoint (sides (i,j,k)) (L.toFinset.biUnion sides) :=
    disjoint_left.mpr fun _ m => new_side p c m
  have count : (sides (i,j,k)).card = 3 := by
    simp [sides,a,b,Ne.symm b]
  unfold Counted at *
  rw [List.toFinset_cons,biUnion_insert,card_union_of_disjoint dis,count,old,List.length_cons]
  omega

def splitCheck14 (R : List (Pair n)) (L : List (Face n)) (i j : Fin n)
    (m : ℕ) (ks : List (Fin n)) :=
  expand14 R L i j m ks && ks.all fun k => decide (j ≠ k ∧ k ≠ i)

theorem split_ok14 {m} {ks : List (Fin n)} (surf : Surface g) (boundary : g.b=R.toFinset)
    (valid : ∀ A, embeds g R A → simple14 A = true)
    (h : splitCheck14 R L i j m ks) (emb : viable g R L) :
    ∃ k ∈ ks, viable g R ((i,j,k)::L) := by
  simp only [splitCheck14,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨k,t,e⟩ := branch14 surf boundary valid h.1 emb.2
  refine ⟨k,t,?_,e⟩
  rw [List.toFinset_cons] at e
  have p := h.1
  simp only [expand14,Bool.and_eq_true] at p
  exact counted_cons14 p.1.1 (h.2 k t).1 (h.2 k t).2 (valid _ e) emb.1

#print axioms branch14
#print axioms split_ok14
#print axioms simple_ok
end DiskCover.Independent23.Tree14
