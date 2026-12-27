import DiskCovering.N21.Classification.FastDag
import DiskCovering.N22.Classification.Window13

namespace DiskCover.TwentyTwo.Tree13
open Finset Plantri Plantri.FixedRim TwentyOne Real Frontier
variable {n : ℕ} {g : Mesh n} {R : List (Pair n)} {u : ℕ → Fin n}
variable {i j k : Fin n} {L : List (Face n)}
def Aligned13 (R : List (Pair n)) (u : ℕ → Fin n) :=
  ∀ i < 13, (u i).val=i ∧ ∃ e ∈ R, e.1=u i

def simple13 (A : Pack n) :=
  compatible A && decide (∀ x ∈ A, ∀ e ∈ sides x, permitted n 13 10 e.1 e.2 = true)

theorem simple_ok (surf : Surface g) (poolOK : g.f ⊆ pool (permitted n 13 10))
    (seq : Aligned13 (cycle n 13) u) (A : Pack n) (h : embeds g (cycle n 13) A) :
    simple13 A = true := by
  rw [simple13,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨compatible_ok surf h,?_⟩
  obtain ⟨σ,rim,ok⟩ := h
  have fix (i : Fin n) (b : i.val < 13) : σ i=i := by
    obtain ⟨v,e,m,l⟩ := seq _ b
    have q : e.1=i := l.trans (Fin.ext v)
    exact q ▸ (rim _ m).1
  rintro x a ⟨i,j⟩ b
  by_cases p : 13 ≤ i.val
  · exact decide_eq_true (.inl p)
  by_cases q : 13 ≤ j.val
  · exact decide_eq_true (.inr (.inl q))
  obtain ⟨y,k,r⟩ := ok _ a
  have e := (side_relabel σ _ _).mpr b
  rw [← r,fix i (by omega),fix j (by omega),sides_mem] at e
  obtain ⟨i',j',k'⟩ := y
  obtain ⟨_,_,_,_,e1,e2,e3⟩ := mem_filter.mp (poolOK k)
  rcases e with e|e|e <;> rw [e] <;> assumption

theorem align13 (seq : ∀ i < 13, (u i).val=i) :
    Aligned13 (cycle _ 13) u := by
  intro i hi
  have h := seq _ hi
  have hn := (u i).isLt
  refine ⟨h,?_⟩
  have b : i < n := by omega
  unfold cycle
  refine ⟨(⟨i,b⟩,if q : i+1 < 13 ∧ i+1 < n then ⟨i+1,q.2⟩ else ⟨0,by omega⟩),List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩,?_⟩
  · rw [dite_eq_left b]
  · exact Fin.ext h.symm

def legal13 (L : List (Face n)) (i j k : Fin n) :=
  decide (j ≠ k ∧ k ≠ i) && permitted n 13 10 j k && permitted n 13 10 k i &&
    !hasSide L j k && !hasSide L k i

theorem legal_ok (p : demand R L i j) (a : j ≠ k) (b : k ≠ i)
    (ok : simple13 (insert (i,j,k) L.toFinset)) : legal13 L i j k := by
  simp only [simple13,Bool.and_eq_true,decide_eq_true_eq] at ok
  have w := ok.2 _ (mem_insert_self _ _)
  simp [legal13]
  simp only [Bool.eq_false_iff]
  exact ⟨⟨⟨⟨⟨a,b⟩,w (j,k) (by simp [sides])⟩,w (k,i) (by simp [sides])⟩,
    fun h => new_side p ok.1 (e:=(j,k)) (by simp [sides]) (has_iff.mp h)⟩,fun h => new_side p ok.1 (e:=(k,i)) (by simp [sides]) (has_iff.mp h)⟩


def expand13 (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) (m : ℕ)
    (ks : List (Fin n)) :=
  demand R L i j && below R L m &&
    (List.finRange n).all fun k => !(decide (k.val ≤ m) && legal13 L i j k) || ks.contains k

def children13 (L : List (Face n)) (i j : Fin n) (ks : List (Fin n)) :=
  ks.map fun k => insert (i,j,k) L.toFinset

theorem expand_ok {m} {ks : List (Fin n)} (h : expand13 R L i j m ks) (lt : m < n) :
    choices R L.toFinset i j (some ⟨m,lt⟩)
      simple13 (children13 L i j ks) = true := by
  simp only [expand13,Bool.and_eq_true,List.all_eq_true] at h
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

theorem branch13 {m} {ks : List (Fin n)} (surf : Surface g) (boundary : g.b=R.toFinset)
    (valid : ∀ A, embeds g R A → simple13 A = true)
    (h : expand13 R L i j m ks) (emb : embeds g R L.toFinset) :
    ∃ k ∈ ks, embeds g R ((i,j,k)::L).toFinset := by
  simp only [List.toFinset_cons]
  by_cases lt : m<n
  · obtain ⟨y,p,q⟩ := (rules surf boundary simple13 valid).sound
      L.toFinset ((i,j),some ⟨m,lt⟩) (children13 L i j ks) (expand_ok h lt) emb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp p
    exact ⟨k,hk,q⟩
  simp only [expand13,Bool.and_eq_true,List.all_eq_true] at h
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


end DiskCover.TwentyTwo.Tree13
