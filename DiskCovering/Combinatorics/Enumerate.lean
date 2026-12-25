import DiskCovering.Combinatorics.Mirror
import Mathlib.Data.Fintype.Perm

namespace DiskCover.Plantri
open Finset
variable {n : ℕ}

namespace Enum

instance (g : Mesh n) (i j : Fin n) : Decidable (edge g i j) := by
  unfold edge
  infer_instance

def seeds (n : ℕ) : Finset (Mesh n) :=
  (univ.filter fun x : Face n => x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1).image
    fun (i,j,k) => ⟨{i,j,k}, {(i,j),(j,k),(k,i)}, {(i,j,k)}⟩

def ears (g : Mesh n) : Finset (Mesh n) :=
  (g.b ×ˢ (univ \ g.v)).image fun ((i,j),a) =>
    ⟨insert a g.v, insert (i,a) (insert (a,j) (g.b.erase (i,j))), insert (j,i,a) g.f⟩

def joins (g : Mesh n) : Finset (Mesh n) :=
  ((g.b ×ˢ (univ : Finset (Fin n))).filter fun ((i,j),k) =>
    (j,k) ∈ g.b ∧ i ≠ k ∧ ¬ edge g i k).image fun ((i,j),k) =>
      ⟨g.v, insert (i,k) ((g.b.erase (i,j)).erase (j,k)), insert (k,j,i) g.f⟩

def splits (g : Mesh n) : Finset (Mesh n) :=
  (g.f ×ˢ (univ \ g.v)).image fun ((i,j,k),a) => split g i j k a

def nextLevel (g : Mesh n) := ears g ∪ joins g ∪ splits g

def level (n : ℕ) : ℕ → Finset (Mesh n)
  | 0 => seeds n
  | d+1 => (level n d).biUnion nextLevel

theorem valid {g : Mesh n} {d} (m : g ∈ level n d) : Disk g := by
  induction d generalizing g with
  | zero =>
    obtain ⟨⟨i,j,k⟩,h,rfl⟩ := mem_image.mp m
    obtain ⟨_,a,b,c⟩ := mem_filter.mp h
    exact Disk.tri i j k a b c
  | succ d ih =>
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp m
    have ok := ih hp
    simp only [nextLevel,mem_union] at h
    rcases h with (h|h)|h
    · obtain ⟨⟨⟨i,j⟩,a⟩,q,rfl⟩ := mem_image.mp h
      obtain ⟨e,f⟩ := mem_product.mp q
      exact ok.ear e (mem_sdiff.mp f).2
    · obtain ⟨⟨⟨i,j⟩,k⟩,q,rfl⟩ := mem_image.mp h
      obtain ⟨m,e,ne,f⟩ := mem_filter.mp q
      exact ok.join (mem_product.mp m).1 e ne f
    · obtain ⟨⟨⟨i,j,k⟩,a⟩,q,rfl⟩ := mem_image.mp h
      obtain ⟨e,f⟩ := mem_product.mp q
      exact ok.refineFace e (mem_sdiff.mp f).2

-- Each step increases twice the vertex count minus the boundary length.
theorem reached {g : Mesh n} (ok : Disk g) :
    ∃ d, g ∈ level n d ∧ d + g.b.card + 3 ≤ 2 * g.v.card := by
  induction ok with
  | tri i j k ij jk ki =>
    refine ⟨0,mem_image.mpr ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,ij,jk,ki⟩,rfl⟩,?_⟩
    simp [ij,jk,ki,ki.symm]
  | @ear g i j a _ e fresh ih =>
    obtain ⟨d,m,b⟩ := ih
    refine ⟨d+1,mem_biUnion.mpr ⟨g,m,mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨((i,j),a),mem_product.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,fresh⟩⟩,rfl⟩))⟩,?_⟩
    simp only [card_insert_of_notMem fresh]
    have := card_insert_le (i,a) (insert (a,j) (g.b.erase (i,j)))
    have := card_insert_le (a,j) (g.b.erase (i,j))
    have := card_erase_add_one e
    omega
  | @join g i j k _ e f ne fresh ih =>
    obtain ⟨d,m,b⟩ := ih
    refine ⟨d+1,mem_biUnion.mpr ⟨g,m,mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨((i,j),k),mem_filter.mpr ⟨mem_product.mpr ⟨e,mem_univ _⟩,
        f,ne,fresh⟩,rfl⟩))⟩,?_⟩
    have diff : (j,k) ≠ (i,j) := fun eq =>
      ne ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq).symm)
    have := card_erase_add_one e
    have := card_erase_add_one (mem_erase.mpr ⟨diff,f⟩ : (j,k) ∈ g.b.erase (i,j))
    have := card_insert_le (i,k) ((g.b.erase (i,j)).erase (j,k))
    dsimp
    omega
  | @refineFace g i j k a _ face fresh ih =>
    obtain ⟨d,m,b⟩ := ih
    refine ⟨d+1,mem_biUnion.mpr ⟨g,m,mem_union_right _
      (mem_image.mpr ⟨((i,j,k),a),mem_product.mpr ⟨face,mem_sdiff.mpr ⟨mem_univ _,fresh⟩⟩,rfl⟩)⟩,?_⟩
    simp only [split,card_insert_of_notMem fresh]
    omega

end Enum

-- Accumulate only completed meshes while sharing the computation of each level.
def collect (n : ℕ) : ℕ → Finset (Mesh n) × Finset (Mesh n)
  | 0 => (Enum.seeds n, ∅)
  | d+1 =>
    let (front,done) := collect n d
    (front.biUnion Enum.nextLevel, done ∪ front.filter (fun g => g.v = univ))

theorem collect_spec (n d : ℕ) :
    (collect n d).1 = Enum.level n d ∧
    ∀ g, g ∈ (collect n d).2 ↔ (∃ k < d, g ∈ Enum.level n k) ∧ g.v = univ := by
  induction d with
  | zero => simp [collect,Enum.level]
  | succ d ih =>
    simp only [collect,ih.1,Enum.level,mem_union,mem_filter,ih.2]
    refine ⟨trivial,fun g => ?_⟩
    constructor
    · rintro (⟨⟨k,lt,h⟩,e⟩|⟨h,e⟩)
      · exact ⟨⟨k,by omega,h⟩,e⟩
      · exact ⟨⟨d,by omega,h⟩,e⟩
    · rintro ⟨⟨k,lt,h⟩,e⟩
      by_cases eq : k = d
      · exact .inr ⟨eq ▸ h,e⟩
      · exact .inl ⟨⟨k,by omega,h⟩,e⟩

def enumerate (n : ℕ) := (collect n (2*n-2)).2

theorem mem_enumerate (g : Mesh n) : g ∈ enumerate n ↔ Disk g ∧ g.v = univ := by
  rw [enumerate,(collect_spec _ _).2]
  constructor
  · rintro ⟨⟨d,_,m⟩,e⟩
    exact ⟨Enum.valid m,e⟩
  · rintro ⟨ok,e⟩
    obtain ⟨d,m,bd⟩ := Enum.reached ok
    rw [e,card_univ,Fintype.card_fin] at bd
    exact ⟨⟨d,by omega,m⟩,e⟩

theorem enumerate_complete (n : ℕ) : Complete (enumerate n) := by
  intro g ok e
  exact ⟨g,(mem_enumerate g).mpr ⟨ok,e⟩,Equiv.refl _,
    fun _ _ => Iff.rfl,fun x hx => ⟨x,hx,.inl rfl⟩,fun x hx => ⟨x,hx,.inl rfl⟩⟩

theorem enumerate_target (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (le : t ≤ 1)
    (better : Improvement n t) :
    ∃ g ∈ enumerate n, ∃ (z : Layout n) (s : ℝ), s < t ∧ Witness g z s :=
  catalogue_target n hn t ht le _ (enumerate_complete n) better

instance (g h : Mesh n) (σ : Equiv.Perm (Fin n)) : Decidable (Relabel g h σ) := by
  unfold Relabel MapsFace
  apply instDecidableAnd

def audit (cat : Finset (Mesh n)) : Bool :=
  decide (∀ g ∈ enumerate n, ∃ h ∈ Both cat, ∃ σ : Equiv.Perm (Fin n), Relabel g h σ)

theorem audit_iff (cat : Finset (Mesh n)) : audit cat = true ↔ CompleteUpToMirror cat := by
  rw [audit, decide_eq_true_eq, ← both_iff]
  simp only [Complete,mem_enumerate,and_imp]

theorem enumerate_up_to_mirror (n : ℕ) : CompleteUpToMirror (enumerate n) := by
  intro g ok e
  obtain ⟨h,m,σ,r⟩ := enumerate_complete n g ok e
  exact ⟨h,m,σ,.inl r⟩

theorem audit_target {cat : Finset (Mesh n)} (pass : audit cat = true)
    (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (le : t ≤ 1) (better : Improvement n t) :
    ∃ g ∈ cat, ∃ (z : Layout n) (s : ℝ), s < t ∧ Witness g z s :=
  unoriented_target hn ht le ((audit_iff cat).mp pass) better

#print axioms enumerate_up_to_mirror
#print axioms audit_target
#print axioms mem_enumerate
#print axioms enumerate_complete
#print axioms enumerate_target
#print axioms audit_iff
end DiskCover.Plantri
