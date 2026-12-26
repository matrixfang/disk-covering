import DiskCovering.N21.Classification.FastSpan
import DiskCovering.N21.Classification.NonCrossing
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n B : ℕ} {g h : Mesh n} {i j k l x y : Fin n} {L : List (Face n)}
variable {σ τ : Equiv.Perm (Fin n)}

theorem linked_of_edge (ne : i ≠ j) (e : edge h i j) : linkedSide h.f i j := by
  obtain ⟨⟨a,b,c⟩,m,p,q⟩ := e
  refine ⟨_,m,?_⟩
  simp [sideOf] at p q ⊢
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;> simp_all

def route (B : ℕ) (L : List (Face n)) (i x k : Fin n) (a b : ℕ) :=
  if x=i then linkAt L a i k else decide (B ≤ x.val) && linkAt L a i x && linkAt L b x k

theorem route_ok {a b} (ok : ∀ f ∈ L.toFinset, seen h σ f)
    (fixed : ∀ v : Fin n, v.val < B → σ v=v)
    (ik : i.val < k.val) (kb : k.val < B)
    (p : route B L i x k a b) : path2 B h.f i (σ x) k := by
  have hi := fixed i (ik.trans kb)
  have hk := fixed k kb
  unfold route at p
  split at p
  · rename_i e
    have q := edge_at ok p
    rw [hi,hk] at q
    exact .inl ⟨e ▸ hi,linked_of_edge (by omega) q⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨s,e⟩,f⟩ := p
  have sx : B ≤ (σ x).val := by
    by_contra! u
    have := σ.injective (fixed _ u)
    omega
  have q := edge_at ok e
  have r := edge_at ok f
  rw [hi] at q
  rw [hk] at r
  exact .inr ⟨sx,linked_of_edge (by omega) q,linked_of_edge (by omega) r⟩

def crosses (B : ℕ) (L : List (Face n)) (i j k l x y : Fin n) (a b c d : ℕ) :=
  decide (i.val < j.val ∧ j.val < k.val ∧ k.val < l.val ∧ l.val < B ∧ x ≠ y) &&
  route B L i x k a b && route B L j y l c d

theorem crosses_ok {a b c d} (disk : Disk g) (iso : Relabel g h τ)
    (rim : h.b=(cycle n B).toFinset) (p : crosses B L i j k l x y a b c d) :
    ¬ embeds h (cycle n B) L.toFinset := by
  rintro ⟨σ,r,ok⟩
  have fix (v : Fin n) (hv : v.val < B) : σ v=v := by
    have m : (v,if u : v.val+1 < B ∧ v.val+1 < n then ⟨v.val+1,u.2⟩ else ⟨0,by omega⟩) ∈
        cycle n B := by
      unfold cycle
      exact List.mem_filterMap.mpr ⟨v.val,List.mem_range.mpr hv,by rw [dite_eq_left v.isLt]⟩
    exact (r _ m).1
  simp only [crosses,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨ij,jk,kl,lb,ne⟩,f⟩,t⟩ := p
  have q := planar_ok disk iso rim h.f (Subset.refl _)
  rw [planar,decide_eq_true_eq] at q
  exact ne (σ.injective (q i j k l ij jk kl lb _ _
    (route_ok ok fix (ij.trans jk) (kl.trans lb) f)
    (route_ok ok fix (jk.trans kl) lb t)))

#print axioms crosses_ok
end DiskCover.Frontier
