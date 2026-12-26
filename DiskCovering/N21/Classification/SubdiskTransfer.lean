import DiskCovering.N21.Classification.Rim21
namespace DiskCover
open Finset

def RadiusBound (m : ℕ) (L : ℝ) : Prop :=
  ∀ {z : Layout m} {s : ℝ}, Covers z s → L^2 ≤ s

variable {n m : ℕ} {z : Layout n} {L s r ρ : ℝ} {a : P}

theorem bound_of_minimum {R : ℝ}
    (opt : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout m, Covers c (r^2)} R)
    (p : 0 ≤ L) (e : L ≤ R) : RadiusBound m L := by
  intro c t cov
  obtain ⟨i,h⟩ := cov (0,0) (by simp [D,sq])
  have ht : 0 ≤ t := le_trans (by unfold d; positivity) h
  have k := e.trans (opt.2 (show Real.sqrt t ∈ {r : ℝ | 0 ≤ r ∧ ∃ c : Layout m, Covers c (r^2)}
    from ⟨Real.sqrt_nonneg _,c,by rwa [Real.sq_sqrt ht]⟩))
  nlinarith [Real.sq_sqrt ht]

theorem subdisk_transfer (lb : RadiusBound m L) (pos : 0 < ρ)
    (lt : s < ρ^2*L^2) (S : Finset (Fin n))
    (sub : ∀ p, d p a ≤ ρ^2 → ∃ i ∈ S, d p (z i) ≤ s) : m < S.card := by
  classical
  by_contra! h
  let e := (Fintype.equivFin ↥S).toEmbedding.trans (Fin.castLEEmb (show Fintype.card ↥S ≤ m by simpa using h))
  let f : ↥S → P := fun i => (((z i).1-a.1)/ρ,((z i).2-a.2)/ρ)
  let y : Layout m := Function.extend e f (fun _ => (0,0))
  have cover : Covers y (s/ρ^2) := by
    intro p hp
    change sq p ≤ 1 at hp
    let q : P := (a.1+ρ*p.1,a.2+ρ*p.2)
    have hx : d q a ≤ ρ^2 := by
      unfold q d
      unfold sq at hp
      nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg ρ)]
    obtain ⟨i,m,h⟩ := sub q hx
    let j : ↥S := ⟨i,m⟩
    refine ⟨e j,?_⟩
    rw [show y (e j) = f j from e.injective.extend_apply _ _ _]
    simp only [f,j,d]
    unfold q d at h
    field_simp
    linarith only [h]
  have k := (le_div_iff₀ (by positivity : 0 < ρ^2)).mp (lb cover)
  linarith

theorem join_sq {p q x : P} {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (l : d p x ≤ u^2) (r : d x q ≤ v^2) : d p q ≤ (u+v)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < u+v by positivity)
  have a := mul_le_mul_of_nonneg_left l hv
  have b := mul_le_mul_of_nonneg_left r hu.le
  unfold d at a b ⊢
  by_cases z : v = 0
  · subst v
    unfold d at r
    have t : x.1=q.1 := by nlinarith [sq_nonneg (x.2-q.2)]
    have w : x.2=q.2 := by nlinarith [sq_nonneg (x.1-q.1)]
    unfold d at l
    rw [t,w] at l
    simp only [add_zero]
    exact mul_le_mul_of_nonneg_left l hu.le
  apply le_of_mul_le_mul_left _ (mul_pos hu (lt_of_le_of_ne hv (Ne.symm z)))
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (u+v)),
    mul_le_mul_of_nonneg_left b (sq_nonneg (u+v)),
    mul_nonneg (show 0 ≤ u+v by positivity) (add_nonneg
    (sq_nonneg (v*(p.1-x.1)-u*(x.1-q.1))) (sq_nonneg (v*(p.2-x.2)-u*(x.2-q.2))))]

noncomputable def nearby (z : Layout n) (a : P) (t : ℝ) :=
  univ.filter fun i => d a (z i) ≤ t^2

theorem moving (lb : RadiusBound m L) (cov : Covers z s)
    (pos : 0 < ρ) (size : ρ ≤ 1) (inside : sq a ≤ (1-ρ)^2)
    (rp : 0 ≤ r) (small : s ≤ r^2) (lt : s < ρ^2*L^2) :
    m < (nearby z a (ρ+r)).card := by
  apply subdisk_transfer (a:=a) (z:=z) lb pos lt
  intro p hp
  have h := join_sq pos (sub_nonneg.mpr size) hp
    (show d a (0,0) ≤ (1-ρ)^2 by simpa [d,sq] using inside)
  obtain ⟨i,m⟩ := cov p (by simpa [D,d,sq] using h)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,join_sq pos rp
    (show d a p ≤ ρ^2 by unfold d at hp ⊢; linarith) (m.trans small)⟩,m⟩

theorem outer_rank (z : Layout n) (a : P) (t : ℝ) (B : Finset (Fin n))
    (h : m < (nearby z a t).card) :
    m + 1 + B.card ≤ n + (B ∩ nearby z a t).card := by
  have u := card_le_univ (B ∪ nearby z a t)
  rw [Fintype.card_fin] at u
  have := card_union_add_card_inter B (nearby z a t)
  omega

#print axioms subdisk_transfer
#print axioms moving
#print axioms outer_rank
end DiskCover
