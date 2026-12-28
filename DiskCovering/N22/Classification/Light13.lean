import DiskCovering.N22.Classification.Degree13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

theorem away (g : Mesh 22) (i a b : V) (h : i ≠ a ∧ i ≠ b ∨ a ∈ outer g ∨ b ∈ outer g) :
    skew g i (a,b) = 0 := by
  simp only [skew,pairWeight,Prod.swap]
  split_ifs <;> grind
theorem atWorst (g : Mesh 22) (i a b : V) : -1 ≤ skew g i (a,b) := by
  unfold skew pairWeight
  split_ifs <;> norm_num

namespace Band
variable (A : Band g z s)
include A in
theorem marked (i a b c : V) (h : i=b ∨ i=c) (u : a ∈ outer g)
    (v : b ∉ outer g) (w : c ∉ outer g) (m : middle g b c) :
    skew g i (a,b)+skew g i (b,c)+skew g i (c,a) = 1 := by
  have r : ¬middle g c b := A.noReverse v w m
  simp [skew,pairWeight,u,v,w,h,m,r]

include A in
theorem byFace (i : V) (hi : i ∈ inner g) (x) (m : x ∈ g.f) :
    3*(mark g x * occ i x) - 2*occ i x ≤
      skew g i (x.1,x.2.1)+skew g i (x.2.1,x.2.2)+skew g i (x.2.2,x.1) := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨ab,bc,ca⟩ := A.distinct m
  have n : i ∉ outer g := mem_compl.mp hi
  by_cases e : i ∈ vertices (a,b,c)
  · simp only [occ,ite_eq_left e,mark]
    simp [vertices] at e
    split
    next r =>
      have k : (a,b,c) ∈ mixed g := mem_filter.mpr ⟨m,r⟩
      obtain ⟨j,q⟩ := card_eq_one.mp r
      have p (l : V) : (l=a ∨ l=b ∨ l=c) ∧ l ∈ outer g ↔ l=j := by
        simpa [tags] using (show l ∈ tags g (a,b,c) ↔ l=j by rw [q,mem_singleton])
      have u := p a
      have v := p b
      have w := p c
      rcases (p j).mpr rfl with ⟨rfl|rfl|rfl,z⟩
      · linarith only [A.marked i j b c (by grind) z (by grind) (by grind)
          ⟨_,k,Or.inr (Or.inl rfl)⟩]
      · linarith only [A.marked i j c a (by grind) z (by grind) (by grind)
          ⟨_,k,Or.inr (Or.inr rfl)⟩]
      · linarith only [A.marked i j a b (by grind) z (by grind) (by grind)
          ⟨_,k,Or.inl rfl⟩]
    rcases e with rfl|rfl|rfl
    · linarith only [away g i b c (by grind),atWorst g i i b,atWorst g i c i]
    · linarith only [away g i c a (by grind),atWorst g i a i,atWorst g i i c]
    · linarith only [away g i a b (by grind),atWorst g i b i,atWorst g i i a]
  simp only [occ,ite_eq_right e]
  simp [vertices] at e
  rw [away g i a b (by grind),away g i b c (by grind),away g i c a (by grind)]
  norm_num

include A in
theorem few (i) (h : i ∈ inner g) (small : (star g i).card ≤ 5) :
    (mixed g ∩ star g i).card ≤ 3 := by
  have b := sum_le_sum (A.byFace i h)
  have p := flux A.disk (skew g i) (by intro i j _ _; simp [skew])
  have k : ∑ e ∈ g.b, skew g i e = 0 := by
    apply sum_eq_zero
    rintro ⟨a,b⟩ t
    exact away g i a b (Or.inr (Or.inl (A.outgoing t).1))
  rw [p,k,sum_sub_distrib,← mul_sum,← mul_sum,countSum,occSum] at b
  by_contra! bad
  have l : (4:ℝ) ≤ (mixed g ∩ star g i).card := by
    exact_mod_cast (show 4 ≤ (mixed g ∩ star g i).card by omega)
  linarith only [l,b,show ((star g i).card:ℝ) ≤ 5 by exact_mod_cast small]
end Band
end
end DiskCover.TwentyTwo.Area13
