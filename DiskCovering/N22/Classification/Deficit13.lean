import DiskCovering.N22.Classification.Sum13

namespace DiskCover.TwentyTwo.Area13.Band
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)
theorem onEdge {a b c : V} {x : P}
    (l : d x (zoom (z a)) ≤ 1) (r : d x (zoom (z b)) ≤ 1)
    (t : d x (zoom (z c)) ≤ 1)
    (ab : (a,b) ∈ g.b) (ac : edge g a c) (bc : edge g c b) :
    A.charge (b,c) = 0 ∧ A.charge (c,a) = 0 ∧
    A.charge (a,b) ≤ 0.0085 ∧
    tri (zoom (z a)) (zoom (z b)) (zoom (z c)) + A.charge (a,b) ≤ 1.2991 := by
  have p := A.contact ab
  have n : norm2 (A.turn (a,b)) = 1 := by simp [norm2,turn,Plantri.pt,cos_sq_add_sin_sq]
  obtain ⟨m,k⟩ := border p.1 p.2 n
  have B : (b,c) ∉ g.b := fun h => A.noTwo ab h ac
  have C : (c,a) ∉ g.b := fun h => A.noTwo h ab bc
  simp only [charge,ite_eq_left ab,ite_eq_right B,ite_eq_right C,true_and]
  constructor <;> linarith only [m,k _ _ l r t]

theorem atFace (f : Face 22) (m : f ∈ g.f) :
    A.score f ≤ 1.2991 ∧ A.score f ≤ area (z:=z) f + 0.0085 := by
  obtain ⟨a,b,c⟩ := f
  obtain ⟨x,_,l,r,t⟩ := A.wit.2 _ m
  have u : d (zoom x) (zoom (z a)) ≤ 1 := A.scaled l
  have v : d (zoom x) (zoom (z b)) ≤ 1 := A.scaled r
  have w : d (zoom x) (zoom (z c)) ≤ 1 := A.scaled t
  have i := linked (show has g a b from ⟨_,m,Or.inl rfl⟩)
  have j := linked (show has g b c from ⟨_,m,Or.inr (Or.inl rfl)⟩)
  have k := linked (show has g c a from ⟨_,m,Or.inr (Or.inr rfl)⟩)
  simp only [score,area,tri]
  by_cases h : (a,b) ∈ g.b
  · obtain ⟨a₁,a₂,a₃,a₄⟩ := A.onEdge u v w h k.2 j.2
    unfold tri at a₄
    constructor <;> linarith only [a₁,a₂,a₃,a₄]
  by_cases y : (b,c) ∈ g.b
  · obtain ⟨a₁,a₂,a₃,a₄⟩ := A.onEdge v w u y i.2 k.2
    unfold tri at a₄
    constructor <;> linarith only [a₁,a₂,a₃,a₄]
  by_cases q : (c,a) ∈ g.b
  · obtain ⟨a₁,a₂,a₃,a₄⟩ := A.onEdge w u v q j.2 i.2
    unfold tri at a₄
    constructor <;> linarith only [a₁,a₂,a₃,a₄]
  have d := ordinary u v w
  unfold tri at d
  simp only [charge,ite_eq_right h,ite_eq_right y,ite_eq_right q]
  constructor <;> linarith only [d]

include A in
theorem counts : g.f.card ≤ 29 ∧ g.v.card ≤ 22 := by
  have v : g.v.card ≤ 22 := by simpa using card_le_univ g.v
  have := face_budget A.disk
  have := A.card
  omega

theorem upperTotal : ∑ x ∈ g.f, A.score x ≤ 1.2991*g.f.card := by
  have h := sum_le_sum (s:=g.f) (fun x m => (A.atFace x m).1)
  simpa [mul_comm] using h

include A in
theorem full : g.f.card = 29 ∧ g.v = univ := by
  have low : 28 < (g.f.card : ℝ) := by linarith only [A.lowerTotal,A.upperTotal]
  have h : 28 < g.f.card := by exact_mod_cast low
  have := face_budget A.disk
  have := A.card
  obtain ⟨_,_⟩ := A.counts
  refine ⟨by omega,eq_of_subset_of_card_le (subset_univ _) ?_⟩
  simp only [card_univ,Fintype.card_fin]
  omega

include A in
theorem positive (f : Face 22) (m : f ∈ g.f) : 0.7972 < area (z:=z) f := by
  have h := sum_le_sum (s:=g.f.erase f) (fun x p => (A.atFace x (mem_of_mem_erase p)).1)
  rw [sum_const,card_erase_of_mem m,A.full.1] at h
  norm_num at h
  linarith only [h,A.lowerTotal,sum_erase_add _ A.score m,(A.atFace f m).2]

theorem spread (S : Finset ℕ) (sub : S ⊆ range 13) (card : S.card = 4) :
    0.864 < ∑ i ∈ S, A.width i := by
  by_contra! low
  have h := A.upperTotal
  rw [A.full.1] at h
  norm_num at h
  linarith only [h,A.crowded S sub card low]

end
end DiskCover.TwentyTwo.Area13.Band
