import DiskCovering.N22.Classification.Flux22

namespace DiskCover.TwentyTwo.Circuit
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α : Type} [Fintype α] (S : Finset α) (E : α → α → Prop) (W : α → α → ℝ)
def cost (x : ℕ → α) (n : ℕ) := ∑ i ∈ range n, W (x i) (x (i+1))
def simple (x : ℕ → α) (n : ℕ) :=
  (∀ i < n, x i ∈ S) ∧ (∀ i < n, ∀ j < n, x i = x j → i=j)
def path (v : α) (x : ℕ → α) (n : ℕ) :=
  simple S x (n+1) ∧ x n = v ∧ ∀ i < n, E (x i) (x (i+1))
def values (v : α) := { r : ℝ | ∃ x n, path S E v x n ∧ cost W x n = r }

omit [Fintype α] in
theorem bounded {S : Finset α} {x : ℕ → α} {n} (h : simple S x n) : n ≤ S.card := by
  rw [← card_range n]
  exact card_le_card_of_injOn x (fun i m => h.1 _ (mem_range.mp m))
    (fun i m j k => h.2 _ (mem_range.mp m) _ (mem_range.mp k))

theorem finiteCost (n : ℕ) : (Set.range (fun x : ℕ → α => cost W x n)).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton (0:ℝ)).subset (by rintro _ ⟨x,rfl⟩;simp [cost])
  | succ n ih =>
    have u := ih.prod (Set.finite_range (fun p : α × α => W p.1 p.2))
    refine (u.image (fun p => p.1+p.2)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(cost W x n,W (x n) (x (n+1))),⟨⟨x,rfl⟩,⟨(x n,x (n+1)),rfl⟩⟩,
      by simp [cost,sum_range_succ]⟩

theorem longest (v : α) : ∃ w : ℝ, v ∈ S → w ∈ values S E W v ∧
    ∀ x n, path S E v x n → cost W x n ≤ w := by
  classical
  by_cases m : v ∈ S
  · have fin : (values S E W v).Finite := by
      refine ((Set.finite_Iic S.card).biUnion (t:=fun n =>
        Set.range (fun x : ℕ → α => cost W x n)) (fun i _ => finiteCost W i)).subset ?_
      rintro _ ⟨x,n,h,rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨n,le_trans (Nat.le_succ _) (bounded h.1),x,rfl⟩
    have n : (0:ℝ) ∈ values S E W v :=
      ⟨fun _ => v,0,by simp [path,simple,m],by simp [cost]⟩
    obtain ⟨w,h,t⟩ := exists_max_image _ id ⟨_,fin.mem_toFinset.mpr n⟩
    exact ⟨w,fun _ => ⟨fin.mem_toFinset.mp h,fun x n p =>
      t _ (fin.mem_toFinset.mpr ⟨x,n,p,rfl⟩)⟩⟩
  exact ⟨0,fun h => (m h).elim⟩

theorem positive (ends : ∀ a b, E a b → a ∈ S ∧ b ∈ S)
    (obstruct : ∀ f : α → ℝ, ∃ a b, E a b ∧ f b < f a+W a b) :
    ∃ x n, 0 < n ∧ n ≤ S.card ∧ simple S x n ∧ x n=x 0 ∧
      (∀ i < n, E (x i) (x (i+1))) ∧ 0 < cost W x n := by
  choose f best using longest S E W
  obtain ⟨a,b,h,l⟩ := obstruct f
  obtain ⟨ma,mb⟩ := ends a b h
  obtain ⟨x,n,⟨s,xa,adj⟩,t⟩ := (best a ma).1
  let y := fun i => if i ≤ n then x i else b
  have pre (i) (hi : i ≤ n) : y i = x i := ite_eq_left hi
  have last : y (n+1)=b := ite_eq_right (by omega)
  have walk (i) (hi : i < n+1) : E (y i) (y (i+1)) := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with r|rfl
    · rw [pre i (by omega),pre _ r]; exact adj _ r
    rwa [pre _ le_rfl,last,xa]
  have increase : f b < cost W y (n+1) := by
    have eq (i) (hi : i ∈ range n) : W (y i) (y (i+1))= W (x i) (x (i+1)) := by
      have p := mem_range.mp hi
      rw [pre _ (by omega),pre _ p]
    rw [cost,sum_range_succ,sum_congr rfl eq,pre n le_rfl,last,xa]
    rwa [← t] at l
  have occurs : ∃ j ≤ n, x j=b := by
    by_contra! no
    apply increase.not_ge
    apply (best b mb).2
    refine ⟨⟨?_,?_⟩,last,walk⟩
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k|rfl
      · rw [pre i (by omega)]; exact s.1 _ k
      rwa [last]
    intro i hi j hj e
    unfold y at e
    split_ifs at e <;> first | exact s.2 i (by omega) j (by omega) e | grind
  obtain ⟨j,hj,e⟩ := occurs
  have k : cost W y j ≤ f b := by
    apply (best b mb).2
    refine ⟨⟨?_,?_⟩,(pre j hj).trans e,fun i hi => walk i (by omega)⟩
    · intro i hi;rw [pre i (by omega)];exact s.1 _ (by omega)
    intro i hi u hu p
    rw [pre i (by omega),pre u (by omega)] at p
    exact s.2 _ (by omega) _ (by omega) p
  let m := n+1-j
  let z := fun i => y (j+i)
  have q : simple S z m := by
    dsimp only [simple,m,z]
    constructor
    · intro i hi;rw [pre (j+i) (by omega)];exact s.1 _ (by omega)
    intro i hi u hu p
    rw [pre (j+i) (by omega),pre (j+u) (by omega)] at p
    exact Nat.add_left_cancel (s.2 _ (by omega) _ (by omega) p)
  have jm : j+m=n+1 := by unfold m;omega
  refine ⟨z,m,by omega,bounded q,q,?_,?_,?_⟩
  · simp [z,jm,last,pre j hj,e]
  · intro i hi
    unfold z
    rw [← add_assoc]
    exact walk _ (by omega)
  rw [← jm,cost,sum_range_add] at increase
  unfold cost at k ⊢
  simp only [z,← add_assoc]
  linarith only [increase,k]

end
end DiskCover.TwentyTwo.Circuit
