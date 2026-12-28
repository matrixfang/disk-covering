import DiskCovering.N22.Classification.Lift14

namespace DiskCover.TwentyTwo.Annulus.Band.Lap
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s}
  {n : ℕ} {x o : ℕ → Label} (L : A.Lap n x o)
include L

theorem distant {i j} (le : i ≤ j) (v : j ≤ n) (d : j ≤ i+4) (h : n+i ≤ j+4)
    {a} (ha : a ∈ A.D.B) (p : edge g a (x i)) (q : edge g a (x j)) : False := by
  have e := L.same i j (le.trans v) v ha p q 0 (by simpa using L.cap i j le v d)
  simp only [Int.cast_zero,zero_mul,add_zero] at e
  linarith only [e.1,L.lower i j le v h,up]

theorem adjacent {i j} (u : i < j) (v : j < n) (e : o i=o j) :
    j=i+1 ∨ i=0 ∧ j+1=n := by
  have t := L.size
  have p := L.faces i (u.trans v)
  have q := L.faces j v
  rw [← e] at q
  by_contra! no
  have l : i+2 ≤ j := by omega
  have r : j ≤ i+5 := by omega
  rcases l.eq_or_lt with a|a
  · exact L.distant (by omega : i ≤ j+1) v (by omega) (by omega) p.out p.edges.1 q.edges.2
  rcases r.eq_or_lt with b|b
  · exact L.distant (by omega : i+1 ≤ j) v.le (by omega) (by omega) p.out p.edges.2 q.edges.1
  exact L.distant u.le v.le (by omega) (by omega) p.out p.edges.1 q.edges.1

theorem pairPrice {i j} (u : i < j) (v : j < n) (e : o i=o j) :
    3*A.jump (x i) (x (i+1))+3*A.jump (x j) (x (j+1)) ≤
      6580000*U+5*loss A.D (o i) := by
  have p := L.faces i (u.trans v)
  have q := L.faces j v
  rw [← e] at q
  rcases L.adjacent u v e with rfl|⟨rfl,f⟩
  · have h := L.same i (i+1+1) (by omega) v p.out p.edges.1 q.edges.2 0
      (by simpa using L.cap i (i+1+1) (by omega) v (by omega))
    rw [add,add] at h
    norm_num at h
    linarith only [h.2]
  have k : walk A x 1-walk A x j+(1:ℤ)*(2*π) ≤ 6864000*U := by
    have t := (abs_le.mp p.bound.2.1).2
    have l := (abs_le.mp q.bound.2.1).2
    have m := L.once
    rw [← f,add] at m
    rw [add,start,Int.cast_one]
    linarith only [t,l,m,up]
  have h := (L.same j 1 v.le (by omega) p.out q.edges.1 p.edges.2 1 k).2
  have m := L.once
  rw [← f,add] at m
  rw [add,start,Int.cast_one] at h
  linarith only [h,m]

omit L in
def spare (A : Band g z s) (x o : ℕ → Label) (n : ℕ) (a : Label) :=
  5*loss A.D a - ∑ i ∈ range n with o i=a, (3*A.jump (x i) (x (i+1))-3970000*U)

theorem paid (a : Label) (ha : a ∈ A.D.B) :
    0 ≤ spare A x o n a ∧
    (∀ i j, i < j → j < n → o i=a → o j=a → 1360000*U ≤ spare A x o n a) := by
  by_cases dup : ∃ i j, i < j ∧ j < n ∧ o i=a ∧ o j=a
  · obtain ⟨i,j,u,v,rfl,t⟩ := dup
    have e : (range n).filter (fun k => o k=o i) = {i,j} := by
      ext k
      simp only [mem_filter,mem_range,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,p⟩
        have f := L.adjacent u v t.symm
        have l := L.six
        by_cases q : k < i
        · have := L.adjacent q (u.trans v) p
          have := L.adjacent (q.trans u) v (p.trans t.symm)
          omega
        by_cases r : j < k
        · have := L.adjacent r h (t.trans p.symm)
          have := L.adjacent (u.trans r) h p.symm
          omega
        by_contra! w
        have := L.adjacent (by omega : i < k) h p.symm
        have := L.adjacent (by omega : k < j) v (p.trans t.symm)
        omega
      rintro (rfl|rfl)
      · exact ⟨u.trans v,rfl⟩
      exact ⟨v,t⟩
    have h : 1360000*U ≤ spare A x o n (o i) := by
      unfold spare
      rw [e,sum_insert (by simpa using u.ne : i ∉ ({j} : Finset _)),sum_singleton]
      linarith only [L.pairPrice u v t.symm]
    exact ⟨by linarith only [h,up],fun _ _ _ _ _ _ => h⟩
  refine ⟨?_,fun i j h k p q => (dup ⟨i,j,h,k,p,q⟩).elim⟩
  unfold spare
  by_cases has : ∃ i < n, o i=a
  · obtain ⟨i,h,rfl⟩ := has
    have e : (range n).filter (fun k => o k=o i) = {i} := by
      ext k
      simp only [mem_filter,mem_range,mem_singleton]
      constructor
      · rintro ⟨r,p⟩
        rcases lt_trichotomy i k with q|q|q
        · exact (dup ⟨i,k,q,r,rfl,p⟩).elim
        · exact q.symm
        exact (dup ⟨k,i,q,h,p,rfl⟩).elim
      rintro rfl
      exact ⟨h,rfl⟩
    rw [e,sum_singleton]
    linarith only [(L.faces i h).bound.2.2]
  have e : (range n).filter (fun k => o k=a) = ∅ := by
    ext k
    simp only [mem_filter,mem_range,notMem_empty,iff_false]
    exact fun p => has ⟨k,p⟩
  rw [e,sum_empty]
  linarith only [Center.pos A.D a ha]

theorem distinct : n = 7 ∧ Set.InjOn o ↑(range n) := by
  have f : ∀ i ∈ range n, o i ∈ A.D.B := fun i m => (L.faces i (mem_range.mp m)).out
  have s : ∑ a ∈ A.D.B, loss A.D a = 705140*U := by
    unfold loss M
    rw [sum_sub_distrib,sum_const,A.D.total,A.card,nsmul_eq_mul]
    push_cast
    linarith only [cycle]
  have t : ∑ a ∈ A.D.B, spare A x o n a =
      5*(705140*U)-(3*(2*π)-n*(3970000*U)) := by
    unfold spare
    rw [sum_sub_distrib,← mul_sum,s,sum_fiberwise_of_maps_to f,sum_sub_distrib,
      ← mul_sum,sum_const,card_range,nsmul_eq_mul]
    have e := L.once
    unfold walk Circuit.cost at e
    rw [e]
  have z := sum_nonneg (fun i h => (L.paid i h).1)
  have e : n=7 := by
    by_contra g
    have k : (n:ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by have := L.size;omega)
    linarith only [z,t,mul_le_mul_of_nonneg_right k up.le,up,cycle]
  conv_rhs at t => rw [e]
  push_cast at t
  have bad (i j : ℕ) (h : i < j) (m : j < n) (l : o i=o j) : False := by
    have u := f j (mem_range.mpr m)
    have r := (L.paid _ u).2 _ _ h m l rfl
    have p := single_le_sum (fun i a => (L.paid i a).1) u
    linarith only [t,p,r,up,cycle]
  refine ⟨e,?_⟩
  intro i hi j hj q
  rcases lt_trichotomy i j with h|h|h
  · exact (bad i j h (mem_range.mp hj) q).elim
  · exact h
  exact (bad j i h (mem_range.mp hi) q.symm).elim
end
end DiskCover.TwentyTwo.Annulus.Band.Lap
