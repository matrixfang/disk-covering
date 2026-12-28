import DiskCovering.N22.Classification.Heptagon14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center Winding
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

theorem endpoint {t y : ℝ} (i : I) (ht : 0 ≤ t) (h : Polar.Hit t (A.D.r (T.q i)) (y-A.D.φ (T.q i))) :
    let u := |Winding.turn (A.D.φ (T.q i)-y)|
    u ≤ 2000000*U ∧ ∃ a b, Price (A.D.r (T.q i)) a b ∧ a*U+b*U+2*u ≤ 7275000*U := by
  obtain ⟨_,_,l,r⟩ := spec (A.D.φ (T.q i)-y)
  have m := abs_le.mpr ⟨l,r.le⟩
  rw [← neg_sub] at h
  have p := absTurn h
  have q : Polar.Hit (A.D.r (T.q i)) t |Winding.turn (A.D.φ (T.q i)-y)| := by
    unfold Polar.Hit at *
    linarith only [p]
  have f := boundAny q ht (T.high i) m (by have := up;positivity)
    (cosBound 2000000 309017000 (by decide +kernel)) (by norm_num)
  norm_num only [Int.cast_ofNat] at f
  exact ⟨f,endPrice (T.high i) ht m q⟩

theorem chord (i : I) (e : edge g (T.q 0) (T.q i)) (d : ℝ) (hi : d ≤ 5148000*U)
    (k : ℤ) (eq : d = A.D.φ (T.q i)-A.D.φ (T.q 0)-k*(2*π)) :
    ∃ a b c f, Price (A.D.r (T.q 0)) a b ∧ Price (A.D.r (T.q i)) c f ∧
      a*U+b*U+c*U+f*U+2*d ≤ 14550000*U := by
  have w := edge_distance A.wit e
  let m : P := (((z (T.q 0)).1+(z (T.q i)).1)/2, ((z (T.q 0)).2+(z (T.q i)).2)/2)
  obtain ⟨t,y,p,_,_,u,v⟩ := liftPolar m R 0 (by norm_num [R])
  have l : DiskCover.d m (z (T.q 0)) ≤ s := by
    simp only [DiskCover.d,m] at w ⊢
    linarith only [w]
  have r : DiskCover.d m (z (T.q i)) ≤ s := by
    simp only [DiskCover.d,m] at w ⊢
    linarith only [w]
  obtain ⟨x,a,b,h₁,c₁⟩ := T.endpoint 0 p (A.scaled u v l)
  obtain ⟨z',c,f,h₂,c₂⟩ := T.endpoint i p (A.scaled u v r)
  obtain ⟨j,α,_⟩ := spec (A.D.φ (T.q 0)-y)
  obtain ⟨q,β,_⟩ := spec (A.D.φ (T.q i)-y)
  rw [zsmul_eq_mul] at α β
  have neg : q-j-k ≤ 0 := by
    by_contra! h
    have h' : (1:ℝ) ≤ ↑(q-j-k) := by exact_mod_cast (show 1 ≤ q-j-k by omega)
    push_cast at h'
    linarith only [eq,α,β,hi,abs_le.mp x,abs_le.mp z',mul_le_mul_of_nonneg_right h' pi_pos.le,
      Polar.cycle,up]
  have neg' : (↑(q-j-k):ℝ) ≤ 0 := by exact_mod_cast neg
  push_cast at neg'
  exact ⟨a,b,c,f,h₁,h₂,by
    linarith only [c₁,c₂,eq,α,β,mul_nonpos_of_nonpos_of_nonneg neg' pi_pos.le,
      neg_le_abs (Winding.turn (A.D.φ (T.q 0)-y)),le_abs_self (Winding.turn (A.D.φ (T.q i)-y))]⟩

theorem chordTwo (e : edge g (T.q 0) (T.q 2)) : False := by
  obtain ⟨i,h⟩ := (T.face 0).uniqueLift
  obtain ⟨j,k⟩ := (T.face 1).uniqueLift
  obtain ⟨a,b,c,f,l,r,h₁⟩ := T.chord 2 e (T.gap 0+T.gap 1)
    (by linarith only [T.cap 0,T.cap 1,up]) (i+j) (by
      rw [Int.cast_add]
      change T.gap 0 = A.D.φ (T.q 1)-A.D.φ (T.q 0)-i*(2*π) at h
      change T.gap 1 = A.D.φ (T.q 2)-A.D.φ (T.q 1)-j*(2*π) at k
      linarith only [h,k])
  have u := (l (T.gap 6) (T.bill 6) (T.face 6).offers.2).1
  have v := (l (T.gap 0) (T.bill 0) (T.face 0).offers.1).2
  have w := (r (T.gap 1) (T.bill 1) (T.face 1).offers.2).2
  have t := (r (T.gap 2) (T.bill 2) (T.face 2).offers.1).1
  linarith only [u,v,w,t,h₁,T.paid 3,T.paid 4,T.paid 5,T.totalGap,T.totalBill,Polar.cycle,up]

theorem chordThree (e : edge g (T.q 0) (T.q 3)) : False := by
  obtain ⟨i,h⟩ := (T.face 0).uniqueLift
  obtain ⟨j,k⟩ := (T.face 1).uniqueLift
  obtain ⟨m,p⟩ := (T.face 2).uniqueLift
  obtain ⟨a,b,c,f,l,r,h₁⟩ := T.chord 3 e (T.gap 0+T.gap 1+T.gap 2)
    (by linarith only [T.cap 0,T.cap 1,T.cap 2]) (i+j+m) (by
      rw [Int.cast_add,Int.cast_add]
      change T.gap 0 = A.D.φ (T.q 1)-A.D.φ (T.q 0)-i*(2*π) at h
      change T.gap 1 = A.D.φ (T.q 2)-A.D.φ (T.q 1)-j*(2*π) at k
      change T.gap 2 = A.D.φ (T.q 3)-A.D.φ (T.q 2)-m*(2*π) at p
      linarith only [h,k,p])
  have u := (l (T.gap 6) (T.bill 6) (T.face 6).offers.2).1
  have v := (l (T.gap 0) (T.bill 0) (T.face 0).offers.1).2
  have w := (r (T.gap 2) (T.bill 2) (T.face 2).offers.2).2
  have t := (r (T.gap 3) (T.bill 3) (T.face 3).offers.1).1
  have n : 0 ≤ T.bill 1 := Center.pos A.D _ (T.face 1).out
  linarith only [u,v,w,t,h₁,T.cap 1,n,T.paid 4,T.paid 5,T.totalGap,T.totalBill,Polar.cycle,up]

theorem noChord (i j : I) (e : edge g (T.q i) (T.q j)) (ne : i ≠ j) :
    i+1=j ∨ j+1=i := by
  have rev : edge g (T.q j) (T.q i) := by
    obtain ⟨f,m,h,k⟩ := e
    exact ⟨f,m,k,h⟩
  have two (a) : ¬edge g (T.q a) (T.q (a+2)) := by
    simpa [turnBy] using (T.turnBy a).chordTwo
  have three (a) : ¬edge g (T.q a) (T.q (a+3)) := by
    simpa [turnBy] using (T.turnBy a).chordThree
  have cases : ∀ a b : I, a=b ∨ a+1=b ∨ b+1=a ∨ a+2=b ∨ b+2=a ∨ a+3=b ∨ b+3=a := by decide
  rcases cases i j with h|h|h|h|h|h|h
  · contradiction
  · exact .inl h
  · exact .inr h
  · exact (two i (by rwa [h])).elim
  · exact (two j (by rwa [h])).elim
  · exact (three i (by rwa [h])).elim
  exact (three j (by rwa [h])).elim
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
