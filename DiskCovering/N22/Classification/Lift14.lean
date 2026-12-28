import DiskCovering.N22.Classification.Support14

namespace DiskCover.TwentyTwo.Annulus.Band.Lap
open Real Plantri Finset Polar Polar.Center Winding
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s}
  {n : ℕ} {x o : ℕ → Label} (L : A.Lap n x o)
abbrev walk (A : Band g z s) (x : ℕ → Label) := Circuit.cost A.jump x

theorem add (i) : walk A x (i+1) = walk A x i + A.jump (x i) (x (i+1)) :=
  sum_range_succ _ _
theorem start : walk A x 0 = 0 := by simp [walk,Circuit.cost]

include L
theorem lift (i) (h : i ≤ n) : ∃ k : ℤ,
    walk A x i = A.D.φ (x i)-A.D.φ (x 0)-k*(2*π) := by
  induction i with
  | zero => exact ⟨0,by simp [start]⟩
  | succ i ih =>
    obtain ⟨l,e⟩ := ih (by omega)
    obtain ⟨m,p⟩ := (L.faces i h).uniqueLift
    exact ⟨l+m,by rw [add,e,p,Int.cast_add];ring⟩
theorem bound (i j) (le : i ≤ j) (m : j ≤ n) :
    walk A x j - walk A x i ≤ (j-i:ℝ)*(1716000*U) := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [add]
    push_cast
    linarith only [ih (by omega),(abs_le.mp (L.faces j m).bound.2.1).2]
theorem cap (i j) (le : i ≤ j) (m : j ≤ n) (steps : j ≤ i+4) :
    walk A x j - walk A x i ≤ 6864000*U := by
  have h : (j:ℝ) ≤ i+4 := by exact_mod_cast steps
  linarith only [L.bound i j le m,mul_le_mul_of_nonneg_right h up.le]

theorem once : walk A x n = 2*π := by
  obtain ⟨k,e⟩ := L.lift n le_rfl
  rw [L.wrap] at e
  have p : 0 < walk A x n := L.positive
  have q : (n:ℝ) ≤ 7 := by exact_mod_cast L.size
  have b := L.bound 0 n (Nat.zero_le _) le_rfl
  rw [start,Nat.cast_zero] at b
  have l : k < 0 := by
    by_contra! h
    have h' : (0:ℝ) ≤ k := by exact_mod_cast h
    linarith only [e,p,mul_nonneg h' pi_pos.le]
  have u : -2 < k := by
    by_contra! h
    have h' : (k:ℝ) ≤ -2 := by exact_mod_cast h
    linarith only [e,b,mul_le_mul_of_nonneg_right h' pi_pos.le,
      mul_le_mul_of_nonneg_right q up.le,cycle,up]
  rw [show k = -1 by omega] at e
  push_cast at e
  linarith
theorem six : 6 ≤ n := by
  by_contra! h
  have q : (n:ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
  have b := L.bound 0 n (Nat.zero_le _) le_rfl
  rw [start,L.once,Nat.cast_zero] at b
  linarith only [b,mul_le_mul_of_nonneg_right q up.le,cycle,up]

theorem lower (i j) (le : i ≤ j) (m : j ≤ n) (steps : n+i ≤ j+4) :
    3136000*U ≤ walk A x j - walk A x i := by
  have h : (n:ℝ)+i ≤ j+4 := by exact_mod_cast steps
  have b := L.bound 0 i (Nat.zero_le _) (le.trans m)
  have c := L.bound j n m le_rfl
  rw [start,Nat.cast_zero] at b
  rw [L.once] at c
  linarith only [b,c,mul_le_mul_of_nonneg_right h up.le,cycle]

theorem same (i j : ℕ) (u : i ≤ n) (v : j ≤ n) {a} (ha : a ∈ A.D.B)
    (p : edge g a (x i)) (q : edge g a (x j)) (t : ℤ)
    (hi : walk A x j-walk A x i+t*(2*π) ≤ 6864000*U) :
    walk A x j-walk A x i+t*(2*π) ≤ 2380000*U ∧
    3*(walk A x j-walk A x i+t*(2*π)) ≤ 6580000*U+5*loss A.D a := by
  obtain ⟨l,e⟩ := L.lift i u
  obtain ⟨m,f⟩ := L.lift j v
  obtain ⟨k,w,_⟩ := spec (A.D.φ (x i)-A.D.φ a)
  obtain ⟨r,y,_⟩ := spec (A.D.φ (x j)-A.D.φ a)
  rw [zsmul_eq_mul] at w y
  have c := A.shadow ha p
  have d := A.shadow ha q
  dsimp only at c d
  have x₁ := abs_le.mp c.1
  have x₂ := abs_le.mp d.1
  have z : l-m+t+r-k ≤ 0 := by
    by_contra! h
    have h' : (1:ℝ) ≤ ↑(l-m+t+r-k) := by exact_mod_cast (show 1 ≤ l-m+t+r-k by omega)
    push_cast at h'
    linarith only [e,f,w,y,hi,x₁,x₂,mul_le_mul_of_nonneg_right h' pi_pos.le,cycle,up]
  have z' : (↑(l-m+t+r-k):ℝ) ≤ 0 := by exact_mod_cast z
  push_cast at z'
  have z'' := mul_nonpos_of_nonpos_of_nonneg z' pi_pos.le
  constructor
  · linarith only [e,f,w,y,x₁,x₂,z'']
  linarith only [e,f,w,y,c.2,d.2,z'',neg_le_abs (Winding.turn (A.D.φ (x i)-A.D.φ a)),
    le_abs_self (Winding.turn (A.D.φ (x j)-A.D.φ a))]

end
end DiskCover.TwentyTwo.Annulus.Band.Lap
