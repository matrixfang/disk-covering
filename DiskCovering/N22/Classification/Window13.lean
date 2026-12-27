import DiskCovering.N22.Classification.Orbit22

namespace DiskCover.TwentyTwo
open TwentyOne Plantri Real
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {u : ℕ → Fin 22} {θ : ℕ → ℝ}
set_option maxHeartbeats 1500000

def Window (g : Mesh 22) (u : ℕ → Fin 22) (i : ℕ) :=
  ∃ v, edge g (u i) v ∧ edge g (u ((i+3)%13)) v

theorem four (w : Witness g z s) (lt : s < cutoff) (a : Arcs z s 13 u θ)
    {i : ℕ} (hi : i+4 ≤ 13) {v : Fin 22}
    (e : edge g (u i) v) (f : edge g (u (i+3)) v) :
    θ (i+4)-θ i ≤ 2747000*Grid.unit := by
  obtain ⟨x,b⟩ := a i (by omega)
  obtain ⟨y,c⟩ := a (i+3) hi
  have l := span_sum span22 lt a (show i ≤ i+4 by omega) hi
  norm_num [arc22,Grid.unit] at l
  exact (costs (by linarith [pi_pos]) lt (b _ ⟨le_rfl,x⟩) (c _ ⟨y,le_rfl⟩) w).2 v e f

theorem twoWindows (w : Witness g z s) (lt : s < cutoff) (a : Arcs z s 13 u θ)
    (lap : θ 13 = θ 0+2*π) {i k : ℕ} (hi : i < 13) (lo : 4 ≤ k) (up : k ≤ 9)
    (x : Window g u i) (y : Window g u ((i+k)%13)) : False := by
  obtain ⟨φ,b,q⟩ := shift a lap hi
  obtain ⟨v,e,f⟩ := x
  obtain ⟨t,r,h⟩ := y
  rw [Nat.mod_add_mod,Nat.add_assoc] at h
  have p := four w lt b (i:=0) (by decide) (v:=v) (by simpa [Nat.mod_eq_of_lt hi]) f
  have z' := four w lt b (i:=k) (by omega) r h
  have l := span_sum span22 lt b lo (by omega)
  have m := span_sum span22 lt b (show k+4 ≤ 13 by omega) le_rfl
  norm_num [arc22,Grid.unit] at l m p z'
  linarith [pi_pos]

theorem originWindow (w : Witness g z s) (lt : s < cutoff) (a : Arcs z s 13 u θ)
    (lap : θ 13 = θ 0+2*π) {i k : ℕ} (hi : i < 13) (lo : 4 ≤ k) (up : k < 13)
    (x : Window g u i) {v : Fin 22} (c : d (0,0) (z v) ≤ s)
    (adj : edge g (u ((i+k)%13)) v) : False := by
  obtain ⟨φ,b,q⟩ := shift a lap hi
  obtain ⟨t,e,f⟩ := x
  have p := four w lt b (i:=0) (by decide) (v:=t) (by simpa [Nat.mod_eq_of_lt hi]) f
  have l := span_sum span22 lt b lo up.le
  have m := span_sum span22 lt b (show k+1 ≤ 13 by omega) le_rfl
  obtain ⟨ord,h⟩ := b k up
  have j := span_sum span22 lt b (Nat.le_succ k) up
  norm_num [arc22,Grid.unit] at j
  have r := originStep (by linarith [pi_pos]) lt (h _ ⟨le_rfl,ord⟩) (h _ ⟨ord,le_rfl⟩) w c adj
  norm_num [arc22,Grid.unit] at l m p r
  linarith [pi_pos]

end DiskCover.TwentyTwo
