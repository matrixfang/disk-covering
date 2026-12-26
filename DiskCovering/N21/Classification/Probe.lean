import DiskCovering.N21.Classification.Rim21
namespace DiskCover.Probe
abbrev I := ℤ × ℤ
abbrev N : ℤ := 100000000
abbrev T : ℤ := 55420000

def delta (p q : I) := (p.1-q.1)^2+(p.2-q.2)^2
def Hit (x : P) (p : I) := d (p.1,p.2) x ≤ (T:ℝ)^2

def Valid (l h : ℤ) (p : I) :=
  p.1^2+p.2^2 ≤ N^2 ∧ T^2 < (max (max (l-p.1) (p.1-h)) 0)^2+p.2^2
instance (l h : ℤ) (p : I) : Decidable (Valid l h p) := by unfold Valid; infer_instance

theorem miss {l h : ℤ} {p : I} {a : ℝ} (v : Valid l h p) (lo : l ≤ a) (hi : a ≤ h) :
    ¬ Hit (a,0) p := by
  have k : (T:ℝ)^2 < (max (max ((l:ℝ)-p.1) ((p.1:ℝ)-h)) 0)^2+(p.2:ℝ)^2 := by
    exact_mod_cast v.2
  intro hit
  simp only [Hit,d,sub_zero] at hit
  rw [max_def,max_def] at k
  split_ifs at k <;> nlinarith

def Clash (p q r : I) (a b c : ℕ) : Prop :=
  ((a:ℤ)+b+c)^2*T^2 < a*(b:ℤ)*delta p q + a*(c:ℤ)*delta p r + b*(c:ℤ)*delta q r
instance (p q r : I) (a b c : ℕ) : Decidable (Clash p q r a b c) := by
  unfold Clash; infer_instance

set_option maxHeartbeats 2000000 in
theorem clash {x : P} {p q r : I} (u : Hit x p) (v : Hit x q) (w : Hit x r)
    (a b c : ℕ) (bad : Clash p q r a b c) : False := by
  have k : ((a:ℝ)+b+c)^2*(T:ℝ)^2 <
      a*(b:ℝ)*(((p.1:ℝ)-q.1)^2+((p.2:ℝ)-q.2)^2) +
      a*(c:ℝ)*(((p.1:ℝ)-r.1)^2+((p.2:ℝ)-r.2)^2) +
      b*(c:ℝ)*(((q.1:ℝ)-r.1)^2+((q.2:ℝ)-r.2)^2) := by
    unfold Clash delta at bad
    exact_mod_cast bad
  unfold Hit d at u v w
  linarith only [k,
    mul_le_mul_of_nonneg_left u (show 0 ≤ (a:ℝ)*(a+b+c) by positivity),
    mul_le_mul_of_nonneg_left v (show 0 ≤ (b:ℝ)*(a+b+c) by positivity),
    mul_le_mul_of_nonneg_left w (show 0 ≤ (c:ℝ)*(a+b+c) by positivity),
    sq_nonneg (a*((p.1:ℝ)-x.1)+b*((q.1:ℝ)-x.1)+c*((r.1:ℝ)-x.1)),
    sq_nonneg (a*((p.2:ℝ)-x.2)+b*((q.2:ℝ)-x.2)+c*((r.2:ℝ)-x.2))]

def Cover (l h : ℤ) (z : Layout 5) := ∀ p, Valid l h p → ∃ i, Hit (z i) p

theorem split5 {l h : ℤ} {z : Layout 5} (cover : Cover l h z) (p : I) (v : Valid l h p)
    (a : Hit (z 0) p → False) (b : Hit (z 1) p → False) (c : Hit (z 2) p → False)
    (d : Hit (z 3) p → False) (e : Hit (z 4) p → False) : False := by
  obtain ⟨i,u⟩ := cover p v
  have k : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl
  · exact a u
  · exact b u
  · exact c u
  · exact d u
  exact e u

#print axioms clash
end DiskCover.Probe
