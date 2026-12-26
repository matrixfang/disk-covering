import DiskCovering.N21.Lower.Confined21
namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid DiskCover.AngleDag Real
set_option maxHeartbeats 1600000

theorem boundary_near {a b : ℝ} {p : P} (lo : d p (Plantri.pt b) ≤ 1/1000000)
    (h : |a-b| ≤ 76000*Grid.unit) : d p (Plantri.pt a) ≤ 1/400 := by
  have hab : |a-b| ≤ 49/1000 := by unfold Grid.unit at h; linarith [pi_lt_d2]
  have m := Real.abs_sin_le_abs (x:=(a-b)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at m
  have v := sq_le_sq.mpr (m.trans (by linarith : |a-b| / 2 ≤ |(49/2000:ℝ)|))
  have c := cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2) = a-b by ring] at c
  have l := chord_length b (a-b)
  rw [show b+(a-b) = a by ring] at l
  have u : d (Plantri.pt b) (Plantri.pt a) ≤ (49/1000:ℝ)^2 := by
    linarith [sin_sq_add_cos_sq ((a-b)/2)]
  unfold d at *
  linarith [sq_nonneg (49*(p.1-(Plantri.pt b).1)-((Plantri.pt b).1-(Plantri.pt a).1)),
    sq_nonneg (49*(p.2-(Plantri.pt b).2)-((Plantri.pt b).2-(Plantri.pt a).2))]

def angleIndex (i : Fin 13) : ℤ :=
  ([0,775537,1582266,2322115,3146349,3823668,4659170,5340830,6176332,6853651,
    7677885,8417734,9224463] : List ℤ)[i.val]?.getD 0

theorem reference (i : Fin 13) : ref i = (angleIndex i : ℝ)*Grid.unit := by
  fin_cases i <;> norm_num [ref,angleIndex]

def checks (i : Fin 13) : Bool :=
  i == 0 || ((Tight13.zone.any fun e => decide (e.src=0 ∧ e.dst=i.val ∧
    e.cost ≤ angleIndex i + 76000)) && (Tight13.zone.any fun e =>
    decide (e.src=i.val ∧ e.dst=0 ∧ e.cost ≤ 76000-angleIndex i)))

theorem confined_angle {θ : ℕ → ℝ} (zone : ∀ e ∈ Tight13.zone, Holds θ e)
    (i : Fin 13) : |θ i - θ 0 - ref i| ≤ 76000*Grid.unit := by
  have ok : ∀ j : Fin 13, checks j = true := by decide +kernel
  have a := ok i
  simp only [checks,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] at a
  rw [reference]
  have pos : 0 ≤ Grid.unit := by unfold Grid.unit; positivity
  rcases a with rfl|⟨⟨e,m,r,t,up⟩,⟨f,k,v,w,lo⟩⟩
  · change |θ 0 - θ 0 - ((0:ℤ):ℝ)*Grid.unit| ≤ 76000*Grid.unit
    norm_num; positivity
  have u := zone e m
  have l := zone f k
  unfold Holds B at u l
  rw [r,t] at u
  rw [v,w] at l
  have hu : (e.cost:ℝ) ≤ (angleIndex i:ℝ)+76000 := by exact_mod_cast up
  have hl : (f.cost:ℝ) ≤ 76000-(angleIndex i:ℝ) := by exact_mod_cast lo
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hu pos,mul_le_mul_of_nonneg_right hl pos]

theorem aligned21 {θ : ℕ → ℝ} (zone : ∀ e ∈ Tight13.zone, Holds θ e)
    (i : Fin 13) : d (corners solution i) (Plantri.pt (θ i - θ 0)) ≤ 1/400 := by
  apply boundary_near _ (confined_angle zone i)
  fin_cases i
  · exact along0 root
  · exact along1 root
  · exact along2 root
  · exact along3 root
  · exact along4 root
  · exact along5 root
  · exact along6 root
  · exact along7 root
  · exact along8 root
  · exact along9 root
  · exact along10 root
  · exact along11 root
  · exact along12 root

#print axioms aligned21
end Cover21
