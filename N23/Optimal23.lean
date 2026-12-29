import Final23
import Complete23
namespace Cover23
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid DiskCover.AngleDag Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
noncomputable def angleIndex (i : Fin 15) : ℤ :=
  ([0, 426806, 1148535, 1870265, 2297071, 3072014, 3657882, 4436424, 5054343, 5832090, 6464981, 7242728, 7860646, 8639188, 9225056] : List ℤ)[i.val]?.getD 0

theorem reference (i : Fin 15) : ref i = (angleIndex i : ℝ)*Grid.unit := by
  fin_cases i <;> norm_num [ref,angleIndex]

noncomputable def checks (i : Fin 15) : Bool :=
  i == 0 || ((Tight23.zone.any fun e => decide (e.src=0 ∧ e.dst=i.val ∧
    e.cost ≤ angleIndex i + 74000)) && (Tight23.zone.any fun e =>
    decide (e.src=i.val ∧ e.dst=0 ∧ e.cost ≤ 74000-angleIndex i)))

theorem confined_angle {θ : ℕ → ℝ} (zone : ∀ e ∈ Tight23.zone, Holds θ e)
    (i : Fin 15) : |θ i - θ 0 - ref i| ≤ 74000*Grid.unit := by
  have ok : ∀ j : Fin 15, checks j = true := by decide +kernel
  have a := ok i
  simp only [checks,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] at a
  rw [reference]
  have pos : 0 ≤ Grid.unit := by unfold Grid.unit; positivity
  rcases a with rfl|⟨⟨e,m,r,t,up⟩,⟨f,k,v,w,lo⟩⟩
  · change |θ 0 - θ 0 - ((0:ℤ):ℝ)*Grid.unit| ≤ 74000*Grid.unit
    norm_num; positivity
  have u := zone e m
  have l := zone f k
  unfold Holds B at u l
  rw [r,t] at u
  rw [v,w] at l
  have hu : (e.cost:ℝ) ≤ (angleIndex i:ℝ)+74000 := by exact_mod_cast up
  have hl : (f.cost:ℝ) ≤ 74000-(angleIndex i:ℝ) := by exact_mod_cast lo
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hu pos,mul_le_mul_of_nonneg_right hl pos]


theorem allConfined : Confines := by
  intro n z u θ s lt a lap m i
  exact confined_angle (Tight23.confined lt a lap m) i

theorem optimal23 : IsLeast Independent23.radii candidate :=
  optimal_of_zone allConfined

theorem global23 :
    Covers (centers solution) (candidate^2) ∧
    ∀ (c : Layout 23) (s : ℝ), Covers c s → candidate^2 ≤ s :=
  ⟨realized,fun _ _ cov => lower_of_zone allConfined cov⟩

theorem explicit23 :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ z : Fin 23 → ℝ × ℝ,
      ∀ x y : ℝ, x^2+y^2 ≤ 1 → ∃ i : Fin 23,
        (x-(z i).1)^2 + (y-(z i).2)^2 ≤ r^2} candidate := by
  refine ⟨⟨optimal23.1.1,centers solution,fun x y h => realized (x,y) h⟩,?_⟩
  rintro r ⟨hr,c,hc⟩
  exact optimal23.2 ⟨hr,c,fun p => hc p.1 p.2⟩

#print axioms Newton.root_unique
#print axioms interval
#print axioms realized
#print axioms noNearer
#print axioms allConfined
#print axioms optimal23
#print axioms global23
#print axioms explicit23
end Cover23
