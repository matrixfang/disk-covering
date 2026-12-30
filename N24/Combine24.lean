import ZoneBase
import Rival24
namespace Cover24
open DiskCover Plantri Grid AngleDag Real
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def angleIndex (i : Fin 15) : ℤ :=
  ([0,672062,1381931,2004069,2731920,3303455,4058207,4630484,5369516,5941793,6696545,7268080,7995931,8618069,9327938] : List ℤ)[i.val]?.getD 0

theorem reference (i : Fin 15) : ref i = (angleIndex i : ℝ)*Grid.unit := by
  fin_cases i <;> norm_num [ref,angleIndex]

variable (ctx : List Bound)
def checks (i : Fin 15) : Bool :=
  i == 0 || ((ctx.any fun e => decide (e.src=0 ∧ e.dst=i.val ∧
    e.cost ≤ angleIndex i + 74000)) && (ctx.any fun e =>
    decide (e.src=i.val ∧ e.dst=0 ∧ e.cost ≤ 74000-angleIndex i)))

theorem confined_angle (ok : ∀ j : Fin 15, checks ctx j = true) {θ : ℕ → ℝ} (zone : ∀ e ∈ ctx, Holds θ e)
    (i : Fin 15) : |θ i - θ 0 - ref i| ≤ 74000*Grid.unit := by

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

theorem matched {z : Layout 24} {u : ℕ → Fin 24} {s : ℝ}
    (m : Project24B15.Meets z u s Tight24.faces) :
    FaceProjection.Meets z u s activeFaces := by
  have cover : ∀ f ∈ activeFaces, ∃ g ∈ Tight24.faces, ∀ i ∈ f, i ∈ g := by decide +kernel
  intro f hf
  obtain ⟨g,hg,sub⟩ := cover f hf
  obtain ⟨p,hp⟩ := m g hg
  exact ⟨p,fun i hi => hp i (sub i hi)⟩

theorem rejectPattern (cert : Zone24.Derived 15 Tight24.faces ctx)
    (ok : ∀ i : Fin 15, checks ctx i = true)
    {z : Layout 24} {u : ℕ → Fin 24} {θ : ℕ → ℝ} {s : ℝ}
    (lt : s < solution 114) (a : Arcs z s 15 u θ)
    (lap : θ 15 = θ 0 + 2*π) (m : Project24B15.Meets z u s Tight24.faces) : False := by
  have pos : 0 < candidate := lt_trans (by norm_num) interval.1
  have small : s < (122651/500000:ℝ)^2 := by
    apply lt_trans lt
    rw [← show candidate^2 = solution 114 from Real.sq_sqrt (Real.sqrt_pos.mp pos).le]
    exact pow_lt_pow_left₀ (interval.2.trans (by norm_num)) pos.le (by decide)
  exact excludeNear ⟨z,s,u,θ,lt,a,lap,matched m,confined_angle ctx ok (cert small a lap m)⟩
end Cover24
