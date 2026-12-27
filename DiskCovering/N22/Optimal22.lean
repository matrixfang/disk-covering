import DiskCovering.N22.Lower.Last22
import DiskCovering.N22.Classification.Tables.Forest15Batch025

namespace DiskCover.TwentyTwo
open Real

theorem ban15 : Ban22 15 (candidate^2) :=
  ban15_of_tree Tree15.Cert15_811.done

theorem optimal22 : IsLeast radii candidate :=
  finishTwo ban14 ban15

theorem lowerSharp22 {c : Layout 22} {r : ℝ} (hr : 0 ≤ r) (cov : Covers c (r^2)) :
    candidate ≤ r :=
  optimal22.2 ⟨hr,c,cov⟩

theorem squareLower22 {c : Layout 22} {s : ℝ} (cov : Covers c s) : candidate^2 ≤ s := by
  obtain ⟨i,h⟩ := cov (0,0) (by norm_num [D,sq])
  have hs : 0 ≤ s := le_trans (by unfold d; positivity) h
  have t := lowerSharp22 (c:=c) (sqrt_nonneg s) (by rw [sq_sqrt hs]; exact cov)
  exact (pow_le_pow_left₀ exactMem.1 t 2).trans_eq (sq_sqrt hs)

theorem value22 : R = 1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1) := by
  rw [attained.unique optimal22]
  unfold candidate
  ring_nf

theorem global22 :
    Covers ring22 (candidate^2) ∧
    ∀ (c : Layout 22) (s : ℝ), Covers c s → candidate^2 ≤ s :=
  ⟨exactUpper,fun _ _ h => squareLower22 h⟩

theorem explicit22 :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ z : Fin 22 → ℝ × ℝ,
      ∀ x y : ℝ, x^2+y^2 ≤ 1 → ∃ i : Fin 22,
        (x-(z i).1)^2+(y-(z i).2)^2 ≤ r^2}
      (1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1)) := by
  rw [← value22]
  refine ⟨?_,?_⟩
  · obtain ⟨p,z,h⟩ := attained.1
    exact ⟨p,z,fun x y hx => h (x,y) hx⟩
  · rintro r ⟨p,z,h⟩
    exact attained.2 ⟨p,z,fun x hx => h x.1 x.2 hx⟩

theorem decimal22 : 0.2532514598350923 < R ∧ R < 0.2532514598350924 := by
  rw [attained.unique optimal22]
  have c : Disk8.Wheel.a = 2*(2*cos (π/7)^2-1) := by
    unfold Disk8.Wheel.a Disk8.Wheel.tau Disk8.Wheel.h
    rw [cos_two_mul]
  let A := Disk8.Wheel.a
  let N := 5+6*A+2*A^2
  have lo : 1.246979603717467 ≤ A := Stress.aRange.1
  have hi : A ≤ 1.24697960371746707 := by
    by_contra! g
    let x : ℝ := 1.24697960371746707
    have eq : A^3+A^2-2*A-1 = 0 := Disk8.Wheel.cubic
    have m : 0 < A^2+(x+1)*A+x^2+x-2 := by unfold x; nlinarith [sq_nonneg A]
    have k := mul_pos (sub_pos.mpr g) m
    unfold x at k
    linarith only [eq,k]
  have pos : 0 < N := by unfold N; nlinarith [sq_nonneg A]
  have formula : candidate = 1 / √N := by
    unfold candidate N A
    rw [c]
    ring_nf
  rw [formula,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  have a : 0.2532514598350923^2*N < 1 := by
    unfold N
    linarith only [hi,pow_le_pow_left₀ (show 0 ≤ A by linarith) hi 2]
  have b : 1 < 0.2532514598350924^2*N := by
    unfold N A
    linarith only [Stress.aRange.1,Stress.a2Range.1]
  rw [← sq_sqrt pos.le,← mul_pow] at a b
  constructor <;> nlinarith [sqrt_nonneg N]

end DiskCover.TwentyTwo
