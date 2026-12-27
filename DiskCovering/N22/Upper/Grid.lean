import Mathlib.Tactic.FinCases
import DiskCovering.Certificates.Rational

/-! Nine-decimal P87 witness. Each integer is a signed displacement from
(1,1) in billionths, in the same order as docs/n22/p87-n22-v1.json. -/
namespace DiskCovering.N22.Grid
open DiskCover DiskCover.Rational

def offsets : Fin 22 → ℤ × ℤ
  | 0 => (822125412, 17056400)
  | 1 => (499251579, 653398021)
  | 2 => (-199568875, 797717605)
  | 3 => (-748109896, 341339562)
  | 4 => (-733308907, -372074133)
  | 5 => (-166311354, -805308417)
  | 6 => (525922041, -632129038)
  | 7 => (406955741, 206485566)
  | 8 => (92295838, 446912455)
  | 9 => (-291864713, 350805150)
  | 10 => (-456245183, -9465588)
  | 11 => (-277063724, -362608545)
  | 12 => (110752370, -442699872)
  | 13 => (415169671, -189429166)
  | 14 => (813911482, 412971132)
  | 15 => (184591677, 893824910)
  | 16 => (-583729427, 701610300)
  | 17 => (-912490366, -18931176)
  | 18 => (-554127448, -725217090)
  | 19 => (221504740, -885399744)
  | 20 => (830339341, -378858332)
  | _ => (0, 0)

def centers (i : Fin 22) : Point :=
  ((offsets i).1 / (10^9 : ℚ), (offsets i).2 / (10^9 : ℚ))

def radius : ℚ := 253251460 / 10^9

set_option maxRecDepth 20000
set_option maxHeartbeats 800000000

theorem sites :
    (∀ i, norm2 (centers i) ≤ 1) ∧
    (∀ i j, centers i = centers j → i = j) := by
  decide +kernel

-- Split the cubic part of the rational check by its first index.
private def triples (i : Fin 22) : Prop :=
  ∀ j k : Fin 22, i < j → j < k →
    meet centers (radius^2) (centers j - centers i) (centers k - centers i)
      (rhs (centers i) (centers j)) (rhs (centers i) (centers k))
local instance (i : Fin 22) : Decidable (triples i) := by unfold triples; infer_instance

private theorem vertices (i : Fin 22) : triples i := by
  fin_cases i <;> decide +kernel

theorem covers : Covers (lift ∘ centers) ((radius : ℝ)^2) := by
  rw [← Rat.cast_pow, ← check_iff, check, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, vertices⟩

end DiskCovering.N22.Grid
