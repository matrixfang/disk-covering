import Rational
import Mathlib.Tactic.FinCases
namespace DiskCover.Independent23
open Rational
noncomputable def centers : Fin 23 → Point
  | 0 => (907105298322/1000000000000, -23413185551/1000000000000)
  | 1 => (756126127391/1000000000000, 335273609327/1000000000000)
  | 2 => (591665545990/1000000000000, 687982616924/1000000000000)
  | 3 => (220760024596/1000000000000, 792083537154/1000000000000)
  | 4 => (-150890973854/1000000000000, 895665646479/1000000000000)
  | 5 => (-455986698208/1000000000000, 672930434064/1000000000000)
  | 6 => (-772105733304/1000000000000, 470986438668/1000000000000)
  | 7 => (-768555800121/1000000000000, 132087002526/1000000000000)
  | 8 => (-849456218945/1000000000000, -163915118186/1000000000000)
  | 9 => (-691791373060/1000000000000, -519488912331/1000000000000)
  | 10 => (-418106358236/1000000000000, -658264435724/1000000000000)
  | 11 => (-169328516521/1000000000000, -888427454722/1000000000000)
  | 12 => (192571577554/1000000000000, -789731236276/1000000000000)
  | 13 => (562479327072/1000000000000, -713163405462/1000000000000)
  | 14 => (735234811460/1000000000000, -368186216891/1000000000000)
  | 15 => (458516187746/1000000000000, -6253976128/1000000000000)
  | 16 => (303206200274/1000000000000, 344009021332/1000000000000)
  | 17 => (-67699321114/1000000000000, 448109941535/1000000000000)
  | 18 => (-386184374864/1000000000000, 224923691369/1000000000000)
  | 19 => (-398586979801/1000000000000, -176737306790/1000000000000)
  | 20 => (-92585716793/1000000000000, -437214962432/1000000000000)
  | 21 => (286645700867/1000000000000, -351027007445/1000000000000)
  | _ => (5596260636/1000000000000, 2481435880/1000000000000)

noncomputable def bound : ℚ := 249953776590/1000000000000
set_option maxRecDepth 20000
set_option maxHeartbeats 800000000

noncomputable def row (i : Fin 23) : Prop :=
  line centers (bound^2) (normal (centers i)) 0 ∧
  (∀ j, i < j → line centers (bound^2) (centers j - centers i) (rhs (centers i) (centers j))) ∧
  (∀ j k, i < j → j < k → meet centers (bound^2) (centers j - centers i)
    (centers k - centers i) (rhs (centers i) (centers j)) (rhs (centers i) (centers k)))
noncomputable instance (i : Fin 23) : Decidable (row i) := by unfold row; infer_instance
theorem ok0 : row 0 := by decide +kernel
theorem ok1 : row 1 := by decide +kernel
theorem ok2 : row 2 := by decide +kernel
theorem ok3 : row 3 := by decide +kernel
theorem ok4 : row 4 := by decide +kernel
theorem ok5 : row 5 := by decide +kernel
theorem ok6 : row 6 := by decide +kernel
theorem ok7 : row 7 := by decide +kernel
theorem ok8 : row 8 := by decide +kernel
theorem ok9 : row 9 := by decide +kernel
theorem ok10 : row 10 := by decide +kernel
theorem ok11 : row 11 := by decide +kernel
theorem ok12 : row 12 := by decide +kernel
theorem ok13 : row 13 := by decide +kernel
theorem ok14 : row 14 := by decide +kernel
theorem ok15 : row 15 := by decide +kernel
theorem ok16 : row 16 := by decide +kernel
theorem ok17 : row 17 := by decide +kernel
theorem ok18 : row 18 := by decide +kernel
theorem ok19 : row 19 := by decide +kernel
theorem ok20 : row 20 := by decide +kernel
theorem ok21 : row 21 := by decide +kernel
theorem ok22 : row 22 := by decide +kernel

theorem upper : Covers (lift ∘ centers) ((bound : ℝ)^2) := by
  rw [← Rat.cast_pow, ← check_iff, check, decide_eq_true_eq]
  have h (i : Fin 23) : row i := by
    fin_cases i
    · exact ok0
    · exact ok1
    · exact ok2
    · exact ok3
    · exact ok4
    · exact ok5
    · exact ok6
    · exact ok7
    · exact ok8
    · exact ok9
    · exact ok10
    · exact ok11
    · exact ok12
    · exact ok13
    · exact ok14
    · exact ok15
    · exact ok16
    · exact ok17
    · exact ok18
    · exact ok19
    · exact ok20
    · exact ok21
    · exact ok22
  exact ⟨by decide +kernel,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩
#print axioms upper
end DiskCover.Independent23
