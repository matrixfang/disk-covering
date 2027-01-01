import Core
import Coords24
import Candidate24
namespace Cover24
open DiskCover Gap24
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem refBox : Box24 (centers solution) := by
  intro i
  fin_cases i
  · have h := And.intro (bound16 root) (bound17 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound18 root) (bound19 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound20 root) (bound21 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound22 root) (bound23 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound24 root) (bound25 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound26 root) (bound27 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound28 root) (bound29 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound0 root) (bound1 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound2 root) (bound3 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound4 root) (bound5 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound6 root) (bound7 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound8 root) (bound9 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound10 root) (bound11 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound12 root) (bound13 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound14 root) (bound15 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound30 root) (bound31 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound32 root) (bound33 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound34 root) (bound35 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound36 root) (bound37 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · norm_num [centers,grid]
  · have h := And.intro (bound38 root) (bound39 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound40 root) (bound41 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound42 root) (bound43 root)
    norm_num [centers,grid] at h ⊢
    exact h
  · have h := And.intro (bound44 root) (bound45 root)
    norm_num [centers,grid] at h ⊢
    exact h

theorem refS : 60172/1000000 ≤ solution 114 ∧ solution 114 ≤ 60173/1000000 := by
  have b := root.1 114
  rw [mid, show numerator 114 = 601728995754008863790583220168667137014527024604146031762044789413206046564972385417382 by rfl,abs_le] at b
  constructor <;> linarith only [b.1,b.2]

theorem refInjective : Function.Injective (centers solution) := distinct refBox
#print axioms refInjective
#print axioms refS
end Cover24
