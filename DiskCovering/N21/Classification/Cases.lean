import DiskCovering.Geometry.Reduction
import Mathlib.Data.Fintype.Pi

namespace DiskCover

variable {n m : ℕ}

def Box (c : Layout n) := ∀ i, -1 ≤ (c i).1 ∧ (c i).1 ≤ 1 ∧
    -1 ≤ (c i).2 ∧ (c i).2 ≤ 1

private noncomputable def clamp (x : ℝ) := max (-1) (min 1 x)

private theorem clamp_le (x a : ℝ) (hx : x^2 ≤ 1) : (x-clamp a)^2 ≤ (x-a)^2 := by
  unfold clamp
  rcases le_total a (-1) with h|h
  · rw [min_eq_right (by linarith : a ≤ 1),max_eq_left h]
    have : -1 ≤ x := by nlinarith
    nlinarith
  rcases le_total a 1 with h'|h'
  · rw [min_eq_right h',max_eq_right h]
  rw [min_eq_left h',max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  have : x ≤ 1 := by nlinarith
  nlinarith

theorem bounded {c : Layout n} {s : ℝ} (cov : Covers c s) :
    ∃ b : Layout n, Box b ∧ Covers b s := by
  refine ⟨fun i => (clamp (c i).1,clamp (c i).2),?_,?_⟩
  · intro i
    simp [clamp]
  intro p hp
  change p.1^2+p.2^2 ≤ 1 at hp
  obtain ⟨i,hi⟩ := cov p hp
  exact ⟨i,le_trans (add_le_add (clamp_le p.1 (c i).1 (by nlinarith [sq_nonneg p.2]))
    (clamp_le p.2 (c i).2 (by nlinarith [sq_nonneg p.1]))) hi⟩

theorem diameter {p q a : P} {s : ℝ} (h : d p a ≤ s) (g : d q a ≤ s) :
    d p q ≤ 4*s := by
  unfold d at *
  linarith only [h,g,sq_nonneg (p.1+q.1-2*a.1),sq_nonneg (p.2+q.2-2*a.2)]

-- A case records a covering label for each probe. No Voronoi assumptions.
def Compatible (p : Fin m → P) (t : ℝ) (g : Fin m → Fin n) :=
  ∀ i j, g i = g j → d (p i) (p j) < 4*t

def Region (p : Fin m → P) (g : Fin m → Fin n) (c : Layout n) (s t : ℝ) :=
  Box c ∧ 0 ≤ s ∧ s < t ∧ (∀ j, d (p j) (c (g j)) ≤ s) ∧ Tests c s

variable [NeZero n]

theorem cases_iff (p : Fin m → P) (hp : ∀ j, p j ∈ D) (t : ℝ) :
    Lower n t ↔ ∀ g : Fin m → Fin n, Compatible p t g →
      ¬ ∃ (c : Layout n) (s : ℝ), Region p g c s t := by
  constructor
  · rintro lo _ _ ⟨c,s,_,_,lt,_,ok⟩
    exact lt.not_ge (lo c s ((covers_iff_tests c s).mpr ok))
  intro exclude c s cov
  by_contra! lt
  obtain ⟨b,hb,hc⟩ := bounded cov
  choose g hg using fun j => hc (p j) (hp j)
  have comp : Compatible p t g := by
    intro i j e
    have h := diameter (hg i) (show d (p j) (b (g i)) ≤ s by rw [e]; exact hg j)
    linarith only [lt,h]
  obtain ⟨i,hi⟩ := hc (0,0) (by simp [D,sq])
  have nn : 0 ≤ s := le_trans (by unfold d; positivity) hi
  exact exclude g comp ⟨b,s,hb,nn,lt,hg,(covers_iff_tests b s).mp hc⟩

-- Quotient by arbitrary relabelling, provided the catalogue covers all orbits.
theorem representatives_iff (p : Fin m → P) (hp : ∀ j, p j ∈ D) (t : ℝ)
    (keep : (Fin m → Fin n) → Prop)
    (complete : ∀ g : Fin m → Fin n, Compatible p t g →
      ∃ σ : Equiv.Perm (Fin n), keep (σ ∘ g)) :
    Lower n t ↔ ∀ g, keep g → ¬ ∃ (c : Layout n) (s : ℝ), Region p g c s t := by
  constructor
  · rintro lo _ _ ⟨c,s,_,_,lt,_,ok⟩
    exact lt.not_ge (lo c s ((covers_iff_tests c s).mpr ok))
  intro ex
  apply (cases_iff p hp t).mpr
  rintro g hg ⟨c,s,hb,nn,lt,hg',ok⟩
  obtain ⟨σ,hσ⟩ := complete g hg
  refine ex _ hσ ⟨c ∘ σ.symm,s,fun i => hb (σ.symm i),nn,lt,?_,?_⟩
  · intro j
    simpa using hg' j
  apply (covers_iff_tests ..).mp
  intro x hx
  obtain ⟨i,hi⟩ := (covers_iff_tests c s).mpr ok x hx
  exact ⟨σ i,by simpa using hi⟩

#print axioms cases_iff
#print axioms representatives_iff
end DiskCover
