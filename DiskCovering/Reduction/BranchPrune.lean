import DiskCovering.Reduction.Improvement
import DiskCovering.Reduction.FixedRim

namespace DiskCover.Plantri.FixedRim
open Finset Reduction
abbrev Pack (n : ℕ) := Finset (Face n)
variable {n : ℕ} {t : ℝ} {R : List (Pair n)} {U A B : Pack n}

def mesh (R : List (Pair n)) (T : Pack n) : Mesh n := ⟨univ,R.toFinset,T⟩

def Fits (R : List (Pair n)) (U T : Pack n) : Prop :=
  T ⊆ U ∧ ∀ e ∈ R, ∃ x ∈ T, sideOf e x

-- All final rim obligations are retained, including those already processed.
def Possible (R : List (Pair n)) (U : Pack n) (t : ℝ) (A : Pack n) : Prop :=
  ∃ T, A ⊆ T ∧ Fits R U T ∧ FeasibleBelow t (mesh R T)

def BranchDominates (R : List (Pair n)) (U : Pack n) (t : ℝ) (B A : Pack n) :=
  Possible R U t A → Possible R U t B

theorem by_completions
    (move : ∀ T, A ⊆ T → Fits R U T → ∃ S, B ⊆ S ∧ Fits R U S ∧
      DominatesBelow t (mesh R S) (mesh R T)) : BranchDominates R U t B A := by
  rintro ⟨T,a,p,w⟩
  obtain ⟨S,b,q,h⟩ := move T a p
  exact ⟨S,b,q,h w⟩

-- A less constrained branch can reuse the entire completion, even when
-- the partial face sets have different cardinalities.
def inclusion (n : ℕ) : Rule (Pack n) := ⟨Finset.card,fun B A => decide (B ⊆ A)⟩
theorem inclusion_sound : Sound (inclusion n) (Possible R U t) := by
  rintro B A e ⟨T,m,h,w⟩
  have ba : B ⊆ A := of_decide_eq_true e
  exact ⟨T,ba.trans m,h,w⟩

def flipFace (x : Face n) : Face n := (x.1,x.2.2,x.2.1)

-- The proposed permutation may rotate each face cyclically. A reflected
-- permutation reverses every face and every directed boundary edge together.
structure Motion (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  reflect : Bool
  face : Face n → Face n

namespace Motion
variable (p : Motion n)
def edgeMap (i j : Fin n) := if p.reflect then (p.σ j,p.σ i) else (p.σ i,p.σ j)
def oriented (x : Face n) := if p.reflect then flipFace (p.face x) else p.face x

structure Valid (R : List (Pair n)) (U : Pack n) : Prop where
  boundary : ∀ i j, p.edgeMap i j ∈ R ↔ (i,j) ∈ R
  inside : ∀ x ∈ U, p.face x ∈ U
  maps : ∀ x ∈ U, MapsFace p.σ x (p.oriented x)

theorem mapped (v : p.Valid R U) {T : Pack n} (sub : T ⊆ U) :
    Same (mesh R T) (mesh R (T.image p.face)) := by
  have m := v.maps
  have b := v.boundary
  refine ⟨p.σ,?_⟩
  cases e : p.reflect
  · simp only [edgeMap,oriented,e,Bool.false_eq_true,↓reduceIte] at m b
    left
    refine ⟨by simpa [mesh] using b,?_,?_⟩
    · intro y hy
      obtain ⟨x,h,rfl⟩ := mem_image.mp hy
      exact ⟨x,h,m x (sub h)⟩
    exact fun x h => ⟨_,mem_image_of_mem _ h,m x (sub h)⟩
  · simp only [edgeMap,oriented,e,↓reduceIte] at m b
    right
    refine ⟨by simpa [mesh,mirror] using b,?_,?_⟩
    · intro y hy
      obtain ⟨a,h,rfl⟩ := mem_image.mp hy
      obtain ⟨x,q,rfl⟩ := mem_image.mp h
      exact ⟨x,q,m x (sub q)⟩
    exact fun x h => ⟨_,mem_image_of_mem _ (mem_image_of_mem _ h),m x (sub h)⟩

theorem fits (v : p.Valid R U) {T : Pack n} (h : Fits R U T) :
    Fits R U (T.image p.face) := by
  constructor
  · intro y m
    obtain ⟨x,a,rfl⟩ := mem_image.mp m
    exact v.inside x (h.1 a)
  rintro ⟨i,j⟩ r
  obtain ⟨a,b,eq⟩ : ∃ a b, p.edgeMap a b = (i,j) := by
    cases e : p.reflect
    · exact ⟨p.σ.symm i,p.σ.symm j,by simp [edgeMap,e]⟩
    exact ⟨p.σ.symm j,p.σ.symm i,by simp [edgeMap,e]⟩
  rw [← eq] at r ⊢
  obtain ⟨x,m,s⟩ := h.2 _ ((v.boundary _ _).mp r)
  refine ⟨_,mem_image_of_mem _ m,?_⟩
  have q := v.maps x (h.1 m)
  cases e : p.reflect <;>
    simp only [MapsFace,oriented,flipFace,sideOf,edgeMap,e,Bool.false_eq_true,
      ↓reduceIte,Prod.mk.injEq] at q s ⊢ <;> grind

theorem dominates (v : p.Valid R U) (sub : B ⊆ A.image p.face) :
    BranchDominates R U t B A := by
  apply by_completions
  intro T a f
  exact ⟨_,sub.trans (image_mono p.face a),p.fits v f,(p.mapped v f.1).dominates.below⟩

end Motion

def motions (rank : Pack n → ℕ) (ps : List (Motion n)) : Rule (Pack n) :=
  ⟨rank,fun B A => decide (∃ p ∈ ps, B ⊆ A.image p.face)⟩

theorem motions_sound (rank : Pack n → ℕ) {ps : List (Motion n)}
    (valid : ∀ p ∈ ps, p.Valid R U) : Sound (motions rank ps) (Possible R U t) := by
  intro B A e
  obtain ⟨p,m,h⟩ := (of_decide_eq_true e : ∃ p ∈ ps, B ⊆ A.image p.face)
  exact p.dominates (valid p m) h

#print axioms by_completions
#print axioms inclusion_sound
#print axioms Motion.dominates
#print axioms motions_sound
end DiskCover.Plantri.FixedRim
