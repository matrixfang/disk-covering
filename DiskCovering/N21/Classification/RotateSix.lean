import DiskCovering.N21.Classification.Probe
import DiskCovering.N21.Classification.Bridge21
namespace DiskCover.Probe
open Plantri Finset Real TwentyOne

def anchors : Fin 5 → I
  | 0 => (80901699,58778525)
  | 1 => (-30901699,95105651)
  | 2 => (-99999999,0)
  | 3 => (-30901699,-95105651)
  | _ => (80901699,-58778525)

theorem order {l h : ℤ} {y : Layout 5} (cov : Cover l h y)
    (ok : ∀ i, Valid l h (anchors i)) :
    ∃ z, Cover l h z ∧ ∀ i, Hit (z i) (anchors i) := by
  choose f hf using fun i => cov _ (ok i)
  have sep : ∀ i j, i ≠ j → Clash (anchors i) (anchors j) (anchors j) 1 1 0 := by decide +kernel
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have a := hf i
    rw [e] at a
    exact clash a (hf j) (hf j) 1 1 0 (sep i j ne)
  refine ⟨y ∘ f,?_,hf⟩
  intro p hp
  obtain ⟨i,k⟩ := cov p hp
  obtain ⟨j,rfl⟩ := (Finite.surjective_of_injective inj) i
  exact ⟨j,k⟩

def project (u x : P) : P := (dot u x,cross u x)

theorem project_d (u p q : P) : d (project u p) (project u q) = sq u * d p q := by
  unfold project d dot cross sq
  ring

theorem aligned {c : Layout 6} {s : ℝ} (cov : Covers c s) (lt : s < (5542/10000:ℝ)^2)
    {v : Fin 6} (near : d (0,0) (c v) ≤ s)
    {p : P} (hp : sq p = 1) (hit : d p (c v) ≤ s) :
    ∃ (a : ℝ) (y : Layout 5), 44580000 ≤ a ∧ a ≤ 55420000 ∧
      ∀ l h : ℤ, l ≤ a → a ≤ h → Cover l h y := by
  classical
  let b := √(sq (c v))
  have eq : b^2 = sq (c v) := sq_sqrt (by unfold sq; positivity)
  have hi : b ≤ 5542/10000 := by
    simp [d] at near
    unfold sq at eq
    nlinarith
  have lo : 4458/10000 ≤ b := by
    have bb : 0 ≤ b := sqrt_nonneg _
    have aux : 2*dot p (c v) ≤ 2*b := by
      by_cases e : b = 0
      · unfold sq at eq
        have x : (c v).1 = 0 := by nlinarith [sq_nonneg (c v).2]
        have y : (c v).2 = 0 := by nlinarith
        simp [dot,x,y,e]
      apply le_of_mul_le_mul_left _ (lt_of_le_of_ne bb (Ne.symm e))
      unfold dot
      unfold sq at eq hp
      linarith only [eq,congrArg (fun t => b^2*t) hp,sq_nonneg (b*p.1-(c v).1),
        sq_nonneg (b*p.2-(c v).2)]
    unfold d at hit
    unfold dot at aux
    unfold sq at eq hp
    nlinarith
  have pos : 0 < b := by linarith
  let u : P := ((c v).1/b,(c v).2/b)
  have norm : sq u = 1 := by
    unfold sq u
    field_simp
    exact eq.symm
  have center : project u (c v) = (b,0) := by
    unfold project u dot cross
    apply Prod.ext <;> dsimp <;> field_simp
    · exact eq.symm
    ring
  let z : Layout 6 := fun i => ((N:ℝ)*(project u (c i)).1,(N:ℝ)*(project u (c i)).2)
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥(univ.erase v) = 5 by simp)
  refine ⟨(N:ℝ)*b,fun i => z (e.symm i),by norm_num [N]; linarith,by norm_num [N]; linarith,?_⟩
  intro l h al ah q valid
  let x : P := ((u.1*q.1-u.2*q.2)/N,(u.2*q.1+u.1*q.2)/N)
  have id : project u x = ((q.1:ℝ)/N,(q.2:ℝ)/N) := by
    unfold project dot cross x
    unfold sq at norm
    apply Prod.ext <;> dsimp <;> norm_num [N] <;>
      linarith only [congrArg (fun t => t*(q.1:ℝ)) norm,congrArg (fun t => t*(q.2:ℝ)) norm]
  have inside : sq x ≤ 1 := by
    have a : (q.1:ℝ)^2+(q.2:ℝ)^2 ≤ (N:ℝ)^2 := by exact_mod_cast valid.1
    have f := project_d u x (0,0)
    rw [id,norm] at f
    norm_num [N,d,project,dot,cross] at f a
    unfold sq
    linarith
  obtain ⟨i,k⟩ := cov x inside
  have good : Hit (z i) q := by
    have f := project_d u x (c i)
    rw [id,norm] at f
    unfold Hit z d
    norm_num [N,T]
    norm_num [N,d] at f k
    linarith
  have ne : i ≠ v := by
    rintro rfl
    apply miss valid al ah
    simpa [z,center] using good
  let j : ↥(univ.erase v) := ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  exact ⟨e j,by simpa only [Equiv.symm_apply_apply,j] using good⟩

#print axioms aligned
end DiskCover.Probe
