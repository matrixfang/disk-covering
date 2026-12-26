import DiskCovering.N21.Classification.FaceProjection
import DiskCovering.N21.Classification.OrbitBan
namespace DiskCover.FaceProjection
open Plantri Plantri.FixedRim TwentyOne Real
variable {n B : ℕ} {g : Mesh n} {z : Layout n} {u : ℕ → Fin n} {θ : ℕ → ℝ} {s : ℝ}

structure Book where
  entries : List Pattern
  sound : ∀ f ∈ entries, Excluded f

def empty : Book := ⟨[],by simp⟩

def merge (a b : Book) : Book where
  entries := a.entries ++ b.entries
  sound := by
    intro f h
    rcases List.mem_append.mp h with m|m
    · exact a.sound _ m
    · exact b.sound _ m

theorem orbit {F : Pattern} (ban : Excluded F) (lt : s < limit)
    (w : Witness g z s) (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    (j : Fin 14) (rev : Bool) (v : ℕ → Fin n)
    (align : ∀ i < 14, v i = u (slot j rev i)) : ¬ Occurs g v F := by
  intro h
  have m : Meets z v s F := by
    intro f k
    obtain ⟨x,hx,l⟩ := h f k
    obtain ⟨p,_,b,c,e⟩ := w.2 _ hx
    refine ⟨p,?_⟩
    intro i hi
    rcases l _ hi with q|q|q <;> rw [q] <;> assumption
  have r : Arcs z s (j.val+14) (fun i => u (i%14)) (TwentyOne.twice θ) :=
    fun i h => stretched a lap i (by omega)
  have l : TwentyOne.twice θ (j.val+14) = TwentyOne.twice θ j.val + 2*π :=
    by simp [TwentyOne.twice,j.isLt]
  have arc := slice_arcs (k:=j.val) (B:=14) r
  cases rev
  · apply ban (θ:=fun i => TwentyOne.twice θ (j.val+i)) lt _ l m
    intro i hi
    rw [align i hi]
    exact arc i hi
  · have lap' := flip_lap (θ:=fun i => TwentyOne.twice θ (j.val+i)) (B:=14) l
    apply ban (z:=reflY ∘ z) (u:=v) (θ:=fun i => -TwentyOne.twice θ (j.val+(14-i))) lt _ lap'
    · intro f k
      obtain ⟨p,t⟩ := m f k
      refine ⟨reflY p,?_⟩
      intro i hi
      rw [Function.comp_apply,refl_dist]
      exact t _ hi
    intro i hi
    rw [align i hi]
    exact reverse_arcs arc i hi

def naming (h : 14 ≤ n) (j : Fin 14) (rev : Bool) (ρ : Fin 7 → Fin n) (i : ℕ) :=
  if i < 14 then (⟨slot j rev i,lt_of_lt_of_le (Nat.mod_lt _ (by decide)) h⟩ : Fin n)
  else ρ ⟨(i-14)%7,by omega⟩

def allow (book : Book) (B : ℕ) (A : Pack n) : Bool :=
  if h : B=14 ∧ 14 ≤ n then
    decide (∀ f ∈ book.entries, ∀ j rev ρ,
      ¬ (∀ face ∈ f, ∃ x ∈ A, ∀ i ∈ face,
        let k := naming h.2 j rev ρ i
        k=x.1 ∨ k=x.2.1 ∨ k=x.2.2))
  else true

theorem allow_ok (book : Book) (w : Witness g z s) (lt : s < limit)
    (a : Arcs z s B u θ) (lap : θ B=θ 0+2*π) (seq : ∀ i < B, (u i).val=i)
    (A : Pack n) (sub : A ⊆ g.f) : allow book B A = true := by
  unfold allow
  split
  · rename_i h
    obtain ⟨rfl,hn⟩ := h
    rw [decide_eq_true_eq]
    intro f k j rev ρ found
    apply orbit (book.sound _ k) lt w a lap j rev (naming hn j rev ρ)
    · intro i hi
      apply Fin.ext
      simp only [naming,ite_eq_left hi]
      exact (seq _ (Nat.mod_lt _ (by decide))).symm
    intro face m
    obtain ⟨x,t,e⟩ := found _ m
    exact ⟨x,sub t,e⟩
  · rfl

#print axioms orbit
#print axioms allow_ok
end DiskCover.FaceProjection
