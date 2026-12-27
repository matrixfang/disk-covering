import DiskCovering.N21.Classification.RimProjection
import DiskCovering.N21.Classification.FastDag
namespace DiskCover.RimProjection
open Plantri Plantri.FixedRim TwentyOne Real FaceProjection Frontier
variable {n B : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}

def slot (j : Fin B) (rev : Bool) (i : ℕ) := (j.val + (if rev then B-1-i else i))%B

theorem orbit {F : Pattern} (ban : Excluded B F) (lt : s < limit)
    (w : Witness g z s) (a : Arcs z s B u θ) (lap : θ B=θ 0+2*π)
    (j : Fin B) (rev : Bool) (v : ℕ → Fin n)
    (align : ∀ i < B, v i = u (slot j rev i)) : ¬ Occurs g v F := by
  intro h
  have m : Meets z v s F := by
    intro f k
    obtain ⟨x,hx,l⟩ := h f k
    obtain ⟨p,_,b,c,e⟩ := w.2 _ hx
    refine ⟨p,?_⟩
    intro i hi
    rcases l _ hi with q|q|q <;> rw [q] <;> assumption
  have r : Arcs z s (j.val+B) (fun i => u (i%B)) (doubled B θ) :=
    fun i h => twoTurns a lap i (by omega)
  have l : doubled B θ (j.val+B) = doubled B θ j.val + 2*π :=
    by simp [doubled,j.isLt]
  have arc := slice_arcs (k:=j.val) (B:=B) r
  cases rev
  · apply ban (θ:=fun i => doubled B θ (j.val+i)) lt _ l m
    intro i hi
    rw [align i hi]
    exact arc i hi
  · have lap' := flip_lap (θ:=fun i => doubled B θ (j.val+i)) (B:=B) l
    apply ban (z:=reflY ∘ z) (u:=v) (θ:=fun i => -doubled B θ (j.val+(B-i))) lt _ lap'
    · intro f k
      obtain ⟨p,t⟩ := m f k
      refine ⟨reflY p,?_⟩
      intro i hi
      rw [Function.comp_apply,refl_dist]
      exact t _ hi
    intro i hi
    rw [align i hi]
    exact reverse_arcs arc i hi

structure Book (B : ℕ) where
  entries : List Pattern
  sound : ∀ f ∈ entries, Excluded B f

def merge {B} (a b : Book B) : Book B where
  entries := a.entries ++ b.entries
  sound := by
    intro f h
    rcases List.mem_append.mp h with m|m
    · exact a.sound f m
    exact b.sound f m

structure Match (B n : ℕ) where
  id : ℕ
  shift : Fin B
  rev : Bool
  inner : ℕ → Fin n

def naming (h : B ≤ n) (t : Match B n) (i : ℕ) :=
  if hi : i<B then (⟨slot t.shift t.rev i,lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h⟩ : Fin n)
  else t.inner (i-B)

def hitEntries (B : ℕ) (entries : List Pattern) (A : Pack n) (h : Match B n) : Bool :=
  if k : B ≤ n then
    match entries[h.id]? with
    | none => false
    | some f => Matches A (naming k h) f
  else false

abbrev hit (book : Book B) (A : Pack n) (h : Match B n) : Bool :=
  hitEntries B book.entries A h

theorem hit_ok (book : Book B) (t : Match B n) (w : Witness g z s) (lt : s < limit)
    (a : Arcs z s B u θ) (lap : θ B=θ 0+2*π)
    (seq : ∀ i<B, (u i).val=i) {R} {A : Pack n}
    (fix : ∀ σ : Equiv.Perm (Fin n), (∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) →
      ∀ i : Fin n, i.val<B → σ i=i) (p : hit book A t) : ¬ embeds g R A := by
  unfold hit hitEntries at p
  split at p
  · rename_i k
    cases e : book.entries[t.id]? with
    | none => simp [e] at p
    | some f =>
      rw [e] at p
      let v := naming k t
      change Matches A v f = true at p
      rw [Matches,decide_eq_true_eq] at p
      rintro ⟨σ,rim,ok⟩
      apply orbit (book.sound _ (List.mem_of_getElem? e)) lt w a lap t.shift t.rev (σ ∘ v)
      · intro i hi
        have l : slot t.shift t.rev i < B := Nat.mod_lt _ (by omega)
        have q : (v i).val=slot t.shift t.rev i := by simp [v,naming,hi]
        rw [Function.comp_apply,fix σ rim _ (q.trans_lt l)]
        exact Fin.ext (q.trans (seq _ l).symm)
      intro face m
      obtain ⟨x,r,b⟩ := p _ m
      obtain ⟨y,my,c⟩ := passes (ok _ r)
      exact ⟨y,my,fun i hi => c _ (b i hi)⟩
  contradiction

end DiskCover.RimProjection
