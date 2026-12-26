import DiskCovering.N21.Classification.FrontierDag
import DiskCovering.N21.Classification.PatternGuard
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne FaceProjection ProofDag Real
variable {n : ℕ} {g : Mesh n} {R : List (Pair n)} {A : Pack n}
variable {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}

structure Hit (n : ℕ) where
  id : ℕ
  shift : Fin 14
  rev : Bool
  inner : Fin 7 → Fin n

def Matches (A : Pack n) (v : ℕ → Fin n) (f : Pattern) :=
  decide (∀ face ∈ f, ∃ x ∈ A, ∀ i ∈ face, v i=x.1 ∨ v i=x.2.1 ∨ v i=x.2.2)

def checkHit (book : Book) (A : Pack n) (h : Hit n) : Bool :=
  if k : 14 ≤ n then
    match book.entries[h.id]? with
    | none => false
    | some f => Matches A (naming k h.shift h.rev h.inner) f
  else false

theorem passes {σ : Equiv.Perm (Fin n)} {x : Face n} (a : seen g σ x) :
    ∃ y ∈ g.f, ∀ v, (v=x.1 ∨ v=x.2.1 ∨ v=x.2.2) →
      σ v=y.1 ∨ σ v=y.2.1 ∨ σ v=y.2.2 := by
  obtain ⟨y,m,l⟩ := a
  refine ⟨y,m,?_⟩
  intro v h
  have b : ∃ w, (σ v,w) ∈ sides y := by
    rw [l]
    rcases h with rfl|rfl|rfl
    · exact ⟨_,mem_insert_self _ _⟩
    · exact ⟨_,mem_insert_of_mem (mem_insert_self _ _)⟩
    · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  obtain ⟨w,k⟩ := b
  obtain ⟨i,j,t⟩ := y
  simp only [sides,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at k
  exact k.imp And.left (fun h => h.imp And.left And.left)

def Aligned (R : List (Pair n)) (u : ℕ → Fin n) :=
  ∀ i < 14, (u i).val=i ∧ ∃ e ∈ R, e.1=u i

theorem checkHit_ok (book : Book) (h : Hit n) (w : Witness g z s) (lt : s < limit)
    (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) (seq : Aligned R u)
    (hit : checkHit book A h) : ¬ embeds g R A := by
  unfold checkHit at hit
  split at hit
  · rename_i k
    cases e : book.entries[h.id]? with
    | none => simp [e] at hit
    | some f =>
      rw [e] at hit
      let v := naming k h.shift h.rev h.inner
      change Matches A v f = true at hit
      rw [Matches,decide_eq_true_eq] at hit
      rintro ⟨σ,rim,ok⟩
      apply orbit (book.sound _ (List.mem_of_getElem? e)) lt w a lap h.shift h.rev (σ ∘ v)
      · intro i hi
        obtain ⟨val,r,m,l⟩ := seq (slot h.shift h.rev i) (Nat.mod_lt _ (by decide))
        have p : v i = u (slot h.shift h.rev i) := by
          apply Fin.ext
          simpa only [v,naming,ite_eq_left hi] using val.symm
        rw [Function.comp_apply,p,← l,(rim _ m).1]
      intro face m
      obtain ⟨x,t,b⟩ := hit _ m
      obtain ⟨y,my,c⟩ := passes (ok _ t)
      exact ⟨y,my,fun i hi => c _ (b i hi)⟩
  · contradiction

inductive Step (n : ℕ) where
  | branch (side : Pair n) (fresh : Option (Fin n))
  | cut (hit : Hit n)

def check (R : List (Pair n)) (book : Book) (keep : Pack n → Bool)
    (A : Pack n) (c : Step n) (ys : List (Pack n)) :=
  match c with
  | .branch (i,j) fresh => choices R A i j fresh keep ys
  | .cut h => checkHit book A h

theorem states (book : Book) (surf : Surface g) (boundary : g.b=R.toFinset)
    (w : Witness g z s) (lt : s < limit) (a : Arcs z s 14 u θ)
    (lap : θ 14=θ 0+2*π) (seq : Aligned R u)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true)
    {ns : List (Node (Pack n) (Step n))} {xs}
    (done : execute (check R book keep) [] ns = some xs) : ∀ A ∈ xs, ¬ embeds g R A := by
  have sound : ∀ A c ys, check R book keep A c ys = true →
      embeds g R A → ∃ y ∈ ys, embeds g R y := by
    intro A c ys k m
    cases c with
    | cut hit => exact (checkHit_ok book hit w lt a lap seq k m).elim
    | branch p opt => exact (rules surf boundary keep valid).sound _ (p,opt) ys k m
  exact run_ok (⟨check R book keep,sound⟩ : Rule _ _ (embeds g R)) (by simp) done

theorem replay (book : Book) (surf : Surface g) (boundary : g.b=R.toFinset)
    (w : Witness g z s) (lt : s < limit) (a : Arcs z s 14 u θ)
    (lap : θ 14=θ 0+2*π) (seq : Aligned R u)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true)
    {ns : List (Node (Pack n) (Step n))} {xs}
    (done : execute (check R book keep) [] ns = some (∅::xs)) : False := by
  apply states book surf boundary w lt a lap seq keep valid done ∅ (by simp)
  exact ⟨Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

#print axioms states
#print axioms checkHit_ok
#print axioms replay
end DiskCover.Frontier
