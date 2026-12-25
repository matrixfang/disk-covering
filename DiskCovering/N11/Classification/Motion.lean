import DiskCovering.N11.Classification.State
namespace DiskCover.Plantri.FixedRim.Eleven
open Finset
variable {t : ℝ} {b : ℕ}
def Hit (s : State b t) (a b c : I) : Prop :=
  ∃ y ∈ s.T, ∀ i ∈ [a,b,c], i ∈ [y.1,y.2.1,y.2.2]

def Jobs (s : State b t) (f : I → I) : List F → Prop
  | [] => True
  | (i,j,k)::xs => Hit s (f i) (f j) (f k) ∧ Jobs s f xs

def Motion (b : ℕ) (rev : Bool) (f : I → I) :=
  ∃ σ : Equiv.Perm I, (if rev then (R b).toFinset.image Prod.swap else (R b).toFinset) =
    (R b).toFinset.image (fun e => (σ e.1, σ e.2)) ∧
    ∀ e ∈ (R b).toFinset, f (σ e.1) = e.1

theorem fire {s : State b t} {g : Mesh 11} {rev : Bool} {f : I → I}
    (bad : ¬FeasibleBelow t g)
    (eq : g.b = if rev then (R b).toFinset.image Prod.swap else (R b).toFinset)
    (m : Motion b rev f) (L : List F) (p : ∀ x ∈ g.f, x ∈ L) (j : Jobs s f L) : False := by
  obtain ⟨σ,a,c⟩ := m
  apply bad
  refine (Copies.dominates (g:=M b s.T) (σ:=σ) (f:=f) ⟨eq.trans a,c,?_⟩).below s.feas
  intro x hx
  have q := p x hx
  have get : Hit s (f x.1) (f x.2.1) (f x.2.2) := by
    clear p
    induction L with
    | nil => simp at q
    | cons y ys ih =>
      rcases List.mem_cons.mp q with rfl|h
      · exact j.1
      exact ih j.2 h
  obtain ⟨y,hy,r⟩ := get
  exact ⟨y,hy,fun i hi => r _ (by simp at hi ⊢; grind)⟩
theorem hitiij {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i i j := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitiik {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i i k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitiji {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i j i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitijj {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i j j := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitijk {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i j k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitiki {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i k i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitikj {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i k j := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitikk {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s i k k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjii {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j i i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjij {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j i j := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjik {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j i k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjji {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j j i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjjk {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j j k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjki {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j k i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjkj {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j k j := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitjkk {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s j k k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkii {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k i i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkij {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k i j := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkik {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k i k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkji {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k j i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkjj {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k j j := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkjk {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k j k := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkki {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k k i := ⟨(i,j,k),h,by simp <;> grind⟩
theorem hitkkj {s : State b t} {i j k : I} (h : Pick s (i,j,k)) :
    Hit s k k j := ⟨(i,j,k),h,by simp <;> grind⟩
end DiskCover.Plantri.FixedRim.Eleven
