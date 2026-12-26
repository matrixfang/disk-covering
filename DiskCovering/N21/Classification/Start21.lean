import DiskCovering.N11.Classification.Unique
import DiskCovering.N21.Classification.Layer21
namespace DiskCover.TwentyOne
open Finset Plantri Plantri.FixedRim Real
variable {n l : ℕ} {g h : Mesh n} {σ : Equiv.Perm (Fin n)}

-- The tip is the site following the directed rim side in its oriented face.
def tip (x : Face n) (i : Fin n) :=
  if x.1 = i then x.2.2 else if x.2.1 = i then x.1 else x.2.1

theorem tagExists (d : Disk g) :
    ∃ tag : Fin n → Fin n → Fin n, ∀ i j x, x ∈ g.f → sideOf (i,j) x → tip x i = tag i j := by
  classical
  have one (i j : Fin n) : ∃ v, ∀ x ∈ g.f, sideOf (i,j) x → tip x i = v := by
    by_cases e : has g i j
    · obtain ⟨y,m,s⟩ := e
      exact ⟨tip y i,fun x a b => by rw [unique_sides d x a y m _ b s]⟩
    exact ⟨i,fun x m s => False.elim (e ⟨x,m,s⟩)⟩
  choose tag ht using one
  exact ⟨tag,ht⟩

set_option maxHeartbeats 1500000 in
theorem tagMap (d : Disk g) (iso : Relabel g h σ) {tag : Fin n → Fin n → Fin n}
    (ht : ∀ i j x, x ∈ g.f → sideOf (i,j) x → tip x i = tag i j)
    (i j : Fin n) (x : Face n) (m : x ∈ h.f) (p : sideOf (σ i,σ j) x) :
    tip x (σ i) = σ (tag i j) := by
  obtain ⟨⟨a,b,c⟩,q,f⟩ := iso.2.1 x m
  have ab : a ≠ b := by rintro rfl; exact (good d).1 _ ⟨_,q,.inl rfl⟩
  have bc : b ≠ c := by rintro rfl; exact (good d).1 _ ⟨_,q,.inr (.inl rfl)⟩
  have ca : c ≠ a := by rintro rfl; exact (good d).1 _ ⟨_,q,.inr (.inr rfl)⟩
  have e : sideOf (i,j) (a,b,c) := by
    rcases f with rfl|rfl|rfl <;> simp [sideOf] at p ⊢ <;> tauto
  rw [← ht i j _ q e]
  rcases e with e|e|e <;> simp only [Prod.mk.injEq] at e <;>
    rcases e with ⟨rfl,rfl⟩ <;> rcases f with rfl|rfl|rfl <;> simp_all [tip] <;> grind

def score (l : ℕ) (bit : ℕ → Bool) (a : ℕ) :=
  ∑ i ∈ range l, if bit ((a+i)%l) then 2^(l-1-i) else (0:ℕ)

def Best (l : ℕ) (f : ℕ → Fin n) :=
  ∀ a < l, score l (fun i => decide (f i = f ((i+1)%l))) a ≤
    score l (fun i => decide (f i = f ((i+1)%l))) 0

theorem best_shift (f : ℕ → Fin n) (hl : 0 < l) :
    ∃ a < l, Best l (fun i => f ((a+i)%l)) := by
  let bits := fun i => decide (f i = f ((i+1)%l))
  obtain ⟨a,m,t⟩ := exists_max_image (range l) (score l bits) (nonempty_range_iff.mpr hl.ne')
  refine ⟨a,mem_range.mp m,?_⟩
  have eq (j : ℕ) : score l (fun i => decide (f ((a+i)%l) = f ((a+(i+1)%l)%l))) j =
      score l bits ((a+j)%l) := by
    unfold score bits
    apply sum_congr rfl
    intro i _
    simp only [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  intro j _
  rw [eq,eq,Nat.add_zero,Nat.mod_eq_of_lt (mem_range.mp m)]
  exact t _ (mem_range.mpr (Nat.mod_lt _ hl))

def tips (l : ℕ) (A : Pack n) (i : ℕ) : Finset (Fin n) :=
  if a : i < n then
    if b : (i+1)%l < n then
      (A.filter (sideOf (⟨i,a⟩,⟨(i+1)%l,b⟩))).image fun x => tip x ⟨i,a⟩
    else ∅
  else ∅

def first (l : ℕ) (A : Pack n) : Bool :=
  let T := tips l A
  let lo := fun i => decide (∃ x ∈ T i, x ∈ T ((i+1)%l))
  let hi := fun i => decide (∀ x ∈ T i, ∀ y ∈ T ((i+1)%l), x=y)
  (List.range l).all fun a => decide (score l lo a ≤ score l hi 0)

theorem first_ok (hl : 0 < l) {f : ℕ → Fin n} (best : Best l f) (A : Pack n)
    (fix : ∀ i < l, ∀ v ∈ tips l A i, v = f i) : first l A = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply decide_eq_true
  refine le_trans ?_ ((best a (List.mem_range.mp ha)).trans ?_)
  · apply sum_le_sum
    intro i _
    simp only [decide_eq_true_eq]
    split
    · rename_i h
      obtain ⟨v,p,q⟩ := h
      rw [ite_eq_left ((fix _ (Nat.mod_lt _ hl) v p).symm.trans (fix _ (Nat.mod_lt _ hl) v q))]
    exact Nat.zero_le _
  apply sum_le_sum
  intro i _
  simp only [decide_eq_true_eq]
  split
  · rename_i e
    rw [ite_eq_left (by
      intro x p y q
      rw [fix _ (Nat.mod_lt _ hl) x p,fix _ (Nat.mod_lt _ hl) y q,e])]
  exact Nat.zero_le _

#print axioms first_ok
#print axioms best_shift
end DiskCover.TwentyOne

namespace DiskCover.TwentyOne
open Finset Plantri Plantri.FixedRim Real
variable {n l : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem roll {a : ℕ} (ha : a < l) (close : u l = u 0) (lap : θ l = θ 0 + 2*π)
    (inj : ∀ i < l, ∀ j < l, u i = u j → i = j)
    (edges : ∀ x, x ∈ g.b ↔ ∃ i < l, x = (u i, u (i+1)))
    (arcs : Arcs z s l u θ) :
    let v := fun i => u ((a+i)%l)
    v l = v 0 ∧ (∀ i < l, ∀ j < l, v i = v j → i = j) ∧
    (∀ x, x ∈ g.b ↔ ∃ i < l, x = (v i, v (i+1))) ∧
    ∃ t, Arcs z s l v t ∧ t l = t 0 + 2*π := by
  let v := fun i => u ((a+i)%l)
  have hl : 0 < l := by omega
  have md (i : ℕ) (hi : i < l) : (a+i)%l = if a+i < l then a+i else a+i-l := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have step (i : ℕ) : v (i+1) = u ((a+i)%l+1) := by
    unfold v
    rw [← Nat.add_assoc,← Nat.mod_add_mod]
    have b := Nat.mod_lt (a+i) hl
    by_cases p : (a+i)%l+1 < l
    · rw [Nat.mod_eq_of_lt p]
    rw [show (a+i)%l+1 = l by omega,Nat.mod_self,close]
  refine ⟨by simp,?_,?_,?_⟩
  · intro i hi j hj eq
    have e := inj _ (Nat.mod_lt _ hl) _ (Nat.mod_lt _ hl) eq
    rw [md i hi,md j hj] at e
    split_ifs at e <;> omega
  · intro x
    rw [edges]
    constructor
    · rintro ⟨i,hi,rfl⟩
      let j := if a ≤ i then i-a else l+i-a
      have hj : j < l := by unfold j; split <;> omega
      have eq : (a+j)%l = i := by rw [md j hj]; unfold j; split_ifs <;> omega
      refine ⟨j,hj,?_⟩
      change _ = (v j,v (j+1))
      rw [step,show v j = u i by unfold v; rw [eq],eq]
    rintro ⟨i,hi,rfl⟩
    exact ⟨_,Nat.mod_lt (a+i) hl,Prod.ext rfl (step i)⟩
  let t := fun i => if a+i < l then θ (a+i) else θ (a+i-l)+2*π
  refine ⟨t,?_,by simp [t,ha]⟩
  intro i hi
  have r := arcs _ (Nat.mod_lt (a+i) hl)
  change t i ≤ t (i+1) ∧ ∀ x ∈ Set.Icc (t i) (t (i+1)), DiskCover.d (Plantri.pt x) (z (v i)) ≤ s
  unfold t v
  rw [md i hi,← Nat.add_assoc]
  rw [md i hi] at r
  by_cases p : a+i < l
  · simp only [ite_eq_left p] at r ⊢
    split
    · exact r
    have e : a+i+1=l := by omega
    rw [e,lap] at r
    rw [e,Nat.sub_self]
    exact r
  simp only [ite_eq_right p,ite_eq_right (show ¬a+i+1<l by omega),
    show a+i+1-l=a+i-l+1 by omega] at r ⊢
  refine ⟨by linarith [r.1],?_⟩
  rintro x ⟨lo,up⟩
  have q := r.2 (x-2*π) ⟨by linarith,by linarith⟩
  rw [← Plantri.wrap (x-2*π),sub_add_cancel] at q
  exact q

#print axioms roll
end DiskCover.TwentyOne

namespace DiskCover.TwentyOne
open Finset Plantri Plantri.FixedRim Real
variable {n k : ℕ} {α t : ℝ}
-- Adapted from SpanGenerate.generate_ordered, choosing the starting
-- side before normalization so that every subpack passes the test.
theorem generate_best {g : Mesh n} (d : Disk g) (w : FeasibleBelow t g)
    (bound : SpanBound t α k) (size : g.b.card ≤ 2*k) (hn : g.b.card ≤ n) :
    ∃ h ∈ layer n g.b.card k, ∃ (σ : Equiv.Perm (Fin n)) (u : ℕ → Fin n)
        (θ : ℕ → ℝ) (z : Layout n) (s : ℝ), Relabel g h σ ∧
        (∀ i, i < g.b.card → (σ (u i)).val = i) ∧ s < t ∧ Witness g z s ∧
        Arcs z s g.b.card u θ ∧ θ g.b.card = θ 0 + 2*π ∧
        ∀ A ⊆ h.f, first g.b.card A = true := by
  obtain ⟨z,s,lt,w⟩ := w
  obtain ⟨l,hl,u₀,θ₀,c₀,l₀,i₀,e₀,a₀⟩ := w.1
  obtain ⟨tag,ht⟩ := tagExists d
  let f := fun i => tag (u₀ i) (u₀ (i+1))
  obtain ⟨r,hr,top⟩ := best_shift f (show 0 < l by omega)
  let u := fun i => u₀ ((r+i)%l)
  obtain ⟨close,inj,edges,θ,arcs,lap⟩ := roll (g:=g) (z:=z) (s:=s) hr c₀ l₀ i₀ e₀ a₀
  have card : l = g.b.card := by
    rw [← card_range l]
    apply card_bij (fun i _ => (u i,u (i+1)))
    · exact fun i h => (edges _).mpr ⟨i,mem_range.mp h,rfl⟩
    · exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
    intro x m
    obtain ⟨i,h,rfl⟩ := (edges _).mp m
    exact ⟨i,mem_range.mpr h,rfl⟩
  rw [← card] at size hn ⊢
  obtain ⟨σ,seq,b⟩ := normalize hn close inj edges
  have ok : ∀ i j, has g i j → permitted n l k (σ i) (σ j) = true := by
    intro i j h
    rw [permitted,decide_eq_true_eq]
    by_cases x : l ≤ (σ i).val
    · exact .inl x
    by_cases y : l ≤ (σ j).val
    · exact .inr (.inl y)
    refine .inr (.inr ⟨fun p => ((good d).2 j i ((b j i).mp p)).2 h,?_⟩)
    have neq : (σ i).val ≠ (σ j).val := by
      intro e
      obtain rfl := σ.injective (Fin.ext e)
      exact (good d).1 _ h
    have p : u (σ i).val = i := σ.injective (Fin.ext (seq _ (by omega)))
    have q : u (σ j).val = j := σ.injective (Fin.ext (seq _ (by omega)))
    have a : Arcs z s l u θ := arcs
    rcases lt_or_gt_of_ne neq with r|r
    · simp only [max_eq_right r.le,min_eq_left r.le]
      exact diagonal_span bound lt w a lap r (by omega) (by rw [p,q]; exact (linked h).1) size
    simp only [max_eq_left r.le,min_eq_right r.le]
    exact diagonal_span bound lt w a lap r (by omega) (by rw [p,q]; exact (linked h).2) size
  obtain ⟨h,m,e⟩ := generated d σ b ok
  refine ⟨h,m,σ,u,θ,z,s,e,seq,lt,w,arcs,lap,?_⟩
  intro A sub
  let F := fun i => σ (f ((r+i)%l))
  have best : Best l F := by
    unfold Best F
    simpa [Best] using top
  apply first_ok (by omega : 0 < l) best
  intro i hi v hv
  unfold tips at hv
  split at hv
  · rename_i i₁
    split at hv
    · rename_i i₂
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨m,p⟩ := mem_filter.mp hx
      have h₁ : σ (u i) = ⟨i,i₁⟩ := Fin.ext (seq i hi)
      have h₂ : σ (u (i+1)) = ⟨(i+1)%l,i₂⟩ := by
        by_cases small : i+1<l
        · exact Fin.ext ((seq _ small).trans (Nat.mod_eq_of_lt small).symm)
        apply Fin.ext
        change (σ (u (i+1))).val = (i+1)%l
        rw [show i+1=l by omega,show u l = u 0 from close,Nat.mod_self]
        exact seq 0 (by omega)
      rw [← h₁,← h₂] at p
      rw [← h₁,tagMap d e ht _ _ x (sub m) p]
      have step : u (i+1) = u₀ ((r+i)%l+1) := by
        unfold u
        rw [← Nat.add_assoc,← Nat.mod_add_mod]
        have q := Nat.mod_lt (r+i) (show 0<l by omega)
        by_cases t : (r+i)%l+1 < l
        · rw [Nat.mod_eq_of_lt t]
        rw [show (r+i)%l+1=l by omega,Nat.mod_self,c₀]
      rw [step]
    contradiction
  contradiction


#print axioms generate_best
end DiskCover.TwentyOne
