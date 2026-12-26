import DiskCovering.N21.Classification.FastSpan
namespace DiskCover.Frontier
open Plantri Plantri.FixedRim TwentyOne Finset
variable {n B : ℕ} {g : Mesh n} {L : List (Face n)} {R : List (Pair n)}
variable {i j k : Fin n} {σ : Equiv.Perm (Fin n)}

theorem following {f : Face n} (p : sideOf (i,j) f) (q : sideOf (j,k) f)
    (d : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) : tip f i=k := by
  obtain ⟨a,b,c⟩ := f
  simp [sideOf] at p q
  simp only [tip] at *
  grind

def follows (L : List (Face n)) (a : ℕ) (i j k : Fin n) :=
  match L[a]? with
  | none => false
  | some f => decide (sideOf (i,j) f ∧ sideOf (j,k) f)

theorem tip_at (surf : Surface g) (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {a} (e : follows L a i j k) : ∃ y ∈ g.f, sideOf (σ i,σ j) y ∧ tip y (σ i)=σ k := by
  unfold follows at e
  cases h : L[a]? with
  | none => simp [h] at e
  | some x =>
    obtain ⟨y,m,l⟩ := ok x (List.mem_toFinset.mpr (List.mem_of_getElem? h))
    simp only [h,decide_eq_true_eq] at e
    have trans {u v} (p : sideOf (u,v) x) : sideOf (σ u,σ v) y := by
      rw [← sides_mem,l,side_relabel,sides_mem]
      exact p
    exact ⟨y,m,trans e.1,following (trans e.1) (trans e.2) (surf.2.2.2 y m)⟩

abbrev Claim (n : ℕ) := Option (Fin n × ℕ)
def readTip (ts : List (Claim n)) (i : ℕ) := (ts[i]?.join).map Prod.fst

def attest (B : ℕ) (L : List (Face n)) (ts : List (Claim n)) (i : ℕ) :=
  match ts[i]?.join with
  | none => true
  | some (v,a) =>
    if hi : i<n then
      if hj : (i+1)%B<n then follows L a ⟨i,hi⟩ ⟨(i+1)%B,hj⟩ v
      else false
    else false

def lowerBit (x y : Option (Fin n)) :=
  match x,y with
  | some v,some w => v==w
  | _,_ => false

def upperBit (x y : Option (Fin n)) :=
  match x,y with
  | some v,some w => v==w
  | _,_ => true

def orderCut (B : ℕ) (L : List (Face n)) (ts : List (Claim n)) (a : ℕ) :=
  let f := readTip ts
  decide (a<B) && (List.range B).all (attest B L ts) &&
    decide (score B (fun i => upperBit (f i) (f ((i+1)%B))) 0 <
            score B (fun i => lowerBit (f i) (f ((i+1)%B))) a)

theorem rank_mono {a : ℕ} (pos : 0<B) {p q : ℕ → Bool}
    (h : ∀ i < B, p i = true → q i = true) : score B p a ≤ score B q a := by
  apply sum_le_sum
  intro i _
  split
  · rename_i e
    rw [ite_eq_left (h _ (Nat.mod_lt _ pos) e)]
  exact Nat.zero_le _

theorem order_ok {ts : List (Claim n)} {a}
    (surf : Surface g) (mark : first B g.f)
    (fixed : ∀ τ : Equiv.Perm (Fin n), (∀ e ∈ R, τ e.1=e.1 ∧ τ e.2=e.2) →
      ∀ v : Fin n, v.val < B → τ v=v)
    (h : orderCut B L ts a) : ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  simp only [orderCut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨ha,p⟩,bad⟩ := h
  have pos : 0<B := by omega
  have fact (i : ℕ) (hi : i<B) (v : Fin n) (hv : readTip ts i = some v) :
      σ v ∈ tips B g.f i := by
    have c := p i (List.mem_range.mpr hi)
    unfold readTip at hv
    unfold attest at c
    cases t : ts[i]?.join with
    | none => simp [t] at hv
    | some x =>
      obtain ⟨w,b⟩ := x
      simp only [t,Option.map_some,Option.some.injEq] at hv
      subst w
      simp only [t] at c
      split at c
      · rename_i hn
        split at c
        · rename_i jm
          obtain ⟨y,m,q,u⟩ := tip_at surf ok c
          rw [fixed σ rim ⟨i,hn⟩ hi,fixed σ rim ⟨(i+1)%B,jm⟩ (Nat.mod_lt _ pos)] at q
          rw [fixed σ rim ⟨i,hn⟩ hi] at u
          unfold tips
          rw [dite_eq_left hn,dite_eq_left jm]
          exact mem_image.mpr ⟨y,mem_filter.mpr ⟨m,q⟩,u⟩
        contradiction
      contradiction
  unfold first at mark
  have cmp := of_decide_eq_true (List.all_eq_true.mp mark a (List.mem_range.mpr ha))
  apply bad.not_ge
  refine le_trans ?_ (le_trans cmp ?_)
  · apply rank_mono pos
    intro i hi e
    unfold lowerBit at e
    split at e
    · rename_i v w q r
      have t : v=w := by simpa using e
      subst w
      exact decide_eq_true ⟨σ v,fact _ hi _ q,fact _ (Nat.mod_lt _ pos) _ r⟩
    contradiction
  apply rank_mono pos
  intro i hi e
  unfold upperBit
  split
  · rename_i v w q r
    exact beq_iff_eq.mpr (σ.injective ((of_decide_eq_true e) _ (fact _ hi _ q)
      _ (fact _ (Nat.mod_lt _ pos) _ r)))
  rfl

#print axioms order_ok
end DiskCover.Frontier
