import DiskCovering.N21.Classification.FaceProjection

namespace DiskCover.RimProjection
open Plantri Real TwentyOne LocalProjection AngleDag ProofDag FaceProjection
variable {n B N : ℕ} {z : Layout n} {u : ℕ → Fin n} {θ : ℕ → ℝ} {s : ℝ} {F : Pattern}

-- B counts rim positions, N is the offset reserved for all site labels.
noncomputable def doubled (B : ℕ) (θ : ℕ → ℝ) (i : ℕ) := if i < B then θ i else θ (i-B)+2*π

theorem twoTurns (a : Arcs z s B u θ) (lap : θ B = θ 0 + 2*π) :
    Arcs z s (B+B) (fun i => u (i%B)) (doubled B θ) := by
  intro i hi
  unfold doubled
  dsimp only
  by_cases h : i < B
  · rw [ite_eq_left h,Nat.mod_eq_of_lt h]
    split
    · exact a _ h
    have e : i+1 = B := by omega
    have q := a i h
    rw [e,lap] at q
    rw [e,Nat.sub_self]
    exact q
  rw [ite_eq_right h,ite_eq_right (by omega : ¬i+1<B),Nat.mod_eq_sub_mod (by omega),
    Nat.mod_eq_of_lt (by omega : i-B<B),show i+1-B=i-B+1 by omega]
  obtain ⟨o,b⟩ := a (i-B) (by omega)
  refine ⟨by linarith,?_⟩
  rintro x ⟨l,r⟩
  have v := b (x-2*π) ⟨by linarith,by linarith⟩
  rw [← Plantri.wrap (x-2*π),sub_add_cancel] at v
  exact v

def primitive (B : ℕ) (F : Pattern) (e : Bound) : Bool :=
  let x := e.src
  let y := e.dst
  let t := if y < x then y+B else y
  let c := e.cost + (if y < x then 10000000 else 0)
  decide (x < B ∧ y < B ∧ (
    (x=y ∧ e.cost=0) ∨ (x=y+1 ∧ e.cost=0) ∨ (y+1=B ∧ x=0 ∧ e.cost=10000000) ∨
    (x<t ∧ t≤x+5 ∧ ((t=x+1 ∧ c=847000) ∨
      (c=1770000 ∧ pair F x ((t-1)%B)) ∨ (c=2895000 ∧ via F x ((t-1)%B))))))

set_option maxHeartbeats 900000
theorem primitive_ok (lt : s < limit) (a : Arcs z s B u θ) (lap : θ B=θ 0+2*π)
    (m : Meets z u s F) (e : Bound) (ok : primitive B F e) : Holds θ e := by
  obtain ⟨x,y,w⟩ := e
  let t := if y < x then y+B else y
  let c := w + (if y < x then 10000000 else 0)
  simp only [primitive,decide_eq_true_eq] at ok
  simp only [Holds,Grid.B]
  obtain ⟨hx,hy,q⟩ := ok
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨eq,rfl,rfl⟩|⟨h,l,q⟩
  · simp
  · simpa using sub_nonpos.mpr (a y hy).1
  · have p := (a y hy).1
    rw [eq,lap] at p
    norm_num [Grid.unit] at p ⊢
    linarith
  change x < t at h
  change t ≤ x+5 at l
  have r := twoTurns a lap
  have bound : t ≤ B+B := by unfold t; split <;> omega
  have upper := span_sum span lt r h.le bound
  have L : (t:ℝ) ≤ (x:ℝ)+5 := by exact_mod_cast l
  have half : doubled B θ t - doubled B θ x ≤ π := by
    unfold TwentyOne.cap Grid.unit at upper
    nlinarith only [upper,mul_le_mul_of_nonneg_right L pi_pos.le,pi_pos]
  have left := (r x (by omega)).2 _ ⟨le_rfl,(r x (by omega)).1⟩
  have right := (r (t-1) (by omega)).2 _ ⟨(r (t-1) (by omega)).1,le_rfl⟩
  dsimp only at left right
  rw [Nat.mod_eq_of_lt hx] at left
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at right
  have k : doubled B θ t - doubled B θ x ≤ (c:ℝ)*Grid.unit := by
    rcases q with ⟨eq,cost⟩|⟨cost,edge⟩|⟨cost,edge⟩
    · change c=847000 at cost
      change t=x+1 at eq
      simpa [cost,eq,TwentyOne.cap] using upper
    · change c=1770000 at cost
      rw [cost]
      push_cast
      exact direct lt half left right (near m edge)
    · change c=2895000 at cost
      obtain ⟨v,b,d⟩ := via_ok m edge
      rw [cost]
      push_cast
      exact hop lt half left right b d
  by_cases b : y < x
  · simp [t,c,b,doubled,hx,Grid.unit] at k
    unfold Grid.unit
    linarith
  · simpa [t,c,b,doubled,hx,hy] using k

def site (B N : ℕ) (F : Pattern) : Row → Bool
  | .arc i .. => decide (i<B)
  | .rod i k .. => decide (B≤k ∧ k<(B+N) ∧
    ((i<B ∧ (k-B=i ∨ k-B+1=i ∨ (k-B+1=B ∧ i=0))) ∨
     ((B+N) ≤ i ∧ k-B ∈ F[i-(B+N)]?.getD [])))

theorem realize (a : Arcs z s B u θ) (lap : θ B=θ 0+2*π) (m : Meets z u s F)
    (j : ℕ) : ∃ p, ∀ r, site B N F r → incidence p θ j s r := by
  have face (l : ℕ) : ∃ p : P, ∀ i ∈ F[l]?.getD [], d p (z (u i)) ≤ s := by
    cases e : F[l]? with
    | none => exact ⟨(0,0),by simp⟩
    | some f => exact m f (List.mem_of_getElem? e)
  choose v hv using face
  let p := fun i : ℕ => if i < B then Plantri.pt (θ i-θ j) else
    Force.turn (θ j) (if i < (B+N) then z (u (i-B)) else v (i-(B+N)))
  refine ⟨p,?_⟩
  intro r h
  cases r with
  | arc i =>
    rw [site,decide_eq_true_eq] at h
    simp [AngleDag.incidence,p,h]
  | rod i k =>
    rw [site,decide_eq_true_eq] at h
    obtain ⟨lo,hi,b⟩ := h
    simp only [AngleDag.incidence,p,ite_eq_right (by omega : ¬k<B),ite_eq_left hi]
    rcases b with ⟨l,g⟩|⟨l,g⟩
    · rw [ite_eq_left l]
      apply Force.ends
      have w := a (k-B) (by omega)
      rcases g with e|e|⟨e,rfl⟩
      · rw [← e]; exact w.2 _ ⟨le_rfl,w.1⟩
      · rw [← e]; exact w.2 _ ⟨w.1,le_rfl⟩
      have t := w.2 _ ⟨w.1,le_rfl⟩
      rw [show k-B+1=B by omega,lap,Plantri.wrap] at t
      exact t
    · rw [ite_eq_right (by omega : ¬i<B),ite_eq_right (by omega : ¬i<(B+N))]
      exact Force.rotated _ (hv _ _ g)

def Excluded (B : ℕ) (F : Pattern) : Prop :=
  ∀ {n} {z : Layout n} {u θ s}, s < limit → Arcs z s B u θ →
    θ B=θ 0+2*π → Meets z u s F → False


def verifyCase (B N : ℕ) (F : Pattern) (t : Trace) (rs : List Row) :=
  t.input.all (primitive B F) && rs.all (site B N F) &&
  needs t rs && checkUninflated 131423 500000 rs

theorem exclude {t : Trace} {rs : List Row} (ok : verifyCase B N F t rs) : Excluded B F := by
  intro n z u θ s lt a lap m
  simp only [verifyCase,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨pr,st⟩,paths⟩,ck⟩ := ok
  obtain ⟨p,h⟩ := realize (N:=N) a lap m t.anchor
  apply reject_trail_uninflated (s:=s) (θ:=θ) (p:=p) ck paths
  · exact fun e b => primitive_ok lt a lap m e (pr _ b)
  · norm_num [limit] at lt ⊢; exact lt.le
  · exact fun r b => h _ (st _ b)

def verifyAll (B N : ℕ) : List Pattern → List Trace → List (List Row) → Bool
  | [],[],[] => true
  | f::fs,t::ts,r::rs => verifyCase B N f t r && verifyAll B N fs ts rs
  | _,_,_ => false

theorem excludeAll {fs : List Pattern} {ts : List Trace} {db : List (List Row)}
    (ok : verifyAll B N fs ts db) : ∀ f ∈ fs, Excluded B f := by
  induction fs generalizing ts db with
  | nil => simp
  | cons f fs ih =>
    cases ts <;> cases db <;> simp only [verifyAll,Bool.and_eq_true,Bool.false_eq_true] at ok
    exact List.forall_mem_cons.mpr ⟨exclude ok.1,ih ok.2⟩

theorem excludeAllExplicit (B N : ℕ) (fs : List Pattern) (ts : List Trace) (db : List (List Row))
    (ok : verifyAll B N fs ts db = true) : ∀ f ∈ fs, Excluded B f :=
  excludeAll ok

open Lean in
elab "rimExcludeAll_kernel%" "(" bS:term ")" "(" nS:term ")"
    "(" fsS:term ")" "(" tsS:term ")" "(" dbS:term ")" : term => do
  let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let patTy := mkApp (mkConst ``List [.zero]) listNatTy
  let listPatTy := mkApp (mkConst ``List [.zero]) patTy
  let listTraceTy := mkApp (mkConst ``List [.zero]) (mkConst ``AngleDag.Trail)
  let listRowTy := mkApp (mkConst ``List [.zero]) (mkConst ``LocalProjection.Row)
  let dbTy := mkApp (mkConst ``List [.zero]) listRowTy
  let bE ← Elab.Term.elabTerm bS (some (mkConst ``Nat))
  let nE ← Elab.Term.elabTerm nS (some (mkConst ``Nat))
  let fsE ← Elab.Term.elabTerm fsS (some listPatTy)
  let tsE ← Elab.Term.elabTerm tsS (some listTraceTy)
  let dbE ← Elab.Term.elabTerm dbS (some dbTy)
  let okProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``excludeAllExplicit) #[bE, nE, fsE, tsE, dbE, okProof]

end DiskCover.RimProjection
