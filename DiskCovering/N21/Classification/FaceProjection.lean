import DiskCovering.N21.Classification.LocalBan
import DiskCovering.N21.Classification.AnchorBan
import DiskCovering.N21.Classification.Trail
namespace DiskCover.FaceProjection
open Plantri Real TwentyOne LocalProjection AngleDag ProofDag
abbrev Pattern := List (List ℕ)
variable {n : ℕ} {z : Layout n} {u : ℕ → Fin n} {θ : ℕ → ℝ} {s : ℝ} {F : Pattern}

def Meets (z : Layout n) (u : ℕ → Fin n) (s : ℝ) (F : Pattern) :=
  ∀ f ∈ F, ∃ p : P, ∀ i ∈ f, d p (z (u i)) ≤ s

def pair (F : Pattern) (x y : ℕ) :=
  F.any fun f => f.contains x && f.contains y

def via (F : Pattern) (x y : ℕ) :=
  F.any fun f => f.contains x && f.any fun v => pair F y v

theorem near (m : Meets z u s F) {x y} (e : pair F x y) :
    d (z (u x)) (z (u y)) ≤ 4*s := by
  simp only [pair,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at e
  obtain ⟨f,h,a,b⟩ := e
  obtain ⟨p,q⟩ := m f h
  have r := q _ a
  have t := q _ b
  unfold d at *
  linarith only [r,t,sq_nonneg (2*p.1-(z (u x)).1-(z (u y)).1),
    sq_nonneg (2*p.2-(z (u x)).2-(z (u y)).2)]

theorem via_ok (m : Meets z u s F) {x y} (e : via F x y) :
    ∃ v, d (z (u x)) v ≤ 4*s ∧ d (z (u y)) v ≤ 4*s := by
  simp only [via,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at e
  obtain ⟨f,h,a,v,b,t⟩ := e
  refine ⟨z (u v),near m ?_,near m t⟩
  simp only [pair,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨f,h,a,b⟩

def primitive (F : Pattern) (e : Bound) : Bool :=
  let x := e.src
  let y := e.dst
  let t := if y < x then y+14 else y
  let c := e.cost + (if y < x then 10000000 else 0)
  decide (x < 14 ∧ y < 14 ∧ (
    (x=y ∧ e.cost=0) ∨ (x=y+1 ∧ e.cost=0) ∨ (y=13 ∧ x=0 ∧ e.cost=10000000) ∨
    (x<t ∧ t≤x+5 ∧ ((t=x+1 ∧ c=847000) ∨
      (c=1770000 ∧ pair F x ((t-1)%14)) ∨ (c=2895000 ∧ via F x ((t-1)%14))))))

set_option maxHeartbeats 900000
theorem primitive_ok (lt : s < limit) (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    (m : Meets z u s F) (e : Bound) (ok : primitive F e) : Holds θ e := by
  obtain ⟨x,y,w⟩ := e
  let t := if y < x then y+14 else y
  let c := w + (if y < x then 10000000 else 0)
  simp only [primitive,decide_eq_true_eq] at ok
  simp only [Holds,Grid.B]
  obtain ⟨hx,hy,q⟩ := ok
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨h,l,q⟩
  · simp
  · simpa using sub_nonpos.mpr (a y hy).1
  · have p := (a 13 (by decide)).1
    norm_num [Grid.unit] at p ⊢
    linarith
  change x < t at h
  change t ≤ x+5 at l
  have r := stretched a lap
  have upper := span_sum span lt r h.le (show t ≤ 28 by omega)
  have L : (t:ℝ) ≤ (x:ℝ)+5 := by exact_mod_cast l
  have half : twice θ t - twice θ x ≤ π := by
    unfold TwentyOne.cap Grid.unit at upper
    nlinarith only [upper,mul_le_mul_of_nonneg_right L pi_pos.le,pi_pos]
  have left := (r x (by omega)).2 _ ⟨le_rfl,(r x (by omega)).1⟩
  have right := (r (t-1) (by omega)).2 _ ⟨(r (t-1) (by omega)).1,le_rfl⟩
  dsimp only at left right
  rw [Nat.mod_eq_of_lt hx] at left
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at right
  have k : twice θ t - twice θ x ≤ (c:ℝ)*Grid.unit := by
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
  · simp [t,c,b,TwentyOne.twice,hx,Grid.unit] at k
    unfold Grid.unit
    linarith
  · simpa [t,c,b,TwentyOne.twice,hx,hy] using k

def site (F : Pattern) : Row → Bool
  | .arc i .. => decide (i<14)
  | .rod i k .. => decide (14≤k ∧ k<35 ∧
    ((i<14 ∧ (k-14=i ∨ k-14+1=i ∨ (k-14=13 ∧ i=0))) ∨
     (35 ≤ i ∧ k-14 ∈ F[i-35]?.getD [])))

theorem realize (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) (m : Meets z u s F)
    (j : ℕ) : ∃ p, ∀ r, site F r → incidence p θ j s r := by
  have face (l : ℕ) : ∃ p : P, ∀ i ∈ F[l]?.getD [], d p (z (u i)) ≤ s := by
    cases e : F[l]? with
    | none => exact ⟨(0,0),by simp⟩
    | some f => exact m f (List.mem_of_getElem? e)
  choose v hv using face
  let p := fun i : ℕ => if i < 14 then Plantri.pt (θ i-θ j) else
    Force.turn (θ j) (if i < 35 then z (u (i-14)) else v (i-35))
  refine ⟨p,?_⟩
  intro r h
  cases r with
  | arc i =>
    rw [site,decide_eq_true_eq] at h
    simp [AngleDag.incidence,p,h]
  | rod i k =>
    rw [site,decide_eq_true_eq] at h
    obtain ⟨lo,hi,b⟩ := h
    simp only [AngleDag.incidence,p,ite_eq_right (by omega : ¬k<14),ite_eq_left hi]
    rcases b with ⟨l,g⟩|⟨l,g⟩
    · rw [ite_eq_left l]
      apply Force.ends
      have w := a (k-14) (by omega)
      rcases g with e|e|⟨e,rfl⟩
      · rw [← e]; exact w.2 _ ⟨le_rfl,w.1⟩
      · rw [← e]; exact w.2 _ ⟨w.1,le_rfl⟩
      have t := w.2 _ ⟨w.1,le_rfl⟩
      rw [show k-14+1=14 by omega,lap,Plantri.wrap] at t
      exact t
    · rw [ite_eq_right (by omega : ¬i<14),ite_eq_right (by omega : ¬i<35)]
      exact Force.rotated _ (hv _ _ g)

def Excluded (F : Pattern) : Prop :=
  ∀ {n} {z : Layout n} {u θ s}, s < limit → Arcs z s 14 u θ →
    θ 14=θ 0+2*π → Meets z u s F → False

abbrev Trace := Trail
def verifyCase (F : Pattern) (t : Trace) (rs : List Row) :=
  t.input.all (primitive F) && rs.all (site F) &&
  needs t rs && checkUninflated 131423 500000 rs

theorem exclude {t : Trace} {rs : List Row} (ok : verifyCase F t rs) : Excluded F := by
  intro n z u θ s lt a lap m
  simp only [verifyCase,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨pr,st⟩,paths⟩,ck⟩ := ok
  obtain ⟨p,h⟩ := realize a lap m t.anchor
  apply reject_trail_uninflated (s:=s) (θ:=θ) (p:=p) ck paths
  · exact fun e b => primitive_ok lt a lap m e (pr _ b)
  · norm_num [limit] at lt ⊢; exact lt.le
  · exact fun r b => h _ (st _ b)

def verifyAll : List Pattern → List Trace → List (List Row) → Bool
  | [],[],[] => true
  | f::fs,t::ts,r::rs => verifyCase f t r && verifyAll fs ts rs
  | _,_,_ => false

theorem excludeAll {fs : List Pattern} {ts : List Trace} {db : List (List Row)}
    (ok : verifyAll fs ts db) : ∀ f ∈ fs, Excluded f := by
  induction fs generalizing ts db with
  | nil => simp
  | cons f fs ih =>
    cases ts <;> cases db <;> simp only [verifyAll,Bool.and_eq_true,Bool.false_eq_true] at ok
    exact List.forall_mem_cons.mpr ⟨exclude ok.1,ih ok.2⟩

-- Extra faces and arbitrary relabellings of interior sites are immaterial.
def Occurs (g : Mesh n) (u : ℕ → Fin n) (F : Pattern) :=
  ∀ f ∈ F, ∃ x ∈ g.f, ∀ i ∈ f, u i = x.1 ∨ u i = x.2.1 ∨ u i = x.2.2

theorem no_branch {g : Mesh n} (ban : Excluded F) (lt : s < limit)
    (w : Witness g z s) (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) :
    ¬ Occurs g u F := by
  intro h
  apply ban lt a lap
  intro f m
  obtain ⟨x,hx,k⟩ := h f m
  obtain ⟨p,_,b,c,e⟩ := w.2 _ hx
  refine ⟨p,?_⟩
  intro i hi
  rcases k _ hi with q|q|q <;> rw [q] <;> assumption

def Safe (fs : List Pattern) :=
  ∀ {n} {g : Mesh n} {z : Layout n} {u θ s}, s < limit → Witness g z s →
    Arcs z s 14 u θ → θ 14=θ 0+2*π → ∀ f ∈ fs, ¬ Occurs g u f

theorem safe {fs : List Pattern} {ts : List Trace} {db : List (List Row)}
    (ok : verifyAll fs ts db) : Safe fs := by
  intro n g z u θ s lt w a lap f m
  exact no_branch (excludeAll ok _ m) lt w a lap

theorem safeOfExcluded {fs : List Pattern} (h : ∀ f ∈ fs, Excluded f) : Safe fs := by
  intro n g z u θ s lt w a lap f m
  exact no_branch (h _ m) lt w a lap

theorem excludeAllExplicit (fs : List Pattern) (ts : List Trace) (db : List (List Row))
    (ok : verifyAll fs ts db = true) : ∀ f ∈ fs, Excluded f :=
  excludeAll ok

open Lean in
elab "excludeAll_kernel%" "(" fsS:term ")" "(" tsS:term ")" "(" dbS:term ")" : term => do
  let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let patTy := mkApp (mkConst ``List [.zero]) listNatTy
  let listPatTy := mkApp (mkConst ``List [.zero]) patTy
  let listTraceTy := mkApp (mkConst ``List [.zero]) (mkConst ``AngleDag.Trail)
  let listRowTy := mkApp (mkConst ``List [.zero]) (mkConst ``LocalProjection.Row)
  let dbTy := mkApp (mkConst ``List [.zero]) listRowTy
  let fsE ← Elab.Term.elabTerm fsS (some listPatTy)
  let tsE ← Elab.Term.elabTerm tsS (some listTraceTy)
  let dbE ← Elab.Term.elabTerm dbS (some dbTy)
  let okProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``excludeAllExplicit) #[fsE, tsE, dbE, okProof]

end DiskCover.FaceProjection
