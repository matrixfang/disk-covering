import DiskCovering.N22.Classification.Radial14
import DiskCovering.N22.Classification.Tables.Table14

namespace DiskCover.TwentyTwo.Tree14
open Plantri Plantri.FixedRim TwentyOne Real Frontier
abbrev Site := Fin 22
abbrev Faces := List (Face 22)
abbrev rim := cycle 22 14
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {u : ℕ → Site} {θ : ℕ → ℝ}
variable {L : Faces} {σ : Equiv.Perm Site}

structure Good (g : Mesh 22) (z : Layout 22) (s : ℝ) (u : ℕ → Site) (θ : ℕ → ℝ) : Prop where
  surface : Surface g
  boundary : g.b = rim.toFinset
  poolOK : g.f ⊆ pool (permitted 22 14 10)
  seq : Aligned14 rim u
  arcs : Arcs z s 14 u θ
  lap : θ 14 = θ 0 + 2*π
  hit : Witness g z s
  small : s < cutoff
  origin : ∃ v, d (0,0) (z v) ≤ s
  mark : first 14 g.f
  safe : ∀ group ∈ groups, ∀ F ∈ group, ∀ j < 14, ∀ rev : Bool, ∀ f : ℕ → Site,
    (∀ i < 14, f i = u (index22 14 j rev i)) → ¬ Project22B14.Occurs g f F
  source : ∃ (original : Mesh 22) (τ : Equiv.Perm Site), Disk original ∧ Relabel original g τ
  budget : g.f.card ≤ 28
  stop : ∀ L, terminal = some L → ¬ embeds g rim L.toFinset

def fixes (σ : Equiv.Perm Site) := ∀ e ∈ rim, σ e.1=e.1 ∧ σ e.2=e.2
theorem owner (a : Good g z s u θ) (r : fixes σ) {i : Site} (h : i.val < 14) :
    σ i = u i.val := by
  obtain ⟨b,e,m,l⟩ := a.seq _ h
  have q : e.1=i := l.trans (Fin.ext b)
  exact (congrArg σ q.symm).trans ((r _ m).1.trans l)

theorem fixed14 (a : Good g z s u θ) (τ : Equiv.Perm Site) (r : fixes τ)
    (i : Site) (h : i.val < 14) : τ i=i :=
  (owner a r h).trans (Fin.ext (a.seq _ h).1)

structure Bridge where
  i : Site
  j : Site
  v : Site
  x : ℕ
  y : ℕ

def links (L : Faces) (b : Bridge) :=
  decide (b.i.val < 14 ∧ b.j.val < 14) && linkAt L b.x b.i b.v && linkAt L b.y b.j b.v

theorem linked (a : Good g z s u θ) (r : fixes σ) (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {b : Bridge} (h : links L b) :
    b.i.val < 14 ∧ b.j.val < 14 ∧ edge g (u b.i.val) (σ b.v) ∧ edge g (u b.j.val) (σ b.v) := by
  simp only [links,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨i,j⟩,x⟩,y⟩ := h
  exact ⟨i,j,owner a r i ▸ edge_at ok x,owner a r j ▸ edge_at ok y⟩

def wide (L : Faces) (b : Bridge) :=
  links L b && decide (b.i.val < b.j.val ∧ 4 < min (b.j.val-b.i.val) (14-(b.j.val-b.i.val)))

theorem wide_ok (a : Good g z s u θ) {b : Bridge} (h : wide L b) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  simp only [wide,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,j,e,f⟩ := linked a r ok h.1
  have q : edge g (σ b.v) (u b.j.val) := by
    obtain ⟨x,m,t,v⟩ := f
    exact ⟨x,m,v,t⟩
  have lt := a.small.trans_le (show cutoff ≤ limit by norm_num [cutoff,limit])
  have := shared lt a.hit a.arcs a.lap h.2.1 j e q (by decide)
  omega

open Project22B14
noncomputable section
structure Hit14 where
  group : ℕ
  idx : ℕ
  j : Fin 14
  rev : Bool
  inner : List Site
  rows : List ℕ

def name14 (h : Hit14) (i : ℕ) : Site :=
  if i < 14 then ⟨index22 14 h.j h.rev i,by unfold index22; omega⟩
  else (h.inner[i-14]?).getD 0

def checkRows (L : Faces) (h : Hit14) : Pattern → List ℕ → Bool
  | [],_ => true
  | f::fs,k::ks => (L[k]?).any (fun x => f.all fun i => touch x (name14 h i)) &&
      checkRows L h fs ks
  | _,_ => false

theorem rows_ok (h : Hit14) {σ : Equiv.Perm Site} (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {F : Pattern} {ks : List ℕ} (b : checkRows L h F ks) : Occurs g (σ ∘ name14 h) F := by
  induction F generalizing ks with
  | nil => simp [Occurs]
  | cons f fs ih =>
    cases ks with
    | nil => simp [checkRows] at b
    | cons k ks =>
      simp only [checkRows,Bool.and_eq_true] at b
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · cases e : L[k]? with
        | none => simp [e] at b
        | some x =>
          have v : t.all (fun i => touch x (name14 h i)) := by simpa [e] using b.1
          obtain ⟨y,q,r⟩ := passes (ok x (List.mem_toFinset.mpr (List.mem_of_getElem? e)))
          refine ⟨y,q,?_⟩
          intro i hi
          apply r
          simpa [touch,or_assoc] using List.all_eq_true.mp v i hi
      exact ih b.2 t m

def testHit (L : Faces) (h : Hit14) :=
  (groups[h.group]?).any fun G => (G[h.idx]?).any fun F => checkRows L h F h.rows

theorem hit_ok (a : Good g z s u θ) {h : Hit14} (m : testHit L h) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  unfold testHit at m
  cases e : groups[h.group]? with
  | none => rw [e] at m; contradiction
  | some G =>
    rw [e] at m
    change (G[h.idx]?).any (fun F => checkRows L h F h.rows) = true at m
    cases p : G[h.idx]? with
    | none => rw [p] at m; contradiction
    | some F =>
      rw [p] at m
      change checkRows L h F h.rows = true at m
      apply a.safe G (List.mem_of_getElem? e) F (List.mem_of_getElem? p) h.j h.j.isLt h.rev
        (σ ∘ name14 h) _ (rows_ok h ok m)
      intro i hi
      simp only [Function.comp_apply,name14,ite_eq_left hi]
      exact owner a r (Nat.mod_lt _ (by decide : 0 < 14))

inductive Tree where
  | split (i j : Site) (m : ℕ) (kids : List (Site × Tree))
  | far (b : Bridge)
  | order (ts : List (Claim 22)) (a : ℕ)
  | cross (i j k l x y : Site) (a b c d : ℕ)
  | origin (ts : Rays 22)
  | budget (js : List (Pair 22))
  | target
  | pattern (h : Hit14)
  | ref (idx : ℕ)

def verify (refs : List Faces) : ℕ → Faces → Tree → Bool
  | 0,_,_ => false
  | fuel+1,L,t => match t with
    | .split i j m kids => splitCheck14 rim L i j m (kids.map Prod.fst) &&
        kids.all (fun child => verify refs fuel ((i,j,child.1)::L) child.2)
    | .far b => wide L b
    | .order ts a => orderCut 14 L ts a
    | .cross i j k l x y a b c d => crosses 14 L i j k l x y a b c d
    | .origin ts => blocked L ts
    | .budget js => exhausted rim L 28 js
    | .target => terminal == some L
    | .pattern h => testHit L h
    | .ref i => refs[i]? == some L

def Closed (L : Faces) :=
  ∀ {g z s u θ}, Good g z s u θ → ¬ viable g rim L

theorem checked {refs : List Faces} (r : ∀ f ∈ refs, Closed f) {fuel} {t : Tree}
    (h : verify refs fuel L t) : Closed L := by
  intro g z s u θ a emb
  induction fuel generalizing L t with
  | zero => simp [verify] at h
  | succ fuel ih =>
    cases t with
    | split i j m kids =>
      simp only [verify,Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨k,mk,e⟩ := split_ok14 a.surface a.boundary
        (simple_ok a.surface a.poolOK a.seq) h.1 emb
      obtain ⟨⟨v,t⟩,mv,rfl⟩ := List.mem_map.mp mk
      exact ih (h.2 _ mv) e
    | far b => exact wide_ok a (b:=b) h emb.2
    | order ts j => exact order_ok (ts:=ts) (a:=j) a.surface a.mark (fixed14 a) h emb.2
    | cross i j k l x y w v q p =>
      obtain ⟨o,τ,d,iso⟩ := a.source
      exact crosses_ok (i:=i) (j:=j) (k:=k) (l:=l) (x:=x) (y:=y) (a:=w) (b:=v)
        (c:=q) (d:=p) d iso a.boundary h emb.2
    | origin ts => exact blocked_ok (rs:=ts) a.seq a.hit a.small a.origin a.arcs a.lap h emb.2
    | budget js => exact exhausted_ok (jobs:=js) a.surface a.boundary a.budget emb.1 h emb.2
    | target => exact a.stop L (by simpa [verify] using h) emb.2
    | pattern x => exact hit_ok a (h:=x) h emb.2
    | ref i =>
      have v : refs[i]? = some L := by simpa [verify] using h
      exact r L (List.mem_of_getElem? v) a emb

end
end DiskCover.TwentyTwo.Tree14
