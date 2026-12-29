import Radial15
import Table15

namespace DiskCover.Independent23.Tree15
open Plantri Plantri.FixedRim TwentyOne Real Frontier
abbrev Site := Fin 23
abbrev Faces := List (Face 23)
abbrev rim := cycle 23 15
variable {g : Mesh 23} {z : Layout 23} {s : ℝ} {u : ℕ → Site} {θ : ℕ → ℝ}
variable {L : Faces} {σ : Equiv.Perm Site}

structure Good (g : Mesh 23) (z : Layout 23) (s : ℝ) (u : ℕ → Site) (θ : ℕ → ℝ) : Prop where
  surface : Surface g
  boundary : g.b = rim.toFinset
  poolOK : g.f ⊆ pool (permitted 23 15 10)
  seq : Aligned15 rim u
  arcs : Arcs z s 15 u θ
  lap : θ 15 = θ 0 + 2*π
  hit : Witness g z s
  small : s < cutoff
  origin : ∃ v, d (0,0) (z v) ≤ s
  mark : first 15 g.f
  safe : ∀ group ∈ groups, ∀ F ∈ group, ∀ j < 15, ∀ rev : Bool, ∀ f : ℕ → Site,
    (∀ i < 15, f i = u (index23 15 j rev i)) → ¬ Project23B15.Occurs g f F
  source : ∃ (original : Mesh 23) (τ : Equiv.Perm Site), Disk original ∧ Relabel original g τ
  budget : g.f.card ≤ 29
  stop : ∀ L, terminal = some L → ¬ embeds g rim L.toFinset

def fixes (σ : Equiv.Perm Site) := ∀ e ∈ rim, σ e.1=e.1 ∧ σ e.2=e.2
theorem owner (a : Good g z s u θ) (r : fixes σ) {i : Site} (h : i.val < 15) :
    σ i = u i.val := by
  obtain ⟨b,e,m,l⟩ := a.seq _ h
  have q : e.1=i := l.trans (Fin.ext b)
  exact (congrArg σ q.symm).trans ((r _ m).1.trans l)

theorem fixed15 (a : Good g z s u θ) (τ : Equiv.Perm Site) (r : fixes τ)
    (i : Site) (h : i.val < 15) : τ i=i :=
  (owner a r h).trans (Fin.ext (a.seq _ h).1)

structure Bridge where
  i : Site
  j : Site
  v : Site
  x : ℕ
  y : ℕ

def links (L : Faces) (b : Bridge) :=
  decide (b.i.val < 15 ∧ b.j.val < 15) && linkAt L b.x b.i b.v && linkAt L b.y b.j b.v

theorem linked (a : Good g z s u θ) (r : fixes σ) (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {b : Bridge} (h : links L b) :
    b.i.val < 15 ∧ b.j.val < 15 ∧ edge g (u b.i.val) (σ b.v) ∧ edge g (u b.j.val) (σ b.v) := by
  simp only [links,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨i,j⟩,x⟩,y⟩ := h
  exact ⟨i,j,owner a r i ▸ edge_at ok x,owner a r j ▸ edge_at ok y⟩

def wide (L : Faces) (b : Bridge) :=
  links L b && decide (b.i.val < b.j.val ∧ 5 < min (b.j.val-b.i.val) (15-(b.j.val-b.i.val)))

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

open Project23B15
noncomputable section
structure Hit15 where
  group : ℕ
  idx : ℕ
  j : Fin 15
  rev : Bool
  inner : List Site
  rows : List ℕ

def name15 (h : Hit15) (i : ℕ) : Site :=
  if i < 15 then ⟨index23 15 h.j h.rev i,by unfold index23; omega⟩
  else (h.inner[i-15]?).getD 0

def checkRows (L : Faces) (h : Hit15) : Pattern → List ℕ → Bool
  | [],_ => true
  | f::fs,k::ks => (L[k]?).any (fun x => f.all fun i => touch x (name15 h i)) &&
      checkRows L h fs ks
  | _,_ => false

theorem rows_ok (h : Hit15) {σ : Equiv.Perm Site} (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {F : Pattern} {ks : List ℕ} (b : checkRows L h F ks) : Occurs g (σ ∘ name15 h) F := by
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
          have v : t.all (fun i => touch x (name15 h i)) := by simpa [e] using b.1
          obtain ⟨y,q,r⟩ := passes (ok x (List.mem_toFinset.mpr (List.mem_of_getElem? e)))
          refine ⟨y,q,?_⟩
          intro i hi
          apply r
          simpa [touch,or_assoc] using List.all_eq_true.mp v i hi
      exact ih b.2 t m

def testHit (L : Faces) (h : Hit15) :=
  (groups[h.group]?).any fun G => (G[h.idx]?).any fun F => checkRows L h F h.rows

theorem hit_ok (a : Good g z s u θ) {h : Hit15} (m : testHit L h) :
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
        (σ ∘ name15 h) _ (rows_ok h ok m)
      intro i hi
      simp only [Function.comp_apply,name15,ite_eq_left hi]
      exact owner a r (Nat.mod_lt _ (by decide : 0 < 15))

-- A negative circuit with no centre ticket works for every origin owner.
def freeStep : WalkStep 23 → Bool
  | (_, some (.center _ _)) => false
  | _ => true

theorem transfer (v : Site) (i j : ℕ) (w : ℤ) (xs : List (WalkStep 23))
    (free : xs.all freeStep) (neg : negative L 0 i j w xs) :
    negative L v i j w xs := by
  induction xs generalizing j w with
  | nil => exact neg
  | cons p ps ih =>
    obtain ⟨e,t⟩ := p
    rw [List.all_cons,Bool.and_eq_true] at free
    rw [negative,Bool.and_eq_true,Bool.and_eq_true] at neg ⊢
    refine ⟨⟨neg.1.1,?_⟩,ih _ _ free.2 neg.2⟩
    cases t with
    | none => exact neg.1.2
    | some t =>
      cases t with
      | center => simp [freeStep] at free
      | direct => exact neg.1.2
      | via => exact neg.1.2

theorem circuit_ok (a : Good g z s u θ) {i : ℕ} {xs : List (WalkStep 23)}
    (h : xs.all freeStep && negative L 0 i i 0 xs) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  obtain ⟨x,c⟩ := a.origin
  obtain ⟨v,rfl⟩ := σ.surjective x
  rw [Bool.and_eq_true] at h
  exact negative_ok (fun _ _ => supported_ok ok r a.seq a.hit a.small c a.arcs a.lap)
    (transfer v i i 0 xs h.1 h.2)

-- The centre of the unit disk cannot be covered by a neighbour of a rim site.
def shell (L : Faces) (links : List (Site × ℕ)) :=
  (List.finRange 23).all fun v => if v.val < 15 then true else
    (links[v.val-15]?).any fun p => decide (p.1.val < 15) && linkAt L p.2 p.1 v

theorem shell_ok (a : Good g z s u θ) {links : List (Site × ℕ)}
    (h : shell L links) : ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  obtain ⟨x,c⟩ := a.origin
  obtain ⟨v,rfl⟩ := σ.surjective x
  have arc (i : Site) (hi : i.val < 15) :
      d (Plantri.pt (θ i.val)) (z (σ i)) ≤ s := by
    rw [owner a r hi]
    obtain ⟨ord,p⟩ := a.arcs i.val hi
    exact p _ ⟨le_rfl,ord⟩
  have t := List.all_eq_true.mp h v (by simp)
  by_cases low : v.val < 15
  · have q := diameter_sq (arc v low) c
    have p := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at p
    have lt := a.small
    unfold cutoff at lt
    linarith
  simp only [low,ite_false] at t
  cases e : links[v.val-15]? with
  | none => simp [e] at t
  | some p =>
    simp only [e,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at t
    have l := arc p.1 t.1
    have k := support_ok ok a.hit a.small c (show θ p.1.val - θ p.1.val ≤ π by simpa using Real.pi_pos.le)
      l l (c:= -1000) (t:=.center p.2 p.2) (by simp [support,t.2])
    norm_num [Plantri.Grid.unit] at k
    linarith [Real.pi_pos]

-- W1041: a two-edge path between rim owners spans at most four slots
-- in cyclic index distance. Nine other arcs could not cover its complement.
theorem shared15 (a : Good g z s u θ) {i j : ℕ} (ij : i < j) (jl : j < 15)
    {v : Site} (e : edge g (u i) v) (f : edge g v (u j)) :
    min (j-i) (15-(j-i)) ≤ 4 := by
  have gap : 36*cutoff ≤ 2-2*cos ((9:ℕ)*arc23) := by
    have co := upperCos 7245000 (by decide) (-12500) (by decide +kernel)
    norm_num at co
    norm_num [arc23,cutoff]
    rw [← mul_assoc]; norm_num
    linarith
  have total : (9:ℕ)*arc23 ≤ 2*π := by
    norm_num [arc23,Plantri.Grid.unit]; linarith [pi_pos]
  have h := hop_diagonal (k:=9) span23 gap total a.small a.hit a.arcs a.lap ij jl
    (.cons e (.cons f (.nil _))) (by decide)
  omega

def apart (p q : Site) :=
  decide (p.val < 15 ∧ q.val < 15 ∧
    (p.val+5 ≤ q.val ∧ q.val ≤ p.val+10 ∨ q.val+5 ≤ p.val ∧ p.val ≤ q.val+10))

theorem separated (a : Good g z s u θ) {F : Faces} {p q v : Site} {r t : ℕ}
    (h : apart p q) (l : linkAt F r p v) (m : linkAt F t q v) :
    ¬ embeds g rim F.toFinset := by
  rintro ⟨σ,fix,ok⟩
  simp only [apart,decide_eq_true_eq] at h
  have x := edge_at ok l
  have y := edge_at ok m
  rw [owner a fix h.1] at x
  rw [owner a fix h.2.1] at y
  have flip {i j : Site} : edge g i j → edge g j i := by
    rintro ⟨f,h,b,c⟩; exact ⟨f,h,c,b⟩
  rcases h.2.2 with b|b
  · have := shared15 a (by omega : p.val < q.val) h.2.1 x (flip y)
    omega
  · have := shared15 a (by omega : q.val < p.val) h.1 y (flip x)
    omega

-- An old face bans all three of its vertices, or one old edge bans
-- six consecutive rim owners. Both rules apply before the split.
def vertices (f : Plantri.Face 23) : List Site := [f.1,f.2.1,f.2.2]

def shadow (L : Faces) (i j : Site) : List Site :=
  L.flatMap fun f =>
    let xs := vertices f
    if xs.any (fun p => apart p i || apart p j) then xs else []

theorem shadow_ok (a : Good g z s u θ) {i j k : Site}
    (h : k ∈ shadow L i j) : ¬ embeds g rim ((i,j,k)::L).toFinset := by
  obtain ⟨f,m,e⟩ := List.mem_flatMap.mp h
  obtain ⟨t,et⟩ := List.mem_iff_getElem?.mp m
  dsimp only at e
  split at e
  · rename_i test
    obtain ⟨p,mp,hp⟩ := List.any_eq_true.mp test
    have edge : linkAt ((i,j,k)::L) (t+1) p k := by
      simp only [linkAt,List.getElem?_cons_succ,et,Bool.and_eq_true]
      constructor
      · simpa [vertices,touch,or_assoc] using mp
      · simpa [vertices,touch,or_assoc] using e
    rcases Bool.or_eq_true _ _ |>.mp hp with h|h
    · exact separated a h edge (t:=0) (by simp [linkAt,touch])
    · exact separated a h edge (t:=0) (by simp [linkAt,touch])
  · simp at e

-- W1021: charge disjoint path windows on a lifted lap, and bound every
-- intervening run of ordinary rim arcs in one application of span_sum.
structure Band where
  lo : ℕ
  hi : ℕ
  path : Ticket 23

def fee (b : Band) : ℕ :=
  match b.path with
  | .direct _ => 1667000
  | .via .. => 2700000
  | .center .. => 0

def atRim (i : ℕ) : Site := ⟨i%15,by omega⟩

def tightArc : ℝ := 804500*Grid.unit

theorem tightSpan : SpanBound cutoff tightArc 10 := by
  refine ⟨by unfold tightArc Grid.unit; positivity,?_,?_,?_⟩
  · have h := upperCos 804500 (by decide) 87500 (by decide +kernel)
    norm_num at h
    unfold cutoff tightArc
    linarith
  · norm_num [tightArc,Grid.unit]; linarith [pi_pos]
  have h := upperCos 8045000 (by decide) 45000 (by decide +kernel)
  norm_num at h
  norm_num [cutoff,tightArc]
  rw [← mul_assoc]; norm_num
  linarith

def bands (L : Faces) (stop : ℕ) : ℕ → ℕ → List Band → Bool
  | i,w,[] => decide (i ≤ stop ∧ w + (stop-i)*804500 < 10000000)
  | i,w,b::bs =>
    decide (i ≤ b.lo ∧ b.lo < b.hi ∧ b.hi ≤ b.lo+6 ∧ b.hi ≤ stop) &&
    freeStep (⟨0,0,0⟩,some b.path) &&
    support L 0 (atRim b.lo) (atRim (b.hi-1)) (fee b) b.path &&
    bands L stop b.hi (w+(b.lo-i)*804500+fee b) bs

set_option maxHeartbeats 350000 in
theorem bands_ok (a : Good g z s u θ) {start : ℕ} {xs : List Band}
    (h : decide (start < 15) && bands L (start+15) start 0 xs) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  obtain ⟨x,c⟩ := a.origin
  obtain ⟨v,rfl⟩ := σ.surjective x
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have r' := stretched a.arcs a.lap
  have id (i) : σ (atRim i) = u (i%15) :=
    owner a r (i:=atRim i) (Nat.mod_lt _ (by decide))
  have charge (b : Band) (l : b.lo < b.hi) (d : b.hi ≤ b.lo+6) (e : b.hi ≤ start+15)
      (free : freeStep (⟨0,0,0⟩,some b.path))
      (p : support L 0 (atRim b.lo) (atRim (b.hi-1)) (fee b) b.path) :
      Project23B15.twice θ b.hi - Project23B15.twice θ b.lo ≤ (fee b : ℝ)*Grid.unit := by
    have pv : support L v (atRim b.lo) (atRim (b.hi-1)) (fee b) b.path := by
      cases et : b.path with
      | center => simp [et,freeStep] at free
      | direct => rw [et] at p; exact p
      | via => rw [et] at p; exact p
    have upper := span_sum tightSpan a.small r' l.le (show b.hi ≤ 30 by omega)
    have len : (b.hi:ℝ) ≤ (b.lo:ℝ)+6 := by exact_mod_cast d
    have half : Project23B15.twice θ b.hi - Project23B15.twice θ b.lo ≤ π := by
      unfold tightArc Grid.unit at upper
      nlinarith only [upper,mul_le_mul_of_nonneg_right len pi_pos.le,pi_pos]
    have left := (r' b.lo (by omega)).2 _ ⟨le_rfl,(r' b.lo (by omega)).1⟩
    have right := (r' (b.hi-1) (by omega)).2 _ ⟨(r' (b.hi-1) (by omega)).1,le_rfl⟩
    dsimp only at left right
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b.hi)] at right
    have z := support_ok ok a.hit a.small c half (i:=atRim b.lo) (j:=atRim (b.hi-1))
      (by rw [id]; exact left) (by rw [id]; exact right) pv
    simpa using z
  suffices ∀ (bs : List Band) (i w : ℕ), bands L (start+15) i w bs →
      Project23B15.twice θ i - Project23B15.twice θ start ≤ (w:ℝ)*Grid.unit → False from
    this xs start 0 h.2 (by simp)
  intro bs
  induction bs with
  | nil =>
    intro i w test prev
    rw [bands,decide_eq_true_eq] at test
    have last := span_sum tightSpan a.small r' test.1 (show start+15 ≤ 30 by omega)
    have cap : (w:ℝ)+((↑(start+15:ℕ):ℝ)-i)*804500 < 10000000 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub test.1,Nat.cast_ofNat] using
        (show ((w + (start+15-i)*804500:ℕ):ℝ) < ((10000000:ℕ):ℝ) by exact_mod_cast test.2)
    have lap : Project23B15.twice θ (start+15) = Project23B15.twice θ start + 2*π := by
      simp [Project23B15.twice,h.1]
    have pos : 0 < Grid.unit := by unfold Grid.unit; positivity
    have full : 10000000*Grid.unit = 2*π := by unfold Grid.unit; ring
    unfold tightArc at last
    linarith only [lap,last,prev,full,mul_lt_mul_of_pos_right cap pos]
  | cons b bs ih =>
    intro i w test prev
    simp only [bands,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨⟨il,l,d,e⟩,free⟩,p⟩,rest⟩ := test
    apply ih _ _ rest
    have gap := span_sum tightSpan a.small r' il (show b.lo ≤ 30 by omega)
    unfold tightArc at gap
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub il,Nat.cast_ofNat]
    linarith only [gap,prev,charge b l d e free p]

-- Moving a verified budget behind one new face preserves its witnesses.
def later (b : Band) : Band :=
  ⟨b.lo,b.hi,match b.path with
   | .direct x => .direct (x+1)
   | .via v x y => .via v (x+1) (y+1)
   | .center x y => .center (x+1) (y+1)⟩

theorem later_ok (f : Face 23) (stop : ℕ) (xs : List Band) (i w : ℕ) :
    bands (f::L) stop i w (xs.map later) = bands L stop i w xs := by
  induction xs generalizing i w with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨l,h,p⟩ := b
    cases p <;> simp only [List.map_cons,bands,later,freeStep,fee,ih,support,linkAt,List.getElem?_cons_succ] <;> rfl

-- If the new face joins a rim endpoint to ANY vertex in row t,
-- that vertex completes a two-hop window. The rest is independent of k.
def ends (i j : Site) (L : Faces) (t : ℕ) (x y : Site) :=
  (x == i || x == j) && linkAt L t y y

def fanTest (L : Faces) (i j : Site) (lo hi t : ℕ) (rev : Bool) (rest : List Band) :=
  decide (lo < 15 ∧ lo < hi ∧ hi ≤ lo+6 ∧ hi ≤ lo+15) &&
  (if rev then ends i j L t (atRim (hi-1)) (atRim lo)
   else ends i j L t (atRim lo) (atRim (hi-1))) &&
  bands L (lo+15) hi 2700000 rest

theorem ends_ok {i j k x y : Site} {t : ℕ} (e : ends i j L t x y)
    (m : k ∈ (L[t]?).toList.flatMap vertices) :
    linkAt ((i,j,k)::L) 0 x k = true ∧ linkAt ((i,j,k)::L) (t+1) y k = true := by
  simp only [ends,Bool.and_eq_true] at e
  constructor
  · simp [linkAt,touch,e.1]
  · cases q : L[t]? with
    | none => simp [q] at m
    | some f =>
      have h : touch f y = true := by simpa [linkAt,q] using e.2
      simp [linkAt,q,touch,vertices,or_assoc] at m ⊢
      exact ⟨by simpa [touch,or_assoc] using h,m⟩

inductive Ban where
  | fan (lo hi t : ℕ) (rev : Bool) (rest : List Band)
  | arc (x p : Site) (t : ℕ)

def sector (p : Site) : List Site :=
  (List.range 6).map fun h => ⟨(p.val+5+h)%15,by omega⟩

theorem sector_ok : ∀ p : Site, p.val < 15 → ∀ k ∈ sector p, apart p k = true := by
  decide +kernel

def banned (L : Faces) (i j : Site) : Ban → List Site
  | .fan l h t r bs =>
    if fanTest L i j l h t r bs then (L[t]?).toList.flatMap vertices else []
  | .arc x p t =>
    if (x == i || x == j) && decide (p.val < 15) && linkAt L t p x then sector p else []

theorem banned_ok (a : Good g z s u θ) {i j k : Site} {b : Ban}
    (h : k ∈ banned L i j b) : ¬ embeds g rim ((i,j,k)::L).toFinset := by
  cases b with
  | fan l u t r bs =>
    simp only [banned] at h
    split at h
    · rename_i test
      simp only [fanTest,Bool.and_eq_true,decide_eq_true_eq] at test
      obtain ⟨⟨⟨hl,d,q,z⟩,e⟩,b⟩ := test
      let ticket : Ticket 23 := if r then .via k (t+1) 0 else .via k 0 (t+1)
      apply bands_ok a (start:=l) (xs:=⟨l,u,ticket⟩::bs.map later)
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e
      all_goals
        obtain ⟨x,y⟩ := ends_ok e h
        simp [bands,later_ok,ticket,hl,d,q,z,freeStep,support,fee,x,y,b]
    · simp at h
  | arc x p t =>
    simp only [banned] at h
    split at h
    · rename_i hx
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hx
      apply separated a (v:=x) (r:=t+1) (t:=0) (sector_ok p hx.1.2 _ h)
      · simpa [linkAt] using hx.2
      · rcases hx.1.1 with rfl|rfl <;> simp [linkAt,touch]
    · simp at h

def narrow (L : Faces) (i j : Site) (m : ℕ) (bs : List Ban) (ks : List Site) :=
  expand15 rim L i j m (ks ++ (bs.flatMap (banned L i j) ++ shadow L i j)) &&
    ks.all fun k => decide (j ≠ k ∧ k ≠ i)

theorem narrow_ok (a : Good g z s u θ) {i j : Site} {m bs ks}
    (h : narrow L i j m bs ks) (emb : viable g rim L) :
    ∃ k ∈ ks, viable g rim ((i,j,k)::L) := by
  simp only [narrow,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have valid := simple_ok a.surface a.poolOK a.seq
  obtain ⟨k,mk,e⟩ := branch15 a.surface a.boundary valid h.1 emb.2
  rcases List.mem_append.mp mk with t|t
  · refine ⟨k,t,?_,e⟩
    rw [List.toFinset_cons] at e
    have d := h.1
    simp only [expand15,Bool.and_eq_true] at d
    exact counted_cons15 d.1.1 (h.2 k t).1 (h.2 k t).2 (valid _ e) emb.1
  rcases List.mem_append.mp t with t|t
  case inr => exact (shadow_ok a t e).elim
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp t
  exact (banned_ok a (b:=b) hb e).elim

inductive Tree where
  | split (i j : Site) (m : ℕ) (bs : List Ban) (kids : List (Site × Tree))
  | far (b : Bridge)
  | order (ts : List (Claim 23)) (a : ℕ)
  | cross (i j k l x y : Site) (a b c d : ℕ)
  | shellCut (ps : List (Site × ℕ))
  | windows (start : ℕ) (xs : List Band)
  | circuit (p : ℕ × List (WalkStep 23))
  | origin (ts : Rays 23)
  | budget (js : List (Pair 23))
  | target
  | pattern (h : Hit15)
  | ref (idx : ℕ)

def verify (refs : List Faces) : ℕ → Faces → Tree → Bool
  | 0,_,_ => false
  | fuel+1,L,t => match t with
    | .split i j m bs kids => narrow L i j m bs (kids.map Prod.fst) &&
        kids.all (fun child => verify refs fuel ((i,j,child.1)::L) child.2)
    | .far b => wide L b
    | .order ts a => orderCut 15 L ts a
    | .cross i j k l x y a b c d => crosses 15 L i j k l x y a b c d
    | .shellCut ps => shell L ps
    | .windows i bs => decide (i < 15) && bands L (i+15) i 0 bs
    | .circuit p => p.2.all freeStep && negative L 0 p.1 p.1 0 p.2
    | .origin ts => blocked L ts
    | .budget js => exhausted rim L 29 js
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
    | split i j m bs kids =>
      simp only [verify,Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨k,mk,e⟩ := narrow_ok a h.1 emb
      obtain ⟨⟨v,t⟩,mv,rfl⟩ := List.mem_map.mp mk
      exact ih (h.2 _ mv) e
    | far b => exact wide_ok a (b:=b) h emb.2
    | order ts j => exact order_ok (ts:=ts) (a:=j) a.surface a.mark (fixed15 a) h emb.2
    | cross i j k l x y w v q p =>
      obtain ⟨o,τ,d,iso⟩ := a.source
      exact crosses_ok (i:=i) (j:=j) (k:=k) (l:=l) (x:=x) (y:=y) (a:=w) (b:=v)
        (c:=q) (d:=p) d iso a.boundary h emb.2
    | shellCut ps => exact shell_ok a (links:=ps) h emb.2
    | windows i bs => exact bands_ok a (start:=i) (xs:=bs) h emb.2
    | circuit p => exact circuit_ok a (i:=p.1) (xs:=p.2) h emb.2
    | origin ts => exact blocked_ok (rs:=ts) a.seq a.hit a.small a.origin a.arcs a.lap h emb.2
    | budget js => exact exhausted_ok (jobs:=js) a.surface a.boundary a.budget emb.1 h emb.2
    | target => exact a.stop L (by simpa [verify] using h) emb.2
    | pattern x => exact hit_ok a (h:=x) h emb.2
    | ref i =>
      have v : refs[i]? = some L := by simpa [verify] using h
      exact r L (List.mem_of_getElem? v) a emb

end
#print axioms checked
end DiskCover.Independent23.Tree15
