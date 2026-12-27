import DiskCovering.N21.Classification.RimForest

namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier
variable {n : ℕ} {L : List (Face n)} {i j k : Fin n}

def pos (a b : Fin n) := a.val*n+b.val
theorem pos_eq (a b c d : Fin n) : pos a b = pos c d ↔ a=c ∧ b=d := by
  unfold pos
  constructor
  · intro h
    have aux (u v : Fin n) (lt : u < v) : u.val*n+n ≤ v.val*n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right n lt
    rcases lt_trichotomy a c with t|rfl|t
    · have := aux _ _ t
      omega
    · exact ⟨rfl,Fin.ext (by omega)⟩
    have := aux _ _ t
    omega
  rintro ⟨rfl,rfl⟩
  rfl

def bit (a b : Fin n) : ℕ := 1 <<< pos a b
def tri (x : Face n) := bit x.1 x.2.1 ||| bit x.2.1 x.2.2 ||| bit x.2.2 x.1
def matrix : List (Face n) → ℕ
  | [] => 0
  | x::xs => matrix xs ||| tri x

theorem query (L : List (Face n)) (i j : Fin n) :
    (matrix L).testBit (pos i j) = hasSide L i j := by
  induction L with
  | nil => simp [matrix,hasSide]
  | cons x xs ih =>
    rw [matrix,Nat.testBit_or,ih]
    apply Bool.eq_iff_iff.mpr
    simp [tri,bit,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,pos_eq,hasSide,sideOf]
    grind

def adj : List (Face n) → ℕ
  | [] => 0
  | (a,b,c)::xs => adj xs ||| tri (a,b,c) ||| tri (c,b,a)

theorem neighbor (L : List (Face n)) (i j : Fin n) :
    (adj L).testBit (pos i j) = true ↔ hasSide L i j ∨ hasSide L j i := by
  induction L with
  | nil => simp [adj,hasSide]
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    rw [adj,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,ih]
    simp [tri,bit,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,pos_eq,hasSide,sideOf]
    grind

theorem support (p : (adj L).testBit (pos i j)) : ∃ t, linkAt L t i j := by
  have aux {a b : Fin n} (e : hasSide L a b) : ∃ t, linkAt L t a b := by
    obtain ⟨x,h,q⟩ := List.any_eq_true.mp e
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem h
    refine ⟨t,?_⟩
    simp [linkAt,ht,touch]
    simp [sideOf] at q
    grind
  rcases (neighbor L i j).mp p with h|h
  · exact aux h
  obtain ⟨t,a⟩ := aux h
  exact ⟨t,by unfold linkAt at *; split at * <;> simp_all [Bool.and_comm]⟩

def spread (B a b : ℕ) :=
  decide (a < b ∧ b < B ∧ B < min (b-a) (B-(b-a))+10)
def gaps (B : ℕ) (x : Fin n) : ℕ :=
  (List.finRange n).foldr (fun (y : Fin n) w =>
    if spread B x y || spread B y x then (1 <<< y.val) ||| w else w) 0

theorem gaps_sound {B t : ℕ} {x : Fin n} (p : (gaps B x).testBit t) :
    ∃ y : Fin n, t=y.val ∧ (spread B x y ∨ spread B y x) := by
  unfold gaps at p
  revert p
  induction List.finRange n with
  | nil => simp
  | cons a xs ih =>
    intro p
    rw [List.foldr_cons] at p
    split at p
    · rename_i h
      simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow] at p ih
      exact p.elim (fun e => ⟨a,e.symm,Bool.or_eq_true _ _ |>.mp h⟩) ih
    exact ih p

def clash (B : ℕ) (L : List (Face n)) (v x : Fin n) :=
  decide (((adj L >>> (v.val*n)) &&& gaps B x) ≠ 0)

theorem clash_sound {B} (p : clash B L i j) :
    ∃ y : Fin n, (spread B j y ∨ spread B y j) ∧ ∃ t, linkAt L t i y := by
  by_contra h
  apply of_decide_eq_true p
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases v : (gaps B j).testBit t
  · obtain ⟨y,rfl,e⟩ := gaps_sound v
    have s : ¬ (adj L).testBit (pos i y) = true := fun r => h ⟨y,e,support r⟩
    unfold pos at s; simp [v,s]
  simp [v]

end DiskCover.Compact

namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier ProofDag
abbrev State (n : ℕ) := List (Face n)
variable {n B : ℕ} {L : State n} {i j k : Fin n} {C : Type}

def next (B : ℕ) : State n → ℕ
  | [] => B
  | (a,b,c)::xs => max (next B xs) (max a.val (max b.val c.val)+1)

theorem bounded (L : State n) (B : ℕ) : below (cycle n B) L (next B L) := by
  simp only [below,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  induction L with
  | nil =>
    refine ⟨?_,by simp⟩
    intro e he
    obtain ⟨a,t,h⟩ := List.mem_filterMap.mp he
    have := List.mem_range.mp t
    split at h
    · split at h <;> cases h <;> simp [next] <;> omega
    cases h
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    simp only [next,List.forall_mem_cons]
    exact ⟨fun e he => by have := ih.1 e he; omega,by omega,
      fun y hy => by have := ih.2 y hy; omega⟩

def pendingAt (B : ℕ) (L : State n) (i j : Fin n) :=
  ((matrix L).testBit (pos j i) || decide ((i,j) ∈ cycle n B)) &&
    !((matrix L).testBit (pos i j) || decide ((j,i) ∈ cycle n B))

theorem pending_eq : pendingAt B L i j = demand (cycle n B) L i j := by
  simp [pendingAt,query,demand,occ]

def allowed (B : ℕ) (L : State n) (i j k : Fin n) :=
  decide (k.val ≤ next B L ∧ j ≠ k ∧ k ≠ i) && permitted n B 9 j k &&
  permitted n B 9 k i && !(matrix L).testBit (pos j k) && !(matrix L).testBit (pos k i)

def candidates (B : ℕ) (L : State n) (i j : Fin n) :=
  (List.finRange n).filter (allowed B L i j)

theorem cand {k : Fin n} : k ∈ candidates B L i j ↔ allowed B L i j k := by
  simp [candidates]

theorem domain_all (p : pendingAt B L i j) :
    domain B L i j (next B L) (candidates B L i j) &&
    ((candidates B L i j).all fun k => decide (j ≠ k ∧ k ≠ i)) := by
  rw [pending_eq] at p
  simp only [domain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨p,bounded L B⟩,?_⟩,?_⟩
  · intro k _
    by_cases h : allowed B L i j k
    · simp [cand,h]
    have hh := Bool.eq_false_iff.mpr h
    simp only [allowed,query] at hh
    simp only [Bool.or_eq_true]
    left
    rw [hh]; rfl
  intro k h
  simp only [cand,allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.2

theorem expand_all (p : pendingAt 14 L i j) :
    splitCheck (cycle n 14) L i j (next 14 L) (candidates 14 L i j) := by
  obtain ⟨d,v⟩ := Bool.and_eq_true _ _ |>.mp (domain_all p)
  simp only [domain,Bool.and_eq_true,List.all_eq_true] at d
  refine Bool.and_eq_true _ _ |>.mpr ⟨?_,v⟩
  simp only [expand,Bool.and_eq_true,List.all_eq_true]
  refine ⟨d.1,fun k hk => ?_⟩
  simpa [legal,or_assoc] using d.2 k hk

def ban (B : ℕ) (L : State n) (i j k : Fin n) :=
  clash B L k i || clash B L k j || clash B L i k || clash B L j k

def live (B : ℕ) (L : State n) (i j : Fin n) :=
  (candidates B L i j).filter fun k => !ban B L i j k

def BranchLaw (B : ℕ) (check : State n → C → List (State n) → Bool) :=
  ∀ (L : State n) (i j : Fin n), pendingAt B L i j →
    ∃ c, check L c ((candidates B L i j).map fun k => (i,j,k)::L)
def SpanLaw (B : ℕ) (check : State n → C → List (State n) → Bool) :=
  ∀ (L : State n) (i j v : Fin n) (a b : ℕ), Rim12.wide B L i j v a b →
    ∃ c, check L c []

variable {check : State n → C → List (State n) → Bool} {bad : State n → Prop}

theorem flipLink {a} (h : linkAt L a i j) : linkAt L a j i := by
  unfold linkAt at *
  split at * <;> simp_all

theorem remove (s : SpanLaw B check) (r : Rule _ _ bad) (eq : r.check=check)
    {x : Face n} {v w : Fin n} (new : linkAt [x] 0 v w) (hit : clash B L v w) :
    ¬ bad (x::L) := by
  obtain ⟨y,e,t,h⟩ := clash_sound hit
  have u : linkAt (x::L) 0 v w := new
  have z : linkAt (x::L) (t+1) v y := by simpa [linkAt] using h
  have cut : ∃ c, check (x::L) c [] := by
    rcases e with e|e
    · exact s _ w y v 0 (t+1) (by simp only [Rim12.wide,Bool.and_eq_true]; exact ⟨⟨e,flipLink u⟩,z⟩)
    exact s _ y w v (t+1) 0 (by simp only [Rim12.wide,Bool.and_eq_true]; exact ⟨⟨e,flipLink z⟩,u⟩)
  obtain ⟨c,p⟩ := cut
  rw [← eq] at p
  intro b
  simpa using r.sound _ _ _ p b

theorem batch (d : BranchLaw B check) (s : SpanLaw B check)
    (r : Rule _ _ bad) (eq : r.check=check) (p : pendingAt B L i j) (b : bad L) :
    ∃ k ∈ live B L i j, bad ((i,j,k)::L) := by
  obtain ⟨c,h⟩ := d _ _ _ p
  rw [← eq] at h
  obtain ⟨_,m,v⟩ := r.sound _ _ _ h b
  obtain ⟨k,t,rfl⟩ := List.mem_map.mp m
  refine ⟨k,List.mem_filter.mpr ⟨t,?_⟩,v⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [ban,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h <;> exact remove s r eq (x:=(i,j,k)) (by simp [linkAt,touch]) h v
end DiskCover.Compact

namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier ProofDag
variable {n B : ℕ} {C : Type}

inductive Cmd (n : ℕ) (C : Type) where
  | fork (i j : Fin n)
  | use (idx : ℕ)
  | leaf (c : C)

def stack (B : ℕ) (L : State n) (i j : Fin n) (xs : List (State n)) :=
  (live B L i j).foldr (fun k rest => ((i,j,k)::L)::rest) xs

def run (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List ℕ → List (State n) → Bool
  | [], xs => xs.isEmpty
  | _::_, [] => false
  | w::ws, L::xs =>
    match read w with
    | .fork i j => pendingAt B L i j && run B check read db ws (stack B L i j xs)
    | .use a => (db[a]? == some L) && run B check read db ws xs
    | .leaf a => check L a [] && run B check read db ws xs

theorem replay {check : State n → C → List (State n) → Bool}
    (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db xs : List (State n)} {ws}
    (ok : run B check read db ws xs) (good : ClosedDB check db) :
    ClosedDB check xs := by
  induction ws generalizing xs with
  | nil => simp [run] at ok; subst xs; exact nilDB
  | cons w ws ih =>
    cases xs with
    | nil => exact nilDB
    | cons L xs =>
      rw [run] at ok
      split at ok <;> obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp ok <;> have a := ih q
      · rename_i i j e
        have t : stack B L i j xs =
            ((live B L i j).map fun k => (i,j,k)::L) ++ xs := by
          unfold stack
          induction live B L i j <;> simp_all only [List.foldr_nil,List.map_nil,List.nil_append,
            List.foldr_cons,List.map_cons,List.cons_append]
        rw [t] at a
        apply addDB _ (fun y h => a y (List.mem_append_right _ h))
        intro bad r eq b
        obtain ⟨k,m,v⟩ := batch d s r eq p b
        exact a _ (List.mem_append_left _ (List.mem_map.mpr ⟨k,m,rfl⟩)) bad r eq v
      · exact addDB (good _ (List.mem_of_getElem? (beq_iff_eq.mp p))) a
      apply addDB _ a
      intro bad r eq b
      rw [← eq] at p
      simpa using r.sound _ _ _ p b

theorem close {check : State n → C → List (State n) → Bool}
    (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : run B check read db ws [L]) (good : ClosedDB check db) :
    Refuted check L := replay d s read ok good _ (by simp)

theorem branch14 (book : FaceProjection.Book) (fuel : ℕ) :
    BranchLaw 14 (testAction (cycle n 14) book fuel) := by
  intro L i j p
  exact ⟨.split i j (next 14 L) (candidates 14 L i j),
    by simp only [testAction,testEntries,Bool.and_eq_true,beq_iff_eq]; exact ⟨expand_all p,trivial⟩⟩

theorem spans14 (book : FaceProjection.Book) (fuel : ℕ) :
    SpanLaw 14 (testAction (cycle n 14) book fuel) := by
  intro L i j v a b h
  refine ⟨.span i j v a b,?_⟩
  simp only [testAction,testEntries,far,Rim12.wide,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨⟨h.1.1.1,h.1.1.2.1,by have := h.1.1.2.2; omega⟩,h.1.2⟩,h.2⟩

theorem branchR (book : RimProjection.Book B) (fuel : ℕ) (fin : List (State n)) :
    BranchLaw B (RimForest.test book fuel fin) := by
  intro L i j p
  exact ⟨.split i j (next B L) (candidates B L i j),
    Bool.and_eq_true _ _ |>.mpr ⟨domain_all p,beq_iff_eq.mpr rfl⟩⟩

theorem spansR (book : RimProjection.Book B) (fuel : ℕ) (fin : List (State n)) :
    SpanLaw B (RimForest.test book fuel fin) :=
  fun _ i j v a b h => ⟨.span i j v a b,h⟩

def fastShrStep (m k p two_p : ℕ) : ℕ × ℕ :=
  if Nat.ble p k then (m / two_p, k - p) else (m, k)

def fastShr (m k : ℕ) : ℕ :=
  let s1 := fastShrStep m k 256 115792089237316195423570985008687907853269984665640564039457584007913129639936
  let s2 := fastShrStep s1.1 s1.2 128 340282366920938463463374607431768211456
  let s3 := fastShrStep s2.1 s2.2 64 18446744073709551616
  let s4 := fastShrStep s3.1 s3.2 32 4294967296
  let s5 := fastShrStep s4.1 s4.2 16 65536
  let s6 := fastShrStep s5.1 s5.2 8 256
  s6.1 >>> s6.2

private theorem fastShrStep_eq (m k p two_p : ℕ) (hp : two_p = 2 ^ p) :
    (fastShrStep m k p two_p).1 >>> (fastShrStep m k p two_p).2 = m >>> k := by
  unfold fastShrStep
  by_cases h : Nat.ble p k = true
  · have hle : p ≤ k := Nat.le_of_ble_eq_true h
    simp only [h, ↓reduceIte, hp, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add,
      Nat.add_sub_of_le hle]
  · have hf : Nat.ble p k = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem fastShr_eq (m k : ℕ) : fastShr m k = m >>> k := by
  unfold fastShr
  dsimp only
  rw [fastShrStep_eq _ _ 8 _ (by decide),
      fastShrStep_eq _ _ 16 _ (by decide),
      fastShrStep_eq _ _ 32 _ (by decide),
      fastShrStep_eq _ _ 64 _ (by decide),
      fastShrStep_eq _ _ 128 _ (by decide),
      fastShrStep_eq _ _ 256 _ (by decide)]

def fastTestBit (m k : ℕ) : Bool := (1 &&& (fastShr m k)) != 0

theorem fastTestBit_eq (m k : ℕ) : fastTestBit m k = m.testBit k := by
  unfold fastTestBit Nat.testBit
  rw [fastShr_eq]

theorem branch14Entries (entries : List FaceProjection.Pattern) (fuel : ℕ) :
    BranchLaw 14 (testEntries (cycle n 14) entries fuel) := by
  intro L i j p
  exact ⟨.split i j (next 14 L) (candidates 14 L i j),
    by simp only [testEntries,Bool.and_eq_true,beq_iff_eq]; exact ⟨expand_all p,trivial⟩⟩

theorem spans14Entries (entries : List FaceProjection.Pattern) (fuel : ℕ) :
    SpanLaw 14 (testEntries (cycle n 14) entries fuel) := by
  intro L i j v a b h
  refine ⟨.span i j v a b,?_⟩
  simp only [testEntries,far,Rim12.wide,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨⟨h.1.1.1,h.1.1.2.1,by have := h.1.1.2.2; omega⟩,h.1.2⟩,h.2⟩

theorem branchREntries (B : ℕ) (entries : List FaceProjection.Pattern) (fuel : ℕ) (fin : List (State n)) :
    BranchLaw B (RimForest.testEntries B entries fuel fin) := by
  intro L i j p
  exact ⟨.split i j (next B L) (candidates B L i j),
    Bool.and_eq_true _ _ |>.mpr ⟨domain_all p,beq_iff_eq.mpr rfl⟩⟩

theorem spansREntries (B : ℕ) (entries : List FaceProjection.Pattern) (fuel : ℕ) (fin : List (State n)) :
    SpanLaw B (RimForest.testEntries B entries fuel fin) :=
  fun _ i j v a b h => ⟨.span i j v a b,h⟩
end DiskCover.Compact

namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier
variable {n B : ℕ}

-- Fixed geometric permissions and separation masks. Tables are untrusted input.
structure Tables where
  incoming : ℕ
  outgoing : ℕ
  far : ℕ
def slice (w : ℕ) (i : Fin n) := (w >>> (i.val*n)) % (1 <<< n)
def checked (n B : ℕ) (t : Tables) :=
  (List.finRange n).all fun i =>
    (slice t.far i == gaps B i) && (List.finRange n).all fun k =>
      ((slice t.incoming i).testBit k.val == (decide (k ≠ i) && permitted n B 9 k i)) &&
      ((slice t.outgoing i).testBit k.val == (decide (i ≠ k) && permitted n B 9 i k))

structure Index where
  direct : ℕ
  inverse : ℕ
  fresh : ℕ

def index (B : ℕ) : State n → Index
  | [] => ⟨0,0,B⟩
  | (a,b,c)::xs =>
    let prev := index B xs
    ⟨prev.direct ||| tri (a,b,c),prev.inverse ||| tri (c,b,a),
      max prev.fresh (max a.val (max b.val c.val)+1)⟩

theorem index_ok (B : ℕ) (L : State n) :
    (index B L).direct = matrix L ∧ (index B L).fresh = next B L ∧
    ((index B L).direct ||| (index B L).inverse) = adj L ∧
    ∀ i j : Fin n, (index B L).inverse.testBit (pos i j) =
      (matrix L).testBit (pos j i) := by
  induction L with
  | nil => simp [matrix,adj,index,next]
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    simp only [matrix,index,adj,next]
    refine ⟨by rw [ih.1],by rw [ih.2.1],?_,?_⟩
    · rw [← ih.2.2.1]
      ac_rfl
    intro i j
    rw [Nat.testBit_or,Nat.testBit_or,ih.2.2.2]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [tri,bit,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,pos_eq]
    grind

def combined (t : Tables) (B : ℕ) (L : State n) (i j : Fin n) :=
  let s := index B L
  let free := slice t.incoming i &&& slice t.outgoing j &&& ((1 <<< (s.fresh+1))-1)
  let used := (s.inverse >>> (i.val*n)) ||| (s.direct >>> (j.val*n))
  let pool := free ^^^ (free &&& used)
  let row := fun v : Fin n => (s.direct ||| s.inverse) >>> (v.val*n)
  let fixed := row i ||| row j
  let away := slice t.far i ||| slice t.far j
  (List.finRange n).filter fun k => pool.testBit k.val &&
    ((row k &&& away) == 0) && ((fixed &&& slice t.far k) == 0)

theorem merge_and (a b c : ℕ) : (a &&& (b ||| c)) = ((a &&& b) ||| (a &&& c)) := by
  apply Nat.eq_of_testBit_eq
  intro u
  simp only [Nat.testBit_and,Nat.testBit_or]
  cases a.testBit u <;> simp

set_option maxHeartbeats 1000000 in
theorem combined_eq {t : Tables} (ok : checked n B t) (L : State n) (i j : Fin n) :
    combined t B L i j = live B L i j := by
  have q (v : Fin n) := (List.all_eq_true.mp ok) v (by simp)
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,forall_const] at q
  obtain ⟨d,m,a,r⟩ := index_ok B L
  unfold combined live candidates
  rw [List.filter_filter]
  apply List.filter_congr
  intro k _
  have bx (u v : Bool) : (u ^^ (u && v)) = (u && !v) := by cases u <;> cases v <;> rfl
  have rev (u v : Fin n) : (index B L).inverse.testBit (u.val*n+v.val) = (matrix L).testBit (pos v u) := r _ _
  simp only [a]
  simp only [m,(q i).1,(q j).1,(q k).1,Nat.testBit_xor,Nat.testBit_and,
    Nat.testBit_or,Nat.testBit_shiftRight,rev,d,bx,(q i).2 k |>.1,(q j).2 k |>.2,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Nat.lt_succ_iff]
  rw [merge_and,Nat.and_comm (_ ||| _) (gaps B k),merge_and]
  apply Bool.eq_iff_iff.mpr
  simp [ban,clash,allowed,Nat.and_comm,Nat.or_eq_zero_iff,pos]
  tauto
end DiskCover.Compact

namespace DiskCover.Compact
open Plantri ProofDag
variable {n B : ℕ} {C : Type} {t : Tables}
set_option maxHeartbeats 20000000
def work (t : Tables) (B : ℕ) (L : State n) (i j : Fin n) (xs : List (State n)) :=
  (combined t B L i j).foldr (fun k rest => ((i,j,k)::L)::rest) xs

def scan (t : Tables) (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List ℕ → List (State n) → Bool
  | [], xs => xs.isEmpty
  | _::_, [] => false
  | w::ws, L::xs =>
    match read w with
    | .fork i j => pendingAt B L i j && scan t B check read db ws (work t B L i j xs)
    | .use a => (db[a]? == some L) && scan t B check read db ws xs
    | .leaf a => check L a [] && scan t B check read db ws xs


theorem same (h : checked n B t) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) (ws : List ℕ) (xs : List (State n)) :
    scan t B check read db ws xs = run B check read db ws xs := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    cases xs with
    | nil => rfl
    | cons L ys =>
      rw [scan,run]
      cases read w <;> simp only [ih,work,combined_eq h,stack]

theorem certify {check : State n → C → List (State n) → Bool}
    (h : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : scan t B check read db ws [L]) (good : ClosedDB check db) :
    Refuted check L := close d s read ((same h check read db ws [L]) ▸ ok) good
def mask13 : Tables := ⟨2839213089858240984337871835164225656995843031769018284799140768950680237254033279713303406454776663328484383475970220236504855214084,2839213089858240984337871835164225656995843031769018269985000953236455651159545167698661249110659032960458937133113113125775445321734,3647451680595707185077179436775506044090128319077789051644889046992453940282352⟩
theorem ok13 : checked 21 13 mask13 := by decide +kernel
def mask14 : Tables := ⟨2839213089858240984337871835164225656995843031753583117793413586031191919584215266658511639670522469638309942690928415559067734374412,2839213089858240984337871835164225656995843031691432934807083637484470905421892746257936433913569244196602531970694369562527623272462,7527843752152511236589466276126978957443877097711327302008948237445222140497186784224⟩
theorem ok14 : checked 21 14 mask14 := by decide +kernel
end DiskCover.Compact

namespace DiskCover.Compact
open Plantri Plantri.FixedRim ProofDag Frontier
variable {n B : ℕ} {C : Type} {t : Tables}

structure Frame (n B : ℕ) where
  faces : State n
  cache : Index
  valid : cache = index B faces

def start (B : ℕ) (L : State n) : Frame n B := ⟨L,index B L,rfl⟩
def add (f : Frame n B) (a b c : Fin n) : Frame n B :=
  ⟨(a,b,c)::f.faces,
   ⟨f.cache.direct ||| tri (a,b,c),f.cache.inverse ||| tri (c,b,a),
      max f.cache.fresh (max a.val (max b.val c.val)+1)⟩,by rw [f.valid]; rfl⟩

def fastSlice (w : ℕ) (i : Fin n) := (fastShr w (i.val*n)) % (1 <<< n)

theorem fastSlice_eq (w : ℕ) (i : Fin n) : fastSlice w i = slice w i := by
  unfold fastSlice slice; rw [fastShr_eq]

def available (t : Tables) (s : Index) (i j : Fin n) :=
  let free := fastSlice t.incoming i &&& fastSlice t.outgoing j &&& ((1 <<< (s.fresh+1))-1)
  let used := (fastShr s.inverse (i.val*n)) ||| (fastShr s.direct (j.val*n))
  let pool := free ^^^ (free &&& used)
  let adj := s.direct ||| s.inverse
  let row := fun v : Fin n => fastShr adj (v.val*n)
  let fixed := row i ||| row j
  let away := fastSlice t.far i ||| fastSlice t.far j
  (List.finRange n).filter fun k => fastTestBit pool k.val &&
    ((row k &&& away) == 0) && ((fixed &&& fastSlice t.far k) == 0)

theorem available_eq (t : Tables) (B : ℕ) (L : State n) (i j : Fin n) :
    available t (index B L) i j = combined t B L i j := by
  unfold available combined
  simp only [fastSlice_eq, fastShr_eq, fastTestBit_eq]

def push (t : Tables) (f : Frame n B) (i j : Fin n) (xs : List (Frame n B)) :=
  (available t f.cache i j).foldr (fun k rest => add f i j k :: rest) xs

def demandAt (f : Frame n B) (i j : Fin n) :=
  (fastTestBit f.cache.direct (pos j i) || decide ((i,j) ∈ cycle n B)) &&
    !(fastTestBit f.cache.direct (pos i j) || decide ((j,i) ∈ cycle n B))

theorem map_push (f : Frame n B) (i j : Fin n) (xs : List (Frame n B)) :
    (push t f i j xs).map Frame.faces = work t B f.faces i j (xs.map Frame.faces) := by
  unfold push work
  rw [f.valid, available_eq]
  induction combined t B f.faces i j with
  | nil => rfl
  | cons k ks ih => rw [List.foldr,List.map_cons,ih]; rfl

def walk (t : Tables) (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List ℕ → List (Frame n B) → Bool
  | [], xs => xs.isEmpty
  | _::_, [] => false
  | w::ws, f::xs =>
    match read w with
    | .fork i j => demandAt f i j && walk t B check read db ws (push t f i j xs)
    | .use a => (db[a]? == some f.faces) && walk t B check read db ws xs
    | .leaf a => check f.faces a [] && walk t B check read db ws xs

theorem walk_eq (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) (ws : List ℕ) (xs : List (Frame n B)) :
    walk t B check read db ws xs = scan t B check read db ws (xs.map Frame.faces) := by
  induction ws generalizing xs with
  | nil => cases xs <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => rfl
    | cons f ys =>
      rw [walk,List.map_cons,scan]
      cases read w <;> simp only [ih,map_push,demandAt,fastTestBit_eq,pendingAt,f.valid,(index_ok B f.faces).1]

theorem cached {check : State n → C → List (State n) → Bool}
    (h : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : walk t B check read db ws [start B L]) (good : ClosedDB check db) :
    Refuted check L := by
  rw [walk_eq] at ok
  exact certify h d s read (ws:=ws) ok good
end DiskCover.Compact
