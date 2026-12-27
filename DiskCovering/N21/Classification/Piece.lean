import DiskCovering.N21.Lower.Frame
import Lean
import DiskCovering.N21.Classification.WordTable

namespace DiskCover.Compact
open Frontier Plantri Plantri.FixedRim FaceProjection ProofDag
variable {n B : ℕ}

def finEq (a b : Fin n) : Bool := Nat.beq a.val b.val

theorem finEq_iff (a b : Fin n) : finEq a b = true ↔ a = b := by
  simp [finEq, Nat.beq_eq, Fin.ext_iff]

def containsPattern (L : State n) (v : ℕ → Fin n) (f : Pattern) :=
  f.all fun a => L.any fun x => a.all fun i =>
    finEq (v i) x.1 || finEq (v i) x.2.1 || finEq (v i) x.2.2

theorem contains_eq (L : State n) (v : ℕ → Fin n) (f : Pattern) :
    containsPattern L v f = Matches L.toFinset v f := by
  apply Bool.eq_iff_iff.mpr
  simp [containsPattern, Matches, finEq_iff, List.all_eq_true, List.any_eq_true, or_assoc]

inductive PTree (α : Type)
  | empty
  | leaf (v : α)
  | node (mid : ℕ) (l r : PTree α)

def PTree.get? {α : Type} : PTree α → ℕ → Option α
  | .empty, _ => none
  | .leaf v, 0 => some v
  | .leaf _, _ + 1 => none
  | .node mid l r, i =>
    if !Nat.ble mid i then l.get? i else r.get? (i - mid)

def PTree.toList {α : Type} : PTree α → List α
  | .empty => []
  | .leaf v => [v]
  | .node _ l r => l.toList ++ r.toList

def PTree.checkSize {α : Type} : PTree α → Option ℕ
  | .empty => some 0
  | .leaf _ => some 1
  | .node mid l r =>
    match l.checkSize, r.checkSize with
    | some sl, some sr => if Nat.beq sl mid then some (sl + sr) else none
    | _, _ => none

theorem PTree.checkSize_ok {α : Type} (t : PTree α) {sz : ℕ}
    (h : t.checkSize = some sz) :
    t.toList.length = sz ∧ ∀ i, t.get? i = t.toList[i]? := by
  induction t generalizing sz with
  | empty =>
    simp [checkSize] at h; subst h
    simp [toList, get?]
  | leaf v =>
    simp [checkSize] at h; subst h
    refine ⟨by simp [toList], fun i => ?_⟩
    cases i <;> simp [toList, get?]
  | node mid l r ihl ihr =>
    unfold checkSize at h
    cases hl : l.checkSize with
    | none => simp [hl] at h
    | some sl =>
      cases hr : r.checkSize with
      | none => simp [hl, hr] at h
      | some sr =>
        simp only [hl, hr] at h
        split at h
        · rename_i hmid
          rw [Nat.beq_eq] at hmid
          simp only [Option.some.injEq] at h
          subst hmid; subst h
          obtain ⟨lenL, getL⟩ := ihl hl
          obtain ⟨lenR, getR⟩ := ihr hr
          refine ⟨by simp [toList, lenL, lenR], fun i => ?_⟩
          unfold get? toList
          by_cases hle : Nat.ble sl i = true
          · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, getR]
            have hi : l.toList.length ≤ i := by rw [lenL]; exact Nat.le_of_ble_eq_true hle
            rw [List.getElem?_append_right hi, lenL]
          · have hlt : i < l.toList.length := by
              rw [lenL]
              exact Nat.lt_of_not_le fun hge => hle (Nat.ble_eq.mpr hge)
            have hbleF : Nat.ble sl i = false := Bool.eq_false_iff.mpr hle
            simp only [hbleF, Bool.not_false, ↓reduceIte, getL,
              List.getElem?_append_left hlt]
        · simp at h

theorem PTree.get?_eq {α : Type} (t : PTree α) (xs : List α)
    (hsz : t.checkSize.isSome = true) (hl : t.toList = xs) (i : ℕ) :
    t.get? i = xs[i]? := by
  obtain ⟨sz, h⟩ := Option.isSome_iff_exists.mp hsz
  rw [← hl]
  exact (t.checkSize_ok h).2 i

def quick12Tree (book : RimProjection.Book 12) (bt : PTree Pattern)
    (L : State n) (c : Rim12.Act n) (ys : List (State n)) :=
  match c with
  | .motif h =>
    if k : 12 ≤ n then
      match bt.get? h.id with
      | none => false
      | some f => containsPattern L (RimProjection.naming k h) f
    else false
  | a => Rim12.test book L a ys

theorem quick12Tree_eq (n : ℕ) (book : RimProjection.Book 12) (bt : PTree Pattern)
    (hsz : bt.checkSize.isSome = true) (hl : bt.toList = book.entries) :
    quick12Tree (n := n) book bt = Rim12.test book := by
  funext L c ys
  cases c <;> try rfl
  simp only [quick12Tree, Rim12.test, RimProjection.hit, RimProjection.hitEntries,
    PTree.get?_eq bt book.entries hsz hl]
  split <;> first | rfl | (split <;> simp_all [contains_eq])

theorem faster {C : Type} {t : Tables} {check alt : State n → C → List (State n) → Bool}
    (eq : alt = check) (h : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : walk t B alt read db ws [start B L]) (good : ClosedDB check db) :
    Refuted check L := by
  subst alt
  exact cached h d s read ok good


def quick14Entries (r : List (Pair n)) (entries : List Pattern) (bt : PTree Pattern) (fuel : ℕ)
    (L : State n) (c : Action n) (ys : List (State n)) :=
  match c with
  | .motif h =>
    if k : 14 ≤ n then
      match bt.get? h.id with
      | none => false
      | some f => containsPattern L (naming k h.shift h.rev h.inner) f
    else false
  | a => testEntries r entries fuel L a ys

theorem quick14Entries_eq (r : List (Pair n)) (entries : List Pattern) (bt : PTree Pattern) (fuel : ℕ)
    (hsz : bt.checkSize.isSome = true) (hl : bt.toList = entries) :
    quick14Entries r entries bt fuel = testEntries r entries fuel := by
  funext L c ys
  cases c <;> try rfl
  simp only [quick14Entries, testEntries, checkHitEntries, PTree.get?_eq bt entries hsz hl]
  split <;> first | rfl | (split <;> simp_all [contains_eq])

def quick13Entries (B : ℕ) (entries : List Pattern) (bt : PTree Pattern) (fuel : ℕ)
    (endpoints : List (State n)) (L : State n) (c : RimForest.Act B n) (ys : List (State n)) :=
  match c with
  | .motif h =>
    if k : B ≤ n then
      match bt.get? h.id with
      | none => false
      | some f => containsPattern L (RimProjection.naming k h) f
    else false
  | a => RimForest.testEntries B entries fuel endpoints L a ys

theorem quick13Entries_eq (B n : ℕ) (entries : List Pattern) (bt : PTree Pattern)
    (fuel : ℕ) (endpoints : List (State n))
    (hsz : bt.checkSize.isSome = true) (hl : bt.toList = entries) :
    quick13Entries B entries bt fuel endpoints = RimForest.testEntries B entries fuel endpoints := by
  funext L c ys
  cases c <;> try rfl
  simp only [quick13Entries, RimForest.testEntries, RimProjection.hitEntries,
    PTree.get?_eq bt entries hsz hl]
  split <;> first | rfl | (split <;> simp_all [contains_eq])

open Lean Meta

private partial def extractListExprs (e : Expr) : MetaM (Array Expr) :=
  withTransparency .all do
    let mut cur := e
    let mut acc : Array Expr := #[]
    while true do
      let w ← whnf cur
      if w.isAppOfArity ``List.nil 1 then
        break
      else if w.isAppOfArity ``List.cons 3 then
        acc := acc.push (w.getArg! 1)
        cur := w.getArg! 2
      else
        throwError "buildPatternTree%: unexpected list whnf {w}"
    return acc

private partial def evalSmallNat (e : Expr) : MetaM Nat :=
  withTransparency .all do
    let w ← whnf e
    match w.rawNatLit? with
    | some k => return k
    | none =>
      if w.isConstOf ``Nat.zero then return 0
      else if w.isAppOfArity ``Nat.succ 1 then
        return (← evalSmallNat (w.getArg! 0)) + 1
      else
        throwError "buildPatternTree%: unexpected nat whnf {w}"

private partial def mkPTreeExpr (ty : Expr) (xs : Array Expr) (lo hi : Nat) : Expr :=
  let len := hi - lo
  if len == 0 then
    mkApp (mkConst ``PTree.empty) ty
  else if len == 1 then
    mkApp2 (mkConst ``PTree.leaf) ty xs[lo]!
  else
    let mid := len / 2
    let l := mkPTreeExpr ty xs lo (lo + mid)
    let r := mkPTreeExpr ty xs (lo + mid) hi
    mkApp4 (mkConst ``PTree.node) ty (mkRawNatLit mid) l r

elab "buildPatternTree%" eStx:term : term => do
  let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let patTy := mkApp (mkConst ``List [.zero]) listNatTy
  let listPatTy := mkApp (mkConst ``List [.zero]) patTy
  let e ← Elab.Term.elabTerm eStx (some listPatTy)
  let rawPats ← extractListExprs e
  let mut cleanPats : Array Expr := #[]
  for p in rawPats do
    let rows ← extractListExprs p
    let mut rowExprs : Array Expr := #[]
    for r in rows do
      let ns ← extractListExprs r
      let mut nExprs : Array Expr := #[]
      for nE in ns do
        let k ← evalSmallNat nE
        nExprs := nExprs.push (mkRawNatLit k)
      rowExprs := rowExprs.push (← mkListLit (mkConst ``Nat) nExprs.toList)
    cleanPats := cleanPats.push (← mkListLit listNatTy rowExprs.toList)
  return mkPTreeExpr patTy cleanPats 0 cleanPats.size

end DiskCover.Compact

namespace DiskCover.Compact
open Plantri ProofDag
variable {n B : ℕ} {C : Type} {t : Tables}
variable {check : State n → C → List (State n) → Bool} {read : ℕ → Cmd n C}

-- A row is the entire domain, in canonical order. Zero requests recursion.
def excludes (check : State n → C → List (State n) → Bool) (read : ℕ → Cmd n C)
    (L : State n) (w : ℕ) : Bool :=
  match read w with
  | .leaf c => check L c []
  | _ => false

theorem excludes_ok {L : State n} {w : ℕ} (p : excludes check read L w) :
    Refuted check L := by
  intro bad r e b
  unfold excludes at p
  split at p
  · rw [← e] at p
    simpa using r.sound _ _ _ p b
  contradiction

def verifyRow (check : State n → C → List (State n) → Bool) (read : ℕ → Cmd n C)
    (L : State n) (i j : Fin n) : List (Fin n) → List ℕ → Bool
  | [], [] => true
  | k::ks,w::ws => (w == 0 || excludes check read ((i,j,k)::L) w) &&
      verifyRow check read L i j ks ws
  | _,_ => false

def childrenOf (f : Frame n B) (i j : Fin n) (xs : List (Frame n B)) :
    List (Fin n) → List ℕ → List (Frame n B)
  | k::ks,w::ws =>
      let tail := childrenOf f i j xs ks ws
      if w == 0 then add f i j k :: tail else tail
  | _,_ => xs

theorem row_ok (f : Frame n B) (i j : Fin n) (xs : List (Frame n B))
    (ks : List (Fin n)) (ws : List ℕ) (p : verifyRow check read f.faces i j ks ws)
    (q : ClosedDB check ((childrenOf f i j xs ks ws).map Frame.faces)) :
    ClosedDB check (xs.map Frame.faces) ∧ ∀ k ∈ ks, Refuted check ((i,j,k)::f.faces) := by
  induction ks generalizing ws with
  | nil => cases ws <;> exact ⟨q,by simp⟩
  | cons k ks ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [verifyRow,Bool.and_eq_true] at p
      rw [childrenOf] at q
      have h : Refuted check ((i,j,k)::f.faces) ∧
          ClosedDB check ((childrenOf f i j xs ks ws).map Frame.faces) := by
        by_cases z : (w == 0) = true
        · rw [ite_eq_left z,List.map_cons] at q
          exact List.forall_mem_cons.mp q
        rw [ite_eq_right z] at q
        exact ⟨excludes_ok (((Bool.or_eq_true _ _).mp p.1).resolve_left z),q⟩
      obtain ⟨a,b⟩ := ih ws p.2 h.2
      exact ⟨a,List.forall_mem_cons.mpr ⟨h.1,b⟩⟩

def survey (t : Tables) (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List (List ℕ) → List (Frame n B) → Bool
  | [], xs => xs.isEmpty
  | (w::row)::ws,f::xs =>
    match read w with
    | .fork i j =>
      let ks := available t f.cache i j
      demandAt f i j && verifyRow check read f.faces i j ks row &&
        survey t B check read db ws (childrenOf f i j xs ks row)
    | .use a => row.isEmpty && (db[a]? == some f.faces) && survey t B check read db ws xs
    | .leaf c => row.isEmpty && check f.faces c [] && survey t B check read db ws xs
  | _,_ => false

theorem completeRows (ok : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    {db : List (State n)} {ws} {xs : List (Frame n B)}
    (p : survey t B check read db ws xs) (good : ClosedDB check db) :
    ClosedDB check (xs.map Frame.faces) := by
  induction ws generalizing xs with
  | nil => cases xs with
           | nil => exact nilDB
           | cons => contradiction
  | cons u ws ih =>
    cases xs with
    | nil => exact nilDB
    | cons f xs =>
      cases u with
      | nil => contradiction
      | cons w row =>
        rw [survey] at p
        split at p <;> simp only [Bool.and_eq_true] at p
        · rename_i i j _
          obtain ⟨a,c⟩ := row_ok f i j xs _ row p.1.2 (ih p.2)
          apply addDB _ a
          intro bad r e b
          have pend : pendingAt B f.faces i j := by
            simpa only [demandAt,fastTestBit_eq,f.valid,(index_ok B f.faces).1,pendingAt] using p.1.1
          obtain ⟨k,m,h⟩ := batch d s r e pend b
          rw [f.valid, available_eq] at c
          rw [← combined_eq ok] at m
          exact c k m bad r e h
        · exact addDB (good _ (List.mem_of_getElem? (beq_iff_eq.mp p.1.2))) (ih p.2)
        · apply addDB _ (ih p.2)
          intro bad r e b
          have q := p.1.2
          rw [← e] at q
          simpa using r.sound _ _ _ q b

theorem certifyRows {alt : State n → C → List (State n) → Bool}
    (eq : alt = check) (ok : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (decoder : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (p : survey t B alt decoder db ws [start B L]) (good : ClosedDB check db) :
    Refuted check L := by
  subst alt
  exact completeRows ok d s p good _ (by simp [start])

theorem certifyRowsExplicit (n B : ℕ) (C : Type) (t : Tables)
    (check alt : State n → C → List (State n) → Bool)
    (eq : alt = check) (ok : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (decoder : ℕ → Cmd n C) (db : List (State n)) (L : State n) (ws : List (List ℕ))
    (p : survey t B alt decoder db ws [start B L] = true) (good : ClosedDB check db) :
    Refuted check L :=
  certifyRows eq ok d s decoder p good

syntax "certify13_kernel%" "(" term ")" "(" term ")" "(" term ")" "(" term ")" : term
syntax "certify14_kernel%" "(" term ")" "(" term ")" "(" term ")" "(" term ")" : term
end DiskCover.Compact

namespace DiskCover.Compact
open Plantri Frontier

-- All decoded data, including variable-length paths, go back through the geometric rules.
def field (x i : ℕ) := (fastShr x (5*i)) % 32
def site (x i : ℕ) : Fin 21 := Fin.ofNat 21 (field x i)
def orderData (x : ℕ) := (List.range (field x 1)).map fun i =>
  if field x (2+2*i) = 31 then none else some (site x (2+2*i), field x (3+2*i))
def jobs (x : ℕ) := (List.range (field x 0)).map fun i =>
  (site x (1+2*i),site x (2+2*i))
def paths : ℕ → ℕ → List (ℕ × List ℕ)
  | 0,_ => []
  | k+1,x =>
    let size := field x 1
    (field x 0, (List.range size).map fun i => (fastShr x (10+19*i)) % 524288) ::
      paths k (fastShr x (10+19*size))

def read14 (w : ℕ) : Cmd 21 (Action 21) :=
  let x := w / 16
  let f := field x
  let v := site x
  match w % 16 with
  | 0 => .fork (v 0) (v 1)
  | 1 => .use x
  | 2 => .leaf (.motif ⟨x%1024,Fin.ofNat 14 (f 2), f 3 != 0, fun i => v (4+i.val)⟩)
  | 3 => .leaf (.cross (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (f 6) (f 7) (f 8) (f 9))
  | 4 => .leaf (.order (orderData x) (f 0))
  | 5 => .leaf (.budget (jobs x))
  | 6 => .leaf (.localCut (.wings (v 0) (v 1) (v 2) (v 3) (v 4) (f 5) (f 6) (f 7) (f 8)))
  | 7 => .leaf (.localCut (.four (Fin.ofNat 14 (f 0)) (f 1 != 0) (v 2) (f 3) (f 4) (f 5) (f 6)))
  | 8 => .leaf (.radial (unpack (paths 7 x)))
  | _ => .use 100000000

def read13 (w : ℕ) : Cmd 21 (RimForest.Act 13 21) :=
  let x := w / 16
  let f := field x
  let v := site x
  match w % 16 with
  | 0 => .fork (v 0) (v 1)
  | 1 => .use x
  | 2 => .leaf (.motif ⟨x%1024,Fin.ofNat 13 (f 2), f 3 != 0, fun i => v (4+i)⟩)
  | 3 => .leaf (.cross (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (f 6) (f 7) (f 8) (f 9))
  | 4 => .leaf (.order (orderData x) (f 0))
  | 5 => .leaf (.budget (jobs x))
  | 9 => .leaf .keep
  | _ => .use 100000000

def faces (x : ℕ) : State 21 :=
  (List.range (field x 0)).map fun i => (site x (3*i+1),site x (3*i+2),site x (3*i+3))
end DiskCover.Compact

namespace DiskCover.Compact
open Lean Elab Term
-- Short radial codes (0,1) are common. Expand before kernel checking.
def expandPath : ℕ → ℕ → ℕ × ℕ
  | 0,x => (0,x)
  | n+1,x =>
    let tag := x%4
    let b := if tag<2 then 0 else if tag=2 then 8 else 19
    let a := if tag<2 then tag else (x >>> 2) % (1 <<< b)
    let (tail,rest) := expandPath n (x >>> (2+b))
    (a + (tail <<< 19),rest)
def expandRays : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x =>
    let k := field x 1
    let (p,r) := expandPath k (x >>> 10)
    x%1024 + (p <<< 10) + (expandRays n r <<< (10+19*k))
elab "packedStream[" ws:num,* "]" : term =>
  Meta.mkListLit (mkConst ``Nat) (ws.getElems.toList.map fun w =>
    let x := w.getNat
    mkNatLit (if x%16=8 then 8+16*expandRays 7 (x >>> 4) else x))
end DiskCover.Compact

open Lean DiskCover.Compact DiskCover.ProofDag

namespace DiskCover.Compact

-- Each referenced state extends the current root by d triangles.
def extendState (root delta : Nat) : Nat :=
  let width := 15*(delta % 32)
  ((root >>> 5) <<< (width+5)) + delta - delta % 32 + (root%32 + delta % 32)

-- Odd codes are literal instructions. Even codes index the dictionary.
-- 1 is reserved for a radial proof encoded as seven zero-run streams.
def streamWords (s : String) : Array Nat := Id.run do
  let mut result := #[]
  let mut todo := 0
  let mut w := 0
  let mut offset := 4
  let mut length := 0
  for u in DiskCover.Digits.numbers s do
    if todo == 0 then
      if u == 1 then
        todo := 7
        w := 8
        offset := 4
      else
        result := result.push (if u%2 == 0 then dictionary[u/2]! else u/2)
    else
      let x := routes[u]!
      length := length + x%32
      if x < 16777216 then
        w := w + ((x >>> 5) <<< (offset+10+19*length))
        length := length+1
      else
        w := w + (((x-16777216)/32 + 32*length) <<< offset)
        offset := offset+10+19*length
        length := 0
        todo := todo-1
        if todo == 0 then result := result.push w
  return if todo == 0 then result else #[]

-- The number of slots only delimits a row. verifyRow checks its exact domain.
def splitRows (xs : Array Nat) : Array (List Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  for _ in [:xs.size] do
    if i == xs.size then break
    let w := xs[i]!
    let k := if w%16 == 0 then w >>> 14 else 0
    if i+k >= xs.size then return #[[]]
    out := out.push (xs.extract i (i+1+k)).toList
    i := i+1+k
  return out

elab "body%" s:str : term => do
  let rows := splitRows (streamWords s.getString)
  let ns := mkConst ``Nat
  let terms ← rows.toList.mapM fun r => Meta.mkListLit ns (r.map mkRawNatLit)
  Meta.mkListLit (mkApp (mkConst ``List [.zero]) ns) terms

end DiskCover.Compact

macro "piece13%" tag:num hdr:str s:str : command => do
  let a := DiskCover.Digits.numbers hdr.getString
  let name := mkIdent (Name.mkSimple ("piece" ++ toString tag.getNat))
  let closed := mkIdent `Closed
  let root := Syntax.mkNumLit (toString a[0]!)
  let mut typ ← `($closed (faces $root))
  let mut proof ← `(nilDB)
  let mut db ← `([])
  let mut params : Array Ident := #[]
  for i in [:a[1]!] do
    let j := a[1]!-i-1
    let val := Syntax.mkNumLit (toString (extendState a[0]! a[j+2]!))
    let h := mkIdent (Name.mkSimple ("h" ++ toString j))
    params := params.push h
    typ ← `($closed (faces $val) → $typ)
    db ← `(faces $val :: $db)
    proof ← `(addDB $h $proof)
  let mut body ← `(certify13_kernel% ($db) (faces $root) (body% $s) ($proof))
  for h in params do
    body ← `(fun $h => $body)
  `(theorem $name : $typ := $body)

macro "piece14%" tag:num hdr:str s:str : command => do
  let a := DiskCover.Digits.numbers hdr.getString
  let name := mkIdent (Name.mkSimple ("piece" ++ toString tag.getNat))
  let closed := mkIdent `Closed
  let root := Syntax.mkNumLit (toString a[0]!)
  let mut typ ← `($closed (faces $root))
  let mut proof ← `(nilDB)
  let mut db ← `([])
  let mut params : Array Ident := #[]
  for i in [:a[1]!] do
    let j := a[1]!-i-1
    let val := Syntax.mkNumLit (toString (extendState a[0]! a[j+2]!))
    let h := mkIdent (Name.mkSimple ("h" ++ toString j))
    params := params.push h
    typ ← `($closed (faces $val) → $typ)
    db ← `(faces $val :: $db)
    proof ← `(addDB $h $proof)
  let mut body ← `(certify14_kernel% ($db) (faces $root) (body% $s) ($proof))
  for h in params do
    body ← `(fun $h => $body)
  `(theorem $name : $typ := $body)
