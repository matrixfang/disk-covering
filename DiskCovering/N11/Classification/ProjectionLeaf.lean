import DiskCovering.N11.Classification.Grid
import DiskCovering.Optimization.LocalProjection

/-!
A projection certificate is a table in the order of the mesh incidences.
Each rim point supplies two rods, then each face point supplies three.
The first column of each weight triple is the center label. The other two
are the signed components of its force. A sector triple gives the reverse
and forward angle bounds and a certified lower bound on the projection.

This syntax expands to an ordinary theorem with one hypothesis per rod and
two per sector, proved by kernel reflection via `DiskCover.LocalProjection`.
-/
namespace DiskCover.Plantri.Grid
/-- Compose two bounds and normalize the resulting integer for the next step. -/
theorem joinAt {x y z : ℝ} {m n : ℤ} (k : ℤ) (a : B x y m) (b : B y z n)
    (eq : m+n=k := by decide +kernel) : B x z k := eq ▸ link a b

abbrev fin11 (u : ℕ) : Fin 11 := Fin.ofNat 11 u

noncomputable def leafSite (a : ℝ) (t : ℕ → ℝ) (z : Fin 11 → P) (p : ℕ → P) (k : ℕ) : P :=
  if k % 3 = 0 then pt (t (k / 3) - a)
  else if k % 3 = 1 then
    if h : k / 3 < 11 then Force.turn a (z ⟨k / 3, h⟩) else (0, 0)
  else Force.turn a (p (k / 3))

theorem hold_rim_rod (a s : ℝ) (t : ℕ → ℝ) (z : Fin 11 → P) (p : ℕ → P)
    (j src dst : ℕ) (c : Fin 11) (x y cost : ℤ)
    (esrc : src = 3 * j) (edst : dst = 3 * c.val + 1)
    (h : d (pt (t j)) (z c) ≤ s) :
    LocalProjection.Row.holds (leafSite a t z p) s (.rod src dst x y cost) := by
  subst esrc; subst edst
  have h1 : leafSite a t z p (3 * j) = pt (t j - a) := by
    unfold leafSite
    have e1 : (3 * j) % 3 = 0 := by omega
    have e2 : (3 * j) / 3 = j := by omega
    simp [e1, e2]
  have h2 : leafSite a t z p (3 * c.val + 1) = Force.turn a (z c) := by
    unfold leafSite
    have e1 : (3 * c.val + 1) % 3 = 1 := by omega
    have e2 : (3 * c.val + 1) / 3 = c.val := by omega
    simp [e1, e2, c.isLt]
  simpa only [LocalProjection.Row.holds, h1, h2] using Force.ends (a := a) h

theorem hold_face_rod (a s : ℝ) (t : ℕ → ℝ) (z : Fin 11 → P) (p : ℕ → P)
    (f src dst : ℕ) (c : Fin 11) (x y cost : ℤ)
    (esrc : src = 3 * f + 2) (edst : dst = 3 * c.val + 1)
    (h : d (p f) (z c) ≤ s) :
    LocalProjection.Row.holds (leafSite a t z p) s (.rod src dst x y cost) := by
  subst esrc; subst edst
  have h1 : leafSite a t z p (3 * f + 2) = Force.turn a (p f) := by
    unfold leafSite
    have e1 : (3 * f + 2) % 3 = 2 := by omega
    have e2 : (3 * f + 2) / 3 = f := by omega
    simp [e1, e2]
  have h2 : leafSite a t z p (3 * c.val + 1) = Force.turn a (z c) := by
    unfold leafSite
    have e1 : (3 * c.val + 1) % 3 = 1 := by omega
    have e2 : (3 * c.val + 1) / 3 = c.val := by omega
    simp [e1, e2, c.isLt]
  simpa only [LocalProjection.Row.holds, h1, h2] using Force.rotated a h

theorem hold_arc (a s : ℝ) (t : ℕ → ℝ) (z : Fin 11 → P) (p : ℕ → P)
    (j src : ℕ) (lo hi x y k : ℤ)
    (esrc : src = 3 * j)
    (hl : B (t j) a lo) (hu : B a (t j) hi) :
    LocalProjection.Row.holds (leafSite a t z p) s (.arc src lo hi x y k) := by
  subst esrc
  have h1 : leafSite a t z p (3 * j) = pt (t j - a) := by
    unfold leafSite
    have e1 : (3 * j) % 3 = 0 := by omega
    have e2 : (3 * j) / 3 = j := by omega
    simp [e1, e2]
  refine ⟨t j - a, h1, ?_, ?_⟩
  · unfold B at hl ⊢; linarith
  · unfold B at hu ⊢; linarith

inductive RTree
  | nil
  | leaf (r : LocalProjection.Row)
  | node (l r : RTree)

def RTree.toListAux : RTree → List LocalProjection.Row → List LocalProjection.Row
  | .nil, acc => acc
  | .leaf r, acc => r :: acc
  | .node l r, acc => l.toListAux (r.toListAux acc)

def RTree.holds (site : ℕ → P) (s : ℝ) : RTree → Prop
  | .nil => True
  | .leaf r => r.holds site s
  | .node l r => l.holds site s ∧ r.holds site s

theorem rtree_holds_mem {site : ℕ → P} {s : ℝ} :
    ∀ (tr : RTree) (acc : List LocalProjection.Row),
      tr.holds site s → (∀ r ∈ acc, r.holds site s) →
      ∀ r ∈ tr.toListAux acc, r.holds site s
  | .nil, _, _, hacc, r, hr => hacc r hr
  | .leaf _, _, htr, hacc, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hm
    · exact htr
    · exact hacc r hm
  | .node l r, acc, ⟨hl, hr⟩, hacc, x, hx =>
    rtree_holds_mem l (r.toListAux acc) hl (rtree_holds_mem r acc hr hacc) x hx

def checkTree (rad den : ℕ) (tr : RTree) : Bool :=
  LocalProjection.check rad den (tr.toListAux [])

theorem reject_tree (rad den : ℕ) (tr : RTree) (valid : checkTree rad den tr = true)
    (s : ℝ) (small : s ≤ ((rad : ℝ) / den) ^ 2)
    (a : ℝ) (t : ℕ → ℝ) (z : Fin 11 → P) (p : ℕ → P)
    (hit : tr.holds (leafSite a t z p) s) : False :=
  LocalProjection.reject valid small (leafSite a t z p)
    (rtree_holds_mem tr [] hit (by intro _ h; cases h))

theorem threshold_limit : FixedRim.Eleven.limit ≤ (((19 : ℕ) : ℝ) / (50 : ℕ)) ^ 2 := by
  norm_num [FixedRim.Eleven.limit]

open Lean Meta

private def number (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩

private def signed (n : Int) : MacroM Term := do
  if n < 0 then `((-$(number n.natAbs))) else pure (number n.natAbs)

private def integer (t : Term) : MacroM Int := do
  match t with
  | `($n:num) => return n.getNat
  | `(-$n:num) => return -(n.getNat : Int)
  | _ => Macro.throwErrorAt t "expected an integer literal"

private def termInt (t : Syntax) : Elab.TermElabM Int := do
  match t with
  | `($n:num) => return (n.getNat : Int)
  | `(-$n:num) => return -(n.getNat : Int)
  | _ => throwErrorAt t "expected an integer literal"

private def rawIntExpr (z : Int) : Expr :=
  if z ≥ 0 then
    mkApp (mkConst ``Int.ofNat) (mkRawNatLit z.toNat)
  else
    mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-z - 1).toNat)

private partial def buildRTree (siteExpr sExpr : Expr)
    (items : Array (Expr × Expr)) (lo hi : Nat) : Expr × Expr :=
  if hi ≤ lo then
    (mkConst ``RTree.nil, mkConst ``True.intro)
  else if hi - lo == 1 then
    let (rowE, pfE) := items[lo]!
    (mkApp (mkConst ``RTree.leaf) rowE, pfE)
  else
    let mid := lo + (hi - lo) / 2
    let (lTree, lPf) := buildRTree siteExpr sExpr items lo mid
    let (rTree, rPf) := buildRTree siteExpr sExpr items mid hi
    let lProp := mkApp3 (mkConst ``RTree.holds) siteExpr sExpr lTree
    let rProp := mkApp3 (mkConst ``RTree.holds) siteExpr sExpr rTree
    (mkApp2 (mkConst ``RTree.node) lTree rTree,
     mkApp4 (mkConst ``And.intro) lProp rProp lPf rPf)

elab "leaf_proof%" radStx:num denStx:num ancStx:num
    "(" smallStx:term ")" sStx:ident tStx:ident zStx:ident pStx:ident
    "[" rs:term,* "]" "[" bs:term,* "]" : term => do
  let rad := radStx.getNat
  let den := denStx.getNat
  let anc := ancStx.getNat
  let sExpr ← Elab.Term.elabTerm sStx none
  let tExpr ← Elab.Term.elabTerm tStx none
  let zExpr ← Elab.Term.elabTerm zStx none
  let pExpr ← Elab.Term.elabTerm pStx none
  let smallExpr ← Elab.Term.elabTerm smallStx none
  let aExpr := mkApp tExpr (mkRawNatLit anc)
  let siteExpr := mkApp4 (mkConst ``leafSite) aExpr tExpr zExpr pExpr
  let lctx ← getLCtx
  let getVar (nm : String) : Elab.TermElabM Expr := do
    match lctx.findFromUserName? (.mkSimple nm) with
    | some decl => return mkFVar decl.fvarId
    | none => throwError s!"missing local hypothesis {nm}"
  let mut centers : Array Nat := #[]
  let mut wx : Array Int := #[]
  let mut wy : Array Int := #[]
  for row in rs.getElems do
    let `(($c:num, $x, $y)) := row | throwErrorAt row "expected (center,x,y)"
    centers := centers.push c.getNat
    wx := wx.push (← termInt x)
    wy := wy.push (← termInt y)
  let mut rev : Array Int := #[]
  let mut fwd : Array Int := #[]
  let mut low : Array Int := #[]
  for row in bs.getElems do
    let `(($m, $n, $k)) := row | throwErrorAt row "expected (reverse,forward,bound)"
    rev := rev.push (← termInt m)
    fwd := fwd.push (← termInt n)
    low := low.push (← termInt k)
  let b := rev.size
  let mkNatRefl (n : Nat) : Expr :=
    mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Nat) (mkRawNatLit n)
  let mut items : Array (Expr × Expr) := #[]
  for i in [:centers.size] do
    let x := wx[i]!
    let y := wy[i]!
    if x != 0 || y != 0 then
      let cNat := centers[i]!
      let cFin := mkApp (mkConst ``fin11) (mkRawNatLit cNat)
      let dst := 3 * cNat + 1
      let dstE := mkRawNatLit dst
      let dxE := rawIntExpr ((den : Int) * x)
      let dyE := rawIntExpr ((den : Int) * y)
      let cost : Int := ↑(Nat.sqrt (rad * rad * (x.natAbs * x.natAbs + y.natAbs * y.natAbs)) + 1)
      let costE := rawIntExpr cost
      let hVar ← getVar s!"r{i}"
      if i < 2 * b then
        let j := i / 2
        let src := 3 * j
        let srcE := mkRawNatLit src
        let rowE := mkApp5 (mkConst ``LocalProjection.Row.rod) srcE dstE dxE dyE costE
        let pfE := mkAppN (mkConst ``hold_rim_rod)
          #[aExpr, sExpr, tExpr, zExpr, pExpr, mkRawNatLit j, srcE, dstE, cFin,
            dxE, dyE, costE, mkNatRefl src, mkNatRefl dst, hVar]
        items := items.push (rowE, pfE)
      else
        let f := (i - 2 * b) / 3
        let src := 3 * f + 2
        let srcE := mkRawNatLit src
        let rowE := mkApp5 (mkConst ``LocalProjection.Row.rod) srcE dstE dxE dyE costE
        let pfE := mkAppN (mkConst ``hold_face_rod)
          #[aExpr, sExpr, tExpr, zExpr, pExpr, mkRawNatLit f, srcE, dstE, cFin,
            dxE, dyE, costE, mkNatRefl src, mkNatRefl dst, hVar]
        items := items.push (rowE, pfE)
  for j in [:b] do
    let src := 3 * j
    let srcE := mkRawNatLit src
    let loE := rawIntExpr rev[j]!
    let hiE := rawIntExpr fwd[j]!
    let dxE := rawIntExpr ((den : Int) * (wx[2 * j]! + wx[2 * j + 1]!))
    let dyE := rawIntExpr ((den : Int) * (wy[2 * j]! + wy[2 * j + 1]!))
    let kE := rawIntExpr low[j]!
    let hlVar ← getVar s!"l{j}"
    let huVar ← getVar s!"u{j}"
    let rowE := mkApp6 (mkConst ``LocalProjection.Row.arc) srcE loE hiE dxE dyE kE
    let pfE := mkAppN (mkConst ``hold_arc)
      #[aExpr, sExpr, tExpr, zExpr, pExpr, mkRawNatLit j, srcE,
        loE, hiE, dxE, dyE, kE, mkNatRefl src, hlVar, huVar]
    items := items.push (rowE, pfE)
  let (trExpr, hitExpr) := buildRTree siteExpr sExpr items 0 items.size
  let validExpr := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``reject_tree)
    #[mkRawNatLit rad, mkRawNatLit den, trExpr, validExpr, sExpr, smallExpr,
      aExpr, tExpr, zExpr, pExpr, hitExpr]

macro "projection_leaf " name:ident " using " _rule:ident threshold:ident
    radius:num denominator:num " at " anchor:num
    " rods% " "[" rs:term,* "]" " sectors% " "[" bs:term,* "]" : command => do
  let mut center := #[]
  for row in rs.getElems do
    let `(($c:num, $_x, $_y)) := row | Macro.throwErrorAt row "expected (center,x,y)"
    center := center.push c
  let mut rev := #[]
  let mut fwd := #[]
  for row in bs.getElems do
    let `(($m, $n, $_k)) := row | Macro.throwErrorAt row "expected (reverse,forward,bound)"
    rev := rev.push m
    fwd := fwd.push n
  let b := rev.size
  if anchor.getNat ≥ b || center.size < 2*b || (center.size-2*b)%3 != 0 then
    Macro.throwError "bad anchor or incidence count"
  let mut ids : Array Ident := #[]
  let mut tys : Array Term := #[]
  let a ← `(t $anchor)
  for i in [:center.size] do
    let h := mkIdent (.mkSimple s!"r{i}")
    let point ← if i < 2*b then `(pt (t $(number (i/2)))) else `(p $(number ((i-2*b)/3)))
    let c := center[i]!
    ids := ids.push h
    tys := tys.push (← `(d $point (z $c) ≤ s))
  for i in [:b] do
    let j := number i
    let l := mkIdent (.mkSimple s!"l{i}")
    let u := mkIdent (.mkSimple s!"u{i}")
    let m ← signed (← integer rev[i]!)
    let n ← signed (← integer fwd[i]!)
    ids := ids.push l
    tys := tys.push (← `(B (t $j) $a $m))
    ids := ids.push u
    tys := tys.push (← `(B $a (t $j) $n))
  let smallTerm ←
    if threshold.getId == `limit && radius.getNat == 19 && denominator.getNat == 50 then
      `(lt.le.trans threshold_limit)
    else
      `(lt.le.trans (show ($threshold : ℝ) ≤ ((($radius : ℕ) : ℝ) / ($denominator : ℕ)) ^ 2 by
          unfold $threshold; norm_num))
  `(command|
    theorem $name {s : ℝ} (lt : s < $threshold) (t : ℕ → ℝ)
      (z : Fin 11 → P) (p : ℕ → P) $[($ids : $tys)]* : False :=
      leaf_proof% $radius $denominator $anchor ($smallTerm) s t z p [$rs,*] [$bs,*])

end DiskCover.Plantri.Grid
