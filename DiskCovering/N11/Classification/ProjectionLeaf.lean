import DiskCovering.N11.Classification.Grid

/-!
A projection certificate is a table in the order of the mesh incidences.
Each rim point supplies two rods, then each face point supplies three.
The first column of each weight triple is the center label. The other two
are the signed components of its force. A sector triple gives the reverse
and forward angle bounds and a certified lower bound on the projection.

This syntax expands to an ordinary theorem with one hypothesis per rod and
two per sector. All estimates, including those suggested by integer square
root, are checked by the kernel. The final cancellation uses only linarith.
-/
namespace DiskCover.Plantri.Grid
/-- Compose two bounds and normalize the resulting integer for the next step. -/
theorem joinAt {x y z : ℝ} {m n : ℤ} (k : ℤ) (a : B x y m) (b : B y z n)
    (eq : m+n=k := by decide +kernel) : B x z k := eq ▸ link a b

open Lean

private def number (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩

private def signed (n : Int) : MacroM Term := do
  if n < 0 then `((-$(number n.natAbs))) else pure (number n.natAbs)

private def integer (t : Term) : MacroM Int := do
  match t with
  | `($n:num) => return n.getNat
  | `(-$n:num) => return -(n.getNat : Int)
  | _ => Macro.throwErrorAt t "expected an integer literal"

-- Pairwise addition keeps the proof depth logarithmic.
private partial def sumBounds (xs : Array Term) : MacroM Term := do
  if xs.isEmpty then Macro.throwError "empty projection sum"
  if xs.size = 1 then return xs[0]!
  let mid := xs.size / 2
  let left ← sumBounds (xs.extract 0 mid)
  let right ← sumBounds (xs.extract mid xs.size)
  `(add_le_add $left $right)

macro "projection_leaf " name:ident " using " rule:ident threshold:ident
    radius:num denominator:num " at " anchor:num
    " rods% " "[" rs:term,* "]" " sectors% " "[" bs:term,* "]" : command => do
  let mut center := #[]
  let mut wx := #[]
  let mut wy := #[]
  for row in rs.getElems do
    let `(($c:num, $x, $y)) := row | Macro.throwErrorAt row "expected (center,x,y)"
    center := center.push c
    wx := wx.push x
    wy := wy.push y
  let mut rev := #[]
  let mut fwd := #[]
  let mut low := #[]
  for row in bs.getElems do
    let `(($m, $n, $k)) := row | Macro.throwErrorAt row "expected (reverse,forward,bound)"
    rev := rev.push m
    fwd := fwd.push n
    low := low.push k
  let b := rev.size
  if anchor.getNat ≥ b || center.size < 2*b || (center.size-2*b)%3 != 0 then
    Macro.throwError "bad anchor or incidence count"
  let mut ids : Array Ident := #[]
  let mut tys : Array Term := #[]
  let mut upper := #[]
  let mut lower := #[]
  let a ← `(t $anchor)
  for i in [:center.size] do
    let x ← integer wx[i]!
    let y ← integer wy[i]!
    let h := mkIdent (.mkSimple s!"r{i}")
    let point ← if i < 2*b then `(pt (t $(number (i/2)))) else `(p $(number ((i-2*b)/3)))
    let c := center[i]!
    ids := ids.push h
    tys := tys.push (← `(d $point (z $c) ≤ s))
    if x != 0 || y != 0 then
      let cost := number (Nat.sqrt (radius.getNat^2 * (x.natAbs^2+y.natAbs^2)) + 1)
      let hit ← if i < 2*b then `(Force.ends (a:=$a) $h) else `(Force.rotated $a $h)
      upper := upper.push (← `($rule $(← signed x) $(← signed y) $cost (by decide +kernel) lt $hit))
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
    let component (w : Array Term) : MacroM Term := do
      signed (denominator.getNat * ((← integer w[2*i]!) + (← integer w[2*i+1]!)))
    let x ← component wx
    let y ← component wy
    let k ← integer low[i]!
    let estimate ← if k ≥ 0 then
        `(support $x $y $(← signed k) $l $u (by decide +kernel))
      else
        `(fallback $x $y $(← signed k) (t $j - $a) (by decide +kernel))
    lower := lower.push estimate
  let top ← sumBounds upper
  let bot ← sumBounds lower
  `(command|
    theorem $name {s : ℝ} (lt : s < $threshold) (t : ℕ → ℝ)
      (z : Fin 11 → P) (p : ℕ → P) $[($ids : $tys)]* : False := by
        have top := $top
        have bot := $bot
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at top bot
        linarith only [top, bot])

end DiskCover.Plantri.Grid
