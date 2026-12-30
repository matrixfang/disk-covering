/- Fixed-length projection decoder, used only to write integer witnesses.
   No decisions made here are imported as proof terms. -/
import Init
namespace Encode24

def zeros (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for _ in [:n] do a := a.push 0
  return a

structure Factor where
  left : Array Nat
  right : Array Nat
  inv : FloatArray
  lower : Array (Array (Nat × Float))

def factor (v : Nat) (l r : Array Nat) : Factor := Id.run do
  let mut g := zeros (v*v)
  for a in l, b in r do
    g := g.set! (v*a+a) (g[v*a+a]!+1)
    if b != v then
      g := g.set! (v*b+b) (g[v*b+b]!+1)
      g := g.set! (v*a+b) (g[v*a+b]!-1)
      g := g.set! (v*b+a) (g[v*b+a]!-1)
  let mut d := zeros v
  let mut rows := #[]
  for i in [:v] do
    let t := g[v*i+i]!
    let mut row := #[]
    if t >= 1.0e-10 then
      d := d.set! i (1 / t)
      for j in [i+1:v] do
        let f := g[v*j+i]! * d[i]!
        if f != 0 then
          row := row.push (j,f)
          for k in [i+1:v] do
            g := g.set! (v*j+k) (g[v*j+k]! - f * g[v*i+k]!)
    rows := rows.push row
  return ⟨l,r,d,rows⟩

def Factor.project (f : @& Factor) (s : @& FloatArray) : FloatArray := Id.run do
  let v := f.inv.size
  let mut x := zeros (2*v+2)
  for i in [:f.left.size] do
    let a := f.left[i]! * 2
    let b := f.right[i]! * 2
    x := x.set! a (x[a]! + s[2*i]!)
    x := x.set! (a+1) (x[a+1]! + s[2*i+1]!)
    x := x.set! b (x[b]! - s[2*i]!)
    x := x.set! (b+1) (x[b+1]! - s[2*i+1]!)
  x := (x.set! (2*v) 0).set! (2*v+1) 0
  for i in [:v] do
    let a := i*2
    let re := x[a]!
    let im := x[a+1]!
    for (j,k) in f.lower[i]! do
      x := x.set! (2*j) (x[2*j]! - re*k)
      x := x.set! (2*j+1) (x[2*j+1]! - im*k)
    x := x.set! a (re*f.inv[i]!)
    x := x.set! (a+1) (im*f.inv[i]!)
  for t in [:v] do
    let i := v-1-t
    let a := i*2
    let mut re := x[a]!
    let mut im := x[a+1]!
    for (j,k) in f.lower[i]! do
      re := re - x[2*j]! * k
      im := im - x[2*j+1]! * k
    x := x.set! a re
    x := x.set! (a+1) im
  let mut y := FloatArray.emptyWithCapacity s.size
  for i in [:f.left.size] do
    let a := f.left[i]! * 2
    let b := f.right[i]! * 2
    y := (y.push (x[a]!-x[b]!)).push (x[a+1]!-x[b+1]!)
  return y

def decode (f : Factor) (a : FloatArray) (n b steps : Nat) : FloatArray := Id.run do
  let r : Float := 0.245302
  let mut z := zeros (2*(n+b))
  let mut u := zeros (2*(n+b))
  for i in [:n+b] do
    let j := f.left[i]!
    if j < b then
      z := z.set! (2*i) a[4*j]!
      z := z.set! (2*i+1) a[4*j+1]!
  for _ in [:steps] do
    let mut tmp := FloatArray.emptyWithCapacity z.size
    for i in [:z.size] do tmp := tmp.push (z[i]!-u[i]!)
    let y := f.project tmp
    for i in [:n+b] do
      let k := 2*i
      let re := y[k]!*1.7-z[k]!*0.7+u[k]!
      let im := y[k+1]!*1.7-z[k+1]!*0.7+u[k+1]!
      let mut p := re
      let mut q := im
      if i < n then
        let w := r / Float.sqrt (max (r*r) (re*re+im*im))
        p := re*w
        q := im*w
      else
        let j := 4*(i-n)
        let c := a[j]!
        let s := a[j+1]!
        let t := min 1 (max a[j+2]! (c*re+s*im))
        let h := min a[j+3]! (max (-a[j+3]!) (c*im-s*re))
        p := t*c-h*s
        q := t*s+h*c
      z := z.set! k p
      z := z.set! (k+1) q
      u := u.set! k (re-p)
      u := u.set! (k+1) (im-q)
  let y := f.project u
  let mut out := FloatArray.emptyWithCapacity (2*n)
  for i in [:2*n] do out := out.push (u[i]!-y[i]!)
  return out

end Encode24
