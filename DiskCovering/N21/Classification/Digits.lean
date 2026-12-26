import Lean
namespace DiskCover.Digits

-- Little endian base-46 variable width digits. Exclude quotes and backslashes.
def numbers (s : String) : Array Nat := Id.run do
  let mut buf := #[]
  let mut a := 0
  let mut m := 1
  for c in s.toUTF8.data do
    let x := c.toNat
    let u := x - (if x < 35 then 33 else if x < 93 then 34 else 35)
    a := a + (u%46)*m
    if u < 46 then
      buf := buf.push a
      a := 0
      m := 1
    else m := 46*m
  return buf

end DiskCover.Digits
