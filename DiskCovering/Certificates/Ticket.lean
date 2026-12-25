import DiskCovering.Combinatorics.Closure

namespace DiskCover.Plantri
open Finset
variable {n : ℕ} {cat : Finset (Mesh n)}

theorem direct {r : Row n} (m : r.mesh ∈ cat) :
    r.mesh.v = univ → ∃ k ∈ cat, Same r.mesh k :=
  fun _ => ⟨_,m,_,.inl (.refl _)⟩

theorem reverseRow {r : Row n} (m : r.mesh ∈ cat) :
    r.rev.mesh.v = univ → ∃ k ∈ cat, Same r.rev.mesh k :=
  fun _ => ⟨_,m,_,.inr (by rw [Row.rev_eq]; exact .refl _)⟩

namespace EightMaps
abbrev V := Fin 8

def atCode (s : Nat) (i : V) : V := Fin.ofNat 8 ((s >>> (3*i.val)) % 8)

def ren (s t : Nat) (l : ∀ x, atCode t (atCode s x) = x)
    (r : ∀ x, atCode s (atCode t x) = x) : Equiv.Perm V :=
  ⟨atCode s,atCode t,l,r⟩

end EightMaps
end DiskCover.Plantri
