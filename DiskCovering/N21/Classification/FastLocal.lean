import DiskCovering.N21.Classification.FastSpan
import DiskCovering.N21.Classification.OrbitBan
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {L : List (Face n)}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

inductive LocalCut (n : ℕ) where
  | wings (i j k x y : Fin n) (a b c d : ℕ)
  | four (shift : Fin 14) (rev : Bool) (x : Fin n) (a b c d : ℕ)

def localTest (L : List (Face n)) : LocalCut n → Bool
  | .wings i j k x y a b c d =>
    decide (i.val < 14 ∧ j.val=(i.val+4)%14 ∧ k.val=(i.val+8)%14) &&
      linkAt L a i x && linkAt L b j x && linkAt L c k y && linkAt L d j y
  | .four shift rev x a b c d =>
    if h : 14 ≤ n then
      let f := fun i => (⟨slot shift rev i,Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<14)) h⟩ : Fin n)
      linkAt L a (f 3) x && linkAt L b (f 6) x && linkAt L c (f 10) (f 12) &&
        linkAt L d (f 0) (f 12)
    else false

theorem local_ok (seq : Aligned R u) (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) {cut : LocalCut n}
    (h : localTest L cut) : ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  have fix (i : Fin n) (hi : i.val < 14) : σ i=i :=
    (fixed_owner seq rim hi).trans (Fin.ext (seq _ hi).1)
  have owner := fun i hi => (seq i hi).1
  cases cut with
  | wings i j k x y a b c d =>
    simp only [localTest,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hi,hj,hk⟩,e⟩,f⟩,q⟩,r⟩ := h
    have P := wings_ok w lt arcs lap owner g.f (Subset.refl _)
    rw [twoWings,decide_eq_true_eq] at P
    have common' {i j x : Fin n} {a b} (p : i.val < 14) (t : j.val < 14)
        (m : linkAt L a i x) (l : linkAt L b j x) : common g.f i j = true := by
      have E := edge_at ok m
      have F := edge_at ok l
      rw [fix i p] at E
      rw [fix j t] at F
      exact decide_eq_true ⟨σ x,E,F⟩
    exact P rfl i j k hi hj hk (common' hi (by omega) e f)
      (common' (by omega) (by omega) q r)
  | four shift rev x a b c d =>
    rw [localTest] at h
    split at h
    · rename_i hn
      let f := fun i => (⟨slot shift rev i,Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<14)) hn⟩ : Fin n)
      have eq (i) : σ (f i)=u (slot shift rev i) :=
        fixed_owner seq rim (i:=f i) (Nat.mod_lt _ (by decide))
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨e,b'⟩,c'⟩,d'⟩ := h
      obtain ⟨p,φ,arc,l,iso⟩ := frame14 arcs lap shift rev
      have lift {i j : Fin n} {t} (a : linkAt L t i j) :
          DiskCover.d (p (σ i)) (p (σ j)) ≤ 4*s := by
        rw [iso]
        exact edge_distance w (edge_at ok a)
      have E := lift e
      have F := lift b'
      have G := lift c'
      have H := lift d'
      apply forbidden lt arc l (p (σ x)) <;>
        simp only [Function.comp_apply,← eq] <;> assumption
    · contradiction

#print axioms local_ok
end DiskCover.Frontier
