import DiskCovering.N22.Classification.Project22B13
import DiskCovering.Combinatorics.Mirror

namespace DiskCover.TwentyTwo
open Plantri Real Project22B13
variable {n l : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

def index22 (l j : ℕ) (rev : Bool) (i : ℕ) :=
  (j + if rev then l-1-i else i)%l

theorem shift (a : Arcs z s l u θ) (lap : θ l = θ 0+2*π) {j : ℕ} (hj : j < l) :
    ∃ φ, Arcs z s l (fun i => u ((j+i)%l)) φ ∧ φ l = φ 0+2*π := by
  let f := fun i => if i < l then θ i else θ (i-l)+2*π
  refine ⟨fun i => f (j+i),?_,by simp [f,hj]⟩
  intro i hi
  dsimp only [f]
  by_cases h : j+i < l
  · rw [ite_eq_left h,Nat.mod_eq_of_lt h]
    split
    · exact a _ h
    have e : j+i+1 = l := by omega
    have q := a (j+i) h
    rw [e,lap] at q
    rw [show j+(i+1)=l by omega,Nat.sub_self]
    exact q
  rw [ite_eq_right h,ite_eq_right (by omega : ¬j+(i+1)<l),Nat.mod_eq_sub_mod (by omega),
    Nat.mod_eq_of_lt (by omega : j+i-l<l),show j+(i+1)-l=j+i-l+1 by omega]
  obtain ⟨o,b⟩ := a (j+i-l) (by omega)
  refine ⟨by linarith,?_⟩
  rintro x ⟨v,r⟩
  have t := b (x-2*π) ⟨by linarith,by linarith⟩
  rw [← Plantri.wrap (x-2*π),sub_add_cancel] at t
  exact t

theorem oriented (a : Arcs z s l u θ) (lap : θ l = θ 0+2*π)
    {j : ℕ} (hj : j < l) (rev : Bool) (f : ℕ → Fin n)
    (same : ∀ i < l, f i = u (index22 l j rev i)) :
    ∃ (T : P → P) (φ : ℕ → ℝ), Arcs (T ∘ z) s l f φ ∧ φ l = φ 0+2*π ∧
      ∀ x y, d (T x) (T y) = d x y := by
  obtain ⟨v,b,e⟩ := shift a lap hj
  cases rev
  · refine ⟨id,v,?_,e,fun _ _ => rfl⟩
    intro i hi
    rw [same i hi]
    exact b i hi
  refine ⟨reflY,fun i => -v (l-i),?_,by simp [e],refl_dist⟩
  intro i hi
  obtain ⟨o,h⟩ := b (l-1-i) (by omega)
  rw [show l-1-i+1=l-i by omega] at o h
  dsimp only [Function.comp_apply]
  rw [show l-(i+1)=l-1-i by omega,same i hi]
  refine ⟨neg_le_neg o,?_⟩
  rintro t ⟨x,y⟩
  rw [show Plantri.pt t = reflY (Plantri.pt (-t)) by simp [reflY,Plantri.pt],refl_dist]
  exact h _ ⟨by linarith,by linarith⟩

def forbids (l : ℕ) (F : Pattern) :=
  ∀ {m} {y : Layout m} {v ψ r}, r < cutoff → Arcs y r l v ψ →
    ψ l = ψ 0+2*π → Meets y v r F → False

theorem orbit {F : Pattern} (ban : forbids l F) (lt : s < cutoff)
    (w : Witness g z s) (a : Arcs z s l u θ) (lap : θ l = θ 0+2*π)
    {j : ℕ} (hj : j < l) (rev : Bool) (f : ℕ → Fin n)
    (same : ∀ i < l, f i = u (index22 l j rev i)) : ¬ Occurs g f F := by
  intro occ
  obtain ⟨T,φ,arc,turn,iso⟩ := oriented a lap hj rev f same
  apply ban lt arc turn
  intro t m
  obtain ⟨x,hx,k⟩ := occ t m
  obtain ⟨p,_,b,c,e⟩ := w.2 _ hx
  refine ⟨T p,?_⟩
  intro i hi
  rw [Function.comp_apply,iso]
  rcases k _ hi with q|q|q <;> rw [q] <;> assumption

end DiskCover.TwentyTwo
