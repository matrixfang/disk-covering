import DiskCovering.N21.Classification.AnchorBan
import DiskCovering.N21.Classification.LocalBan
import DiskCovering.Combinatorics.Mirror

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Real
variable {n B : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem reverse_arcs (a : Arcs z s B u θ) :
    Arcs (reflY ∘ z) s B (fun i => u (B-1-i)) (fun i => -θ (B-i)) := by
  intro i hi
  obtain ⟨l,h⟩ := a (B-1-i) (by omega)
  rw [show B-1-i+1=B-i by omega] at l h
  dsimp only [Function.comp_apply]
  rw [show B-(i+1)=B-1-i by omega]
  refine ⟨neg_le_neg l,?_⟩
  rintro t ⟨x,y⟩
  rw [show Plantri.pt t = reflY (Plantri.pt (-t)) by simp [reflY,Plantri.pt],refl_dist]
  exact h _ ⟨by linarith,by linarith⟩

def slot (j : Fin 14) (rev : Bool) (i : ℕ) := (j.val + (if rev then 14-1-i else i))%14

theorem flip_lap (lap : θ B = θ 0 + 2*π) :
    -θ (B-B) = -θ (B-0) + 2*π := by
  rw [Nat.sub_self,Nat.sub_zero,lap]
  ring

theorem orient (a : Arcs z s B u θ) (lap : θ B = θ 0 + 2*π) (rev : Bool) :
    ∃ (y : Layout n) (φ : ℕ → ℝ), Arcs y s B (fun i => u (if rev then B-1-i else i)) φ ∧
      φ B = φ 0 + 2*π ∧ ∀ i k, d (y i) (y k) = d (z i) (z k) := by
  cases rev
  · exact ⟨z,θ,a,lap,fun _ _ => rfl⟩
  exact ⟨reflY ∘ z,fun i => -θ (B-i),reverse_arcs a,flip_lap lap,fun _ _ => refl_dist _ _⟩

theorem slice_arcs {k : ℕ} (a : Arcs z s (k+B) u θ) :
    Arcs z s B (fun i => u (k+i)) (fun i => θ (k+i)) := by
  intro i hi
  exact a (k+i) (by omega)

theorem frame14 (a : Arcs z s 14 u θ) (lap : θ 14 = θ 0 + 2*π)
    (j : Fin 14) (rev : Bool) :
    ∃ (y : Layout n) (φ : ℕ → ℝ), Arcs y s 14 (u ∘ slot j rev) φ ∧
      φ 14 = φ 0 + 2*π ∧ ∀ i k, d (y i) (y k) = d (z i) (z k) := by
  have r : Arcs z s (j.val+14) (fun i => u (i%14)) (twice θ) :=
    fun i h => stretched a lap i (by omega)
  have l : twice θ (j.val+14) = twice θ j.val + 2*π := by simp [twice,j.isLt]
  exact orient (slice_arcs (k:=j.val) (B:=14) r) l rev

abbrev match14 (A : Pack n) (f : ℕ → Fin n) : Prop :=
  ∃ v, edge (mesh [] A) (f 3) v ∧ edge (mesh [] A) (f 6) v ∧
    edge (mesh [] A) (f 10) (f 12) ∧ edge (mesh [] A) (f 0) (f 12)

def avoid14 (B : ℕ) (A : Pack n) : Bool :=
  if h : B = 14 ∧ 14 ≤ n then
    let f := fun i => (⟨i%14,by omega⟩ : Fin n)
    by exact decide (∀ j rev, ¬match14 A (f ∘ slot j rev))
  else true

theorem avoid_ok (w : Witness g z s) (lt : s < limit) (a : Arcs z s B u θ)
    (lap : θ B = θ 0 + 2*π) (seq : ∀ i < B, (u i).val = i)
    (A : Pack n) (sub : A ⊆ g.f) : avoid14 B A = true := by
  unfold avoid14
  split
  · rename_i h
    obtain ⟨rfl,hn⟩ := h
    dsimp only
    rw [decide_eq_true_eq]
    intro j rev
    let f := fun i => (⟨i%14,by omega⟩ : Fin n)
    have e : f ∘ slot j rev = u ∘ slot j rev := by
      funext i
      apply Fin.ext
      simp only [Function.comp_apply,f,slot,Nat.mod_mod]
      exact (seq _ (by omega)).symm
    change ¬match14 A (f ∘ slot j rev)
    rw [e]
    rintro ⟨v,x,y,c,d'⟩
    obtain ⟨p,φ,arc,l,iso⟩ := frame14 a lap j rev
    have lift {i k} (t : edge (mesh [] A) i k) : d (p i) (p k) ≤ 4*s := by
      rw [iso]
      obtain ⟨r,m,b⟩ := t
      exact edge_distance w ⟨r,sub m,b⟩
    exact forbidden lt arc l (p v) (lift x) (lift y) (lift c) (lift d')
  · rfl

#print axioms avoid_ok
end DiskCover.TwentyOne
