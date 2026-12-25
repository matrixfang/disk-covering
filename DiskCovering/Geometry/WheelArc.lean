import DiskCovering.Geometry.WheelOrder
open Real Set DiskCover
noncomputable section
namespace Disk8.Wheel
variable {c : Layout 8} {s t : ℝ} {σ : Equiv.Perm I}
def next (i : J) := i+1
def mark (t : ℝ) (i : J) := t + m i
def endMark (t : ℝ) (i : J) := if i.val=6 then mark t (next i)+1400 else mark t (next i)
def Mark (t : ℝ) (i : J) (x : ℝ) := x = mark t i ∨ x = mark t i + 1400

theorem gap (t : ℝ) (i : J) :
    mark t i + 146 ≤ endMark t i ∧ endMark t i ≤ mark t i + 209 := by
  change Fin 7 at i
  fin_cases i <;> norm_num [endMark,mark,m,next,Fin.val_add] <;> constructor <;> linarith

theorem lastMark (t : ℝ) (i : J) : Mark t (next i) (endMark t i) := by
  unfold endMark Mark
  split <;> simp

theorem otherMark (t : ℝ) (i k : J) (h : k ≠ i) (j : k ≠ next i) :
    ∃ w, Mark t k w ∧ endMark t i + 146 ≤ w ∧ w ≤ mark t i + 1254 := by
  have iv : (i.val:ℝ) ≤ 6 := by exact_mod_cast (show i.val ≤ 6 by omega)
  have kv : (k.val:ℝ) ≤ 6 := by exact_mod_cast (show k.val ≤ 6 by omega)
  have il := Nat.cast_nonneg (α:=ℝ) i.val
  have kl := Nat.cast_nonneg (α:=ℝ) k.val
  have nv : (next i).val = (i.val+1)%7 := rfl
  have kn : k.val ≠ (next i).val := fun e => j (Fin.ext e)
  have ki : k.val ≠ i.val := fun e => h (Fin.ext e)
  by_cases l : i.val < k.val
  · have d : (i.val:ℝ)+2 ≤ k.val := by exact_mod_cast (show i.val+2 ≤ k.val by omega)
    refine ⟨mark t k,.inl rfl,?_,?_⟩
    · have := (gap t i).2; unfold mark m at *;linarith
    · unfold mark m;linarith
  · have d : (k.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show k.val+1 ≤ i.val by omega)
    refine ⟨mark t k+1400,.inr rfl,?_,?_⟩
    · by_cases hi : i.val = 6
      · have f : (1:ℝ) ≤ k.val := by exact_mod_cast (show 1 ≤ k.val by omega)
        have := (gap t i).2; unfold mark m at *;linarith
      · have f : (i.val:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
        have := (gap t i).2; unfold mark m at *;linarith
    · unfold mark m;linarith

theorem Order.away (o : Order c s t σ) {i : J} {x y : ℝ} (mk : Mark t i x)
    (lo : x + 137 ≤ y) (hi : y ≤ x + 1263) : ¬hit c s (σ (A i)) y := by
  have l : hit c s (σ (A i)) (x-72) := by
    rcases mk with rfl|rfl
    · exact o.left i
    · unfold hit
      rw [show mark t i+1400-72=mark t i-72+1400 by ring,period];exact o.left i
  have r : hit c s (σ (A i)) (x+73) := by
    rcases mk with rfl|rfl
    · exact o.right i
    · unfold hit
      rw [show mark t i+1400+73=mark t i+73+1400 by ring,period];exact o.right i
  intro p
  by_cases b : y ≤ x+1100
  · exact notBoth o.small l p (by linarith) (by linarith)
  · exact notBoth o.small r p (by linarith) (by linarith)

theorem Order.localize (o : Order c s t σ) (i : J) {x : ℝ}
    (hx : x ∈ Icc (mark t i) (endMark t i)) {k : I} (hk : hit c s k x) :
    k = σ (A i) ∨ k = σ (A (next i)) := by
  obtain ⟨j,rfl⟩ := σ.surjective k
  rcases labels j with rfl|⟨j,rfl⟩
  · exact (noOrigin o.small o.inner _ hk).elim
  by_cases h : j = i
  · exact .inl (by rw [h])
  by_cases f : j = next i
  · exact .inr (by rw [f])
  obtain ⟨w,mk,l,u⟩ := otherMark t i j h f
  exact (o.away (y:=x+1400) mk (by linarith [hx.1]) (by linarith [hx.2])
    (by unfold hit; rw [period]; exact hk)).elim

theorem Order.exclude (o : Order c s t σ) (i : J) {x : ℝ}
    (hx : x ∈ Icc (endMark t i) (mark t i+1400))
    (h : hit c s (σ (A i)) x) (k : hit c s (σ (A (next i))) x) : False := by
  have ⟨l,u⟩ := gap t i
  by_cases b : x ≤ mark t i+1263
  · exact o.away (.inl rfl) (by linarith [hx.1]) b h
  exact o.away (lastMark t i) (by linarith [hx.1]) (by linarith [hx.2]) k

def Adj (i j : J) := i = j ∨ j = next i ∨ i = next j

theorem Order.only (o : Order c s t σ) {x : P} {i j : J}
    (u : d x (c (σ (A i))) ≤ s) (v : d x (c (σ (A j))) ≤ s) : Adj i j := by
  suffices aux : ∀ k l : J, k.val < l.val → ¬Adj k l →
      d x (c (σ (A k))) ≤ s → d x (c (σ (A l))) ≤ s → False by
    by_contra h
    rcases lt_trichotomy i.val j.val with e|e|e
    · exact aux i j e h u v
    · exact h (.inl (Fin.ext e))
    · exact aux j i e (by unfold Adj at *;tauto) v u
  intro k l ord ne p q
  have bounds : ∀ a b : J, a.val < b.val → ¬Adj a b →
      a.val+2 ≤ b.val ∧ b.val ≤ a.val+5 := by
    unfold Adj
    decide
  obtain ⟨lb,ub⟩ := bounds k l ord ne
  have a : (k.val:ℝ)+2 ≤ l.val := by exact_mod_cast lb
  have b : (l.val:ℝ) ≤ k.val+5 := by exact_mod_cast ub
  by_cases w : l.val ≤ k.val+3
  · have d' : (l.val:ℝ) ≤ k.val+3 := by exact_mod_cast w
    have bad := four ((o.left k : d _ _ ≤ s).trans o.small)
      ((o.right l : d _ _ ≤ s).trans o.small) (p.trans o.small) (q.trans o.small)
    exact (long (x:=t+m k-72) (y:=t+m l+73) (by unfold m; linarith)
      (by unfold m;linarith)).not_ge bad
  · have d' : (k.val:ℝ)+4 ≤ l.val := by exact_mod_cast (show k.val+4 ≤ l.val by omega)
    have bad := four ((o.right k : d _ _ ≤ s).trans o.small)
      ((o.left l : d _ _ ≤ s).trans o.small) (p.trans o.small) (q.trans o.small)
    exact (long (x:=t+m k+73) (y:=t+m l-72) (by unfold m; linarith)
      (by unfold m;linarith)).not_ge bad

theorem Order.third (o : Order c s t σ) (i : J) {x : P}
    (u : d x (c (σ (A i))) ≤ s) (v : d x (c (σ (A (next i)))) ≤ s)
    {k : I} (w : d x (c k) ≤ s) (l : k ≠ σ (A i)) (r : k ≠ σ (A (next i))) :
    k = σ 7 := by
  obtain ⟨j,rfl⟩ := σ.surjective k
  rcases labels j with rfl|⟨a,rfl⟩
  · rfl
  have aux : ∀ i a : J, Adj i a → Adj (next i) a → a=i ∨ a=next i := by
    unfold Adj; decide
  rcases aux i a (o.only u w) (o.only v w) with rfl|rfl
  · exact (l rfl).elim
  · exact (r rfl).elim
end Disk8.Wheel
