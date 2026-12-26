import DiskCovering.Optimization.QuadraticElimination
import DiskCovering.N21.Classification.Radial21
namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Real
variable {n : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem five_rods {p x y : P} (a : d p x ≤ s) (e : d x y ≤ 16*s) :
    d p y ≤ 25*s := by
  unfold d at *
  linarith only [a,e,sq_nonneg (4*p.1-5*x.1+y.1),sq_nonneg (4*p.2-5*x.2+y.2)]

private theorem endpoint {p q : ℝ} (lt : s < limit)
    (cap : q-p ≤ π) (e : d (Plantri.pt p) (Plantri.pt q) ≤ 36*s) :
    q-p ≤ 2900000*Grid.unit := by
  have k := upperCos 2900000 (by decide) (-24800) (by decide +kernel)
  have r := angleCut (k:=2900000) cap (by decide) (by
    norm_num at k ⊢
    unfold limit at lt
    linarith)
  norm_num at r
  linarith

private theorem chord_low {p q : ℝ} (l : 2865000*Grid.unit ≤ q-p) (u : q-p ≤ π) :
    245/100 ≤ d (Plantri.pt p) (Plantri.pt q) := by
  have co := upperCos 2865000 (by decide) (-22600) (by decide +kernel)
  norm_num at co
  have e := chord_length p (q-p)
  rw [add_sub_cancel] at e
  linarith [cos_le_cos_of_nonneg_of_le_pi (by unfold Grid.unit; positivity) u l]

-- Reusable with any anchor assignment and any site count.
theorem anchor_ban {p q r : ℝ} {x y t : P} (lt : s < limit)
    (left : q-p ≤ π) (right : r-q ≤ π) (wide : 5765000*Grid.unit ≤ r-p)
    (a : d (Plantri.pt p) x ≤ s) (b : d (Plantri.pt q) y ≤ s) (c : d (Plantri.pt r) t ≤ s)
    (f : d x y ≤ 16*s) (h : d t y ≤ 16*s) : False := by
  have k := endpoint lt left (three_rods a b f)
  have j := endpoint lt right (three_rods b c (show d y t ≤ 16*s by unfold d at h ⊢; linarith))
  have u := chord_low (by linarith : 2865000*Grid.unit ≤ q-p) left
  have v := chord_low (by linarith : 2865000*Grid.unit ≤ r-q) right
  have cp := upperCos 4200000 (by decide) (-87600) (by decide +kernel)
  norm_num at cp
  have w : 375/100 ≤ d (Plantri.pt p) (Plantri.pt r) := by
    have e := chord_length p (r-p)
    rw [add_sub_cancel] at e
    have ch : cos (2*π-(r-p)) ≤ cos (4200000*Grid.unit) := by
      unfold Grid.unit at *
      apply cos_le_cos_of_nonneg_of_le_pi <;> linarith [pi_pos]
    rw [cos_two_pi_sub] at ch
    linarith
  have m := three_anchor (five_rods a f) b (five_rods c h)
  unfold limit at lt
  linarith only [m,u,v,w,lt]

noncomputable def twice (θ : ℕ → ℝ) (i : ℕ) := if i < 14 then θ i else θ (i-14)+2*π

theorem stretched (a : Arcs z s 14 u θ) (lap : θ 14 = θ 0 + 2*π) :
    Arcs z s 28 (fun i => u (i%14)) (twice θ) := by
  intro i hi
  unfold twice
  dsimp only
  by_cases h : i < 14
  · rw [ite_eq_left h,Nat.mod_eq_of_lt h]
    split
    · exact a _ h
    have e : i+1 = 14 := by omega
    have q := a i h
    rw [e,lap] at q
    rw [e,Nat.sub_self]
    exact q
  rw [ite_eq_right h,ite_eq_right (by omega : ¬i+1<14),Nat.mod_eq_sub_mod (by omega),
    Nat.mod_eq_of_lt (by omega : i-14<14),show i+1-14=i-14+1 by omega]
  obtain ⟨o,b⟩ := a (i-14) (by omega)
  refine ⟨by linarith,?_⟩
  rintro x ⟨l,r⟩
  have v := b (x-2*π) ⟨by linarith,by linarith⟩
  rw [← Plantri.wrap (x-2*π),sub_add_cancel] at v
  exact v

def twoWings (B : ℕ) (A : Pack n) := decide (B=14 →
  ∀ i j k : Fin n, i.val < B → j.val=(i.val+4)%B → k.val=(i.val+8)%B →
    common A i j = true → common A k j = true → False)

theorem wings_ok (w : Witness g z s) (lt : s < limit) {B : ℕ} (a : Arcs z s B u θ)
    (lap : θ B = θ 0 + 2*π) (seq : ∀ i < B, (u i).val = i)
    (A : Pack n) (sub : A ⊆ g.f) : twoWings B A = true := by
  rw [twoWings,decide_eq_true_eq]
  rintro rfl i j k hi hj hk f h
  have rod {x y} (q : common A x y = true) : d (z x) (z y) ≤ 16*s := by
    unfold common at q
    obtain ⟨v,⟨t,m,l⟩,⟨r,b,c,d⟩⟩ := of_decide_eq_true q
    have q := walk_distance w (i:=x) (j:=y) (m:=2)
      (.cons (j:=v) ⟨t,sub m,l⟩ (.cons ⟨r,sub b,d,c⟩ (.nil _)))
    norm_num at q
    exact q
  have arc := stretched a lap
  obtain ⟨o,p⟩ := arc i.val (by omega)
  obtain ⟨m,q⟩ := arc (i.val+4) (by omega)
  obtain ⟨l,r⟩ := arc (i.val+8) (by omega)
  dsimp only at p q r
  rw [Nat.mod_eq_of_lt hi,show u i.val=i from Fin.ext (seq _ hi)] at p
  rw [show u ((i.val+4)%14)=j from Fin.ext ((seq _ (by omega)).trans hj.symm)] at q
  rw [show u ((i.val+8)%14)=k from Fin.ext ((seq _ (by omega)).trans hk.symm)] at r
  apply anchor_ban lt _ _ _ (p _ ⟨le_rfl,o⟩) (q _ ⟨le_rfl,m⟩) (r _ ⟨l,le_rfl⟩) (rod f) (rod h)
  · have b := span_sum span lt arc (show i.val ≤ i.val+4 by omega) (by omega)
    norm_num [cap,Grid.unit] at b
    linarith [pi_pos]
  · have b := span_sum span lt arc (show i.val+4 ≤ i.val+8+1 by omega) (by omega)
    norm_num [cap,Grid.unit] at b
    linarith [pi_pos]
  have b := span_sum span lt arc (show i.val+8+1 ≤ i.val+14 by omega) (by omega)
  have e : twice θ (i.val+14) = twice θ i.val + 2*π := by simp [twice,hi]
  rw [e] at b
  norm_num [cap,Grid.unit] at b ⊢
  linarith

#print axioms anchor_ban
#print axioms wings_ok
end DiskCover.TwentyOne
