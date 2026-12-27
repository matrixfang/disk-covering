import DiskCovering.Geometry.Extrema
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace DiskCover
open Finset
variable {m n : ℕ}

theorem diameter {p q a : P} {s : ℝ} (h : d p a ≤ s) (g : d q a ≤ s) :
    d p q ≤ 4*s := by
  unfold d at *
  linarith only [h,g,sq_nonneg (p.1+q.1-2*a.1),sq_nonneg (p.2+q.2-2*a.2)]

def Adj (i j : Fin m) : Prop := i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 ∨
  i.val = 0 ∧ j.val+1 = m ∨ j.val = 0 ∧ i.val+1 = m

instance (i j : Fin m) : Decidable (Adj i j) := by unfold Adj; infer_instance

-- Integer homogeneous coordinates. The squared radius is bounded by k/10000.
abbrev Data (m : ℕ) := Fin m → ℤ × ℤ × ℤ
def X (a : Data m) (i : Fin m) := (a i).1
def Y (a : Data m) (i : Fin m) := (a i).2.1
def W (a : Data m) (i : Fin m) := (a i).2.2

def Valid (a : Data m) (k : ℤ) : Prop :=
  (∀ i, 0 < W a i ∧ X a i ^ 2 + Y a i ^ 2 = W a i ^ 2) ∧
  ∀ i j, 5000 * (X a i * X a j + Y a i * Y a j) <
    (5000-k) * W a i * W a j ∨ Adj i j

instance (a : Data m) (k : ℤ) : Decidable (Valid a k) := by unfold Valid; infer_instance

noncomputable def pt (a : Data m) (i : Fin m) : P :=
  (X a i / (W a i : ℝ), Y a i / (W a i : ℝ))

variable {a : Data m} {k : ℤ}

theorem unit (v : Valid a k) (i : Fin m) : sq (pt a i) = 1 := by
  have pos : (0 : ℝ) < W a i := by exact_mod_cast (v.1 i).1
  simp only [sq, pt]
  field_simp
  exact_mod_cast (v.1 i).2

theorem adj_of_close (v : Valid a k) {i j : Fin m}
    (h : d (pt a i) (pt a j) ≤ 4*(k/10000 : ℝ)) : Adj i j := by
  rcases v.2 i j with g|g
  · have hi : (0 : ℝ) < W a i := by exact_mod_cast (v.1 i).1
    have hj : (0 : ℝ) < W a j := by exact_mod_cast (v.1 j).1
    have hd : 5000 * dot (pt a i) (pt a j) < 5000 - k := by
      simp only [dot,pt]
      field_simp
      have g' : 5000 * ((X a i : ℝ) * X a j + (Y a i : ℝ) * Y a j) <
          (5000-k) * (W a i : ℝ) * W a j := by exact_mod_cast g
      linarith only [g']
    have e := unit v i
    have f := unit v j
    unfold sq at e f
    unfold d at h
    unfold dot at hd
    linarith only [e,f,h,hd]
  exact g

theorem at_most_two (v : Valid a k) (hm : 4 ≤ m) (g : Fin m → Fin n)
    (c : Layout n) (hg : ∀ i, d (pt a i) (c (g i)) ≤ (k/10000 : ℝ)) (b : Fin n) :
    #{i | g i = b} ≤ 2 := by
  have hc (i j : Fin m) (e : g i = g j) : Adj i j :=
    adj_of_close v (diameter (hg i) (by rw [e]; exact hg j))
  by_contra! h
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := two_lt_card.mp h
  simp only [mem_filter, mem_univ, true_and] at hi hj hl
  have r := hc i j (hi.trans hj.symm)
  have t := hc i l (hi.trans hl.symm)
  have u := hc j l (hj.trans hl.symm)
  unfold Adj at r t u
  have h1 : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have h2 : i.val ≠ l.val := fun e => hil (Fin.ext e)
  have h3 : j.val ≠ l.val := fun e => hjl (Fin.ext e)
  omega

-- Applies to all touching disks or any subfamily actually responsible for the circle.
def Outer (c : Layout n) (s : ℝ) (B : Finset (Fin n)) :=
  (∀ p, sq p = 1 → ∃ i ∈ B, d p (c i) ≤ s) ∧
  (∀ i ∈ B, ∃ p, sq p = 1 ∧ d p (c i) ≤ s)

theorem outer_exists {c : Layout n} {s : ℝ} (cov : Covers c s) : ∃ B, Outer c s B := by
  classical
  refine ⟨univ.filter fun i => ∃ p, sq p = 1 ∧ d p (c i) ≤ s,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := cov p hp.le
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,p,hp,hi⟩,hi⟩
  · exact fun _ h => (mem_filter.mp h).2

theorem capacity (v : Valid a k) (hm : 4 ≤ m) {c : Layout n} {s : ℝ}
    (cov : Covers c s) (hs : s ≤ (k/10000 : ℝ)) (small : 4*s < 1)
    {B : Finset (Fin n)} (hb : Outer c s B) :
    m ≤ B.card * 2 ∧ B.card < n := by
  choose g hg hd using fun i => hb.1 _ (unit v i)
  have he := card_eq_sum_card_fiberwise
    (show Set.MapsTo g ↑(univ : Finset (Fin m)) ↑B from fun i _ => hg i)
  have hsum := he.le.trans (sum_le_card_nsmul _ _ 2
    (fun b _ => at_most_two v hm g c (fun i => (hd i).trans hs) b))
  obtain ⟨j,hj⟩ := cov (0,0) (by simp [D,sq])
  have hj' : j ∉ B := by
    intro hin
    obtain ⟨p,hp,hi⟩ := hb.2 j hin
    have h := diameter hi hj
    simp [d] at h
    unfold sq at hp
    linarith
  have up := card_le_univ (insert j B)
  rw [card_insert_of_notMem hj', Fintype.card_fin] at up
  exact ⟨by simpa using hsum,by omega⟩

end DiskCover
