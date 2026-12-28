import DiskCovering.N22.Classification.Cuts15
import DiskCovering.N22.Classification.Sectors22
import DiskCovering.N22.Direct22

namespace DiskCover.TwentyTwo.Polar
open Real Finset Plantri
noncomputable section
set_option maxHeartbeats 2000000

namespace Fifteen
variable (D : Data 3.948) {S : Finset Label} {φ : Label → ℝ} (A : Sweep S φ)
def loss (j : Label) := 408000*U-D.w j
theorem outer (j) (m : j ∈ D.B) : 2.948 ≤ D.r j := by
  linarith [(radial (by norm_num) (D.pos j) (D.rim j m)).1]
theorem pos (j) (m : j ∈ D.B) : 0 ≤ loss D j :=
  sub_nonneg.mpr (rimWidth (D.pos j) (D.rim j m) (D.cap j m).2)

def bill (i : Fin 6) := ∑ j ∈ A.used D.B i, loss D j

theorem ordinary (i : Fin 6) (cover : ∀ t x, 0 ≤ t → t ≤ 3.948 →
    ∃ j, Hit t (D.r j) (x-φ j))
    (rest : ∀ j, j ∉ D.B → j ∉ S → D.r j ≤ 1 ∧ ¬A.inside i j) :
    4*A.gap i ≤ 5540000*U + 5*bill D A i := by
  have non : ∀ j ∈ A.used D.B i, 0 ≤ loss D j :=
    fun j m => pos D j (A.used_iff.mp m).1
  have nn : 0 ≤ bill D A i := sum_nonneg non
  by_cases narrow : A.gap i ≤ π/4
  · linarith only [up,cycle,narrow,nn]
  let x := (A.left i+A.right i)/2
  have l : A.left i+π/8 ≤ x := by unfold x; unfold Sweep.gap at narrow; linarith
  have u : x ≤ A.right i-π/8 := by unfold x; unfold Sweep.gap at narrow; linarith
  have cap : A.gap i/2 ≤ π := by linarith [(A.length i).2]
  have force (t : ℝ) (lo : 1.948 ≤ t) (hi : t ≤ 2.5)
      (near : ∀ j ∈ A.used D.B i, t ≤ D.r j-1) :
      ∃ j, Hit t (D.r j) (A.gap i/2) := by
    have ht : 0 ≤ t := by linarith
    obtain ⟨j,h⟩ := cover t x ht (by linarith)
    have out : j ∉ D.B := by
      intro m
      obtain ⟨a,b,_⟩ := tight l u (A.bounds i j).1 (A.bounds i j).2
        (outerClose ht (outer D j m) h)
      exact (radial ht (D.pos j) h).2.not_ge (near j (A.used_iff.mpr ⟨m,a,b⟩))
    have m : j ∈ S := by
      by_contra no
      obtain ⟨hr,ne⟩ := rest j out no
      obtain ⟨a,b,_⟩ := tight l u (A.bounds i j).1 (A.bounds i j).2
        (centerClose lo (D.pos j) hr h)
      exact ne ⟨a,b⟩
    refine ⟨j,A.outsideHit (i:=i) ht (D.pos j) h m ?_ ?_ ?_⟩
    all_goals dsimp only [x,Sweep.gap]; unfold Sweep.gap at narrow; linarith [pi_pos]
  by_cases has : (A.used D.B i).Nonempty
  · obtain ⟨j,m,least⟩ := exists_min_image _ D.r has
    have bj := (A.used_iff.mp m).1
    have lo := outer D j bj
    obtain ⟨k,hk⟩ := force (min (D.r j-1) 2.5) (le_min (by linarith) (by norm_num))
      (min_le_right _ _) (fun k mk => (min_le_left _ _).trans (by linarith [least k mk]))
    have p := priceGap lo (D.rim j bj) (D.cap j bj).2 cap (D.pos k) hk
    have b : loss D j ≤ bill D A i := single_le_sum non m
    unfold loss at b
    linarith only [p,b]
  obtain ⟨k,hk⟩ := force 2.5 (by norm_num) le_rfl (fun j m => False.elim (has ⟨j,m⟩))
  linarith only [farGap (D.pos k) hk cap,nn,up]

theorem special (i : Fin 6) (cover : ∀ x, ∃ j, Hit 2 (D.r j) (x-φ j))
    (rest : ∀ j, j ∉ D.B → j ∉ S → D.r j ≤ 1) :
    4*A.gap i ≤ 4*π/3 + 5*bill D A i := by
  have block (d : ℝ) (hd : 0 ≤ d) : ¬ Hit 2 d (π/6) := by
    intro h
    have b := tangent (by norm_num) hd h (le_refl _)
    rw [cos_pi_div_six,div_pow,sq_sqrt (by norm_num)] at b
    norm_num at b
  have h := A.arcCharge D i 2 (π/6) (by linarith [pi_pos]) (by norm_num)
    (outer D) cover (fun j a b y h => by
      linarith [rest j a b,(radial (by norm_num) (D.pos j) h).1]) block
    (fun j => 5/8*loss D j) (fun j m => mul_nonneg (by norm_num) (pos D j m))
    (by
      intro j m x hx hit
      unfold loss
      linarith only [priceTwo (outer D j m) (D.rim j m) (D.cap j m).2 hx hit])
  rw [← mul_sum] at h
  unfold bill
  linarith only [h]

theorem impossible (size : D.B.card = 15) : False := by
  obtain ⟨c,hc⟩ := D.cover 0 0 le_rfl (by norm_num)
  have small : D.r c ≤ 1 := by linarith [(radial le_rfl (D.pos c) hc).2]
  have nc : c ∈ D.Bᶜ := mem_compl.mpr (fun h => by linarith [outer D c h])
  let S := D.Bᶜ.erase c
  have card : S.card = 6 := by
    unfold S
    rw [card_erase_of_mem nc,card_compl,size]
    decide
  obtain ⟨φ,A,cov⟩ := recut D S card
  have rest (j) (a : j ∉ D.B) (b : j ∉ S) : j = c := by
    by_contra h
    exact b (mem_erase.mpr ⟨h,mem_compl.mpr a⟩)
  have ex : ∃ k : Fin 6, ∀ i, A.inside i c → i = k := by
    by_cases h : ∃ i, A.inside i c
    · obtain ⟨k,e⟩ := h
      exact ⟨k,fun i m => A.unique m e⟩
    exact ⟨0,fun i m => False.elim (h ⟨i,m⟩)⟩
  obtain ⟨k,ek⟩ := ex
  have per (i : Fin 6) :
      4*A.gap i ≤ 5540000*U + (if i=k then 4*π/3-5540000*U else 0) + 5*bill D A i := by
    split
    · have h := special D A i (fun x => cov 2 x (by norm_num) (by norm_num))
        (fun j a b => by rw [rest j a b]; exact small)
      linarith
    · rename_i ne
      rw [add_zero]
      exact ordinary D A i cov fun j a b => by
        rw [rest j a b]
        exact ⟨small,fun h => ne (ek i h)⟩
  have h := sum_le_sum (s:=univ) (fun i _ => per i)
  rw [← mul_sum,A.sumGap,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ k),← mul_sum] at h
  have b := A.cost D.B (loss D) (pos D)
  change (∑ i, bill D A i) ≤ _ at b
  have total : ∑ j ∈ D.B, loss D j = 15*(408000*U)-π := by
    unfold loss
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,size,D.total]
    norm_num
  rw [total] at b
  norm_num at h
  linarith only [h,b,cycle,up]
end Fifteen
end
end DiskCover.TwentyTwo.Polar

namespace DiskCover.TwentyTwo.Direct
open Polar
theorem geometric15 : Exclude 15 := by
  intro g z s d w h b
  have small := h.trans_lt candCutStrict
  obtain ⟨D,eq,_⟩ := extractData (R:=3.948) d w small (by norm_num)
    (by unfold cutoff at small; linarith)
  exact Fifteen.impossible D (eq ▸ ((TwentyOne.rimOwners w).2.trans b))
end DiskCover.TwentyTwo.Direct
