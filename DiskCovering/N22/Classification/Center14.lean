import DiskCovering.N22.Classification.Cuts14
import DiskCovering.N22.Classification.Sectors22

namespace DiskCover.TwentyTwo.Polar.Center
open Real Finset
noncomputable section
set_option maxHeartbeats 2500000
variable (D : Data R) {S : Finset Label} {φ : Label → ℝ} (A : Sweep S φ)
def loss (j : Label) := M-D.w j
theorem outer (j) (m : j ∈ D.B) : 2.94863 ≤ D.r j := by
  have h := (radial (by norm_num [R]) (D.pos j) (D.rim j m)).1
  unfold R at h
  linarith
theorem pos (j) (m : j ∈ D.B) : 0 ≤ loss D j :=
  sub_nonneg.mpr (width (D.pos j) (D.rim j m) (D.cap j m).2)

def bill (i : Fin 6) := ∑ j ∈ A.used D.B i, loss D j

theorem wide (i : Fin 6) (j : Label) (m : j ∈ A.used D.B i) (small : D.r j ≤ 3.06)
    (cover : ∀ x, ∃ k, Hit 2.06 (D.r k) (x-φ k))
    (rest : ∀ k, k ∉ D.B → k ∉ S → D.r k ≤ 1.06) :
    3*A.gap i ≤ 3780000*U + 10*bill D A i := by
  let fee (k) := 5/3*loss D k - (if k=j then 177000*U else 0)
  have p (k) (a : k ∈ D.B) (x) (hx : x ≤ π) (h : Hit 2.06 (D.r k) x) :
      x ≤ fee k := by
    have z := lowPrice (outer D k a) (D.rim k a) (D.cap k a).2 hx h
    unfold fee loss
    split <;> linarith only [z,up]
  have nn (k) (a : k ∈ D.B) : 0 ≤ fee k := by
    by_cases e : k=j
    · subst k
      rcases small.eq_or_lt with e|e
      · have x := boundRim (D.rim j a) (by norm_num [R]) (D.pos j) e.le
          (D.cap j a).2 (by have := up; positivity)
          (cosBound 300000 982287252 (by decide +kernel)) (by norm_num [R])
        norm_num only [Int.cast_ofNat] at x
        simp only [fee,loss,M,ite_true]
        linarith only [x,up]
      apply p j a 0 pi_pos.le
      have l := outer D j a
      unfold Hit
      rw [cos_zero]
      nlinarith [mul_pos (show 0 < D.r j-1.06 by linarith) (sub_pos.mpr e)]
    simp only [fee,ite_eq_right e,sub_zero]
    exact mul_nonneg (by norm_num) (pos D k a)
  have stop (d) (hd : 0 ≤ d) : ¬ Hit 2.06 d (807000*U) := by
    intro h
    have g := tangent (by norm_num) hd h (le_refl _)
    have u := cosBound 807000 874220000 (by decide +kernel)
    norm_num at u
    have v : 0 ≤ cos (807000*U) := cos_nonneg_of_mem_Icc
      ⟨by linarith only [cycle,up],by linarith only [cycle,up]⟩
    nlinarith only [g,u,v]
  have h := A.arcCharge D i 2.06 (807000*U) (by linarith only [cycle,up]) (by norm_num)
    (fun k a => by linarith [outer D k a]) cover (fun k a b y h => by
      linarith [rest k a b,(radial (by norm_num) (D.pos k) h).1]) stop fee nn p
  unfold fee at h
  rw [sum_sub_distrib,← mul_sum,sum_ite_eq',ite_eq_left m] at h
  unfold bill
  linarith only [h]

theorem gap (i : Fin 6) (cover : ∀ t x, 0 ≤ t → t ≤ R →
    ∃ j, Hit t (D.r j) (x-φ j))
    (rest : ∀ j, j ∉ D.B → j ∉ S → D.r j ≤ 1.06) :
    3*A.gap i ≤ 3780000*U + 10*bill D A i := by
  have non : ∀ j ∈ A.used D.B i, 0 ≤ loss D j :=
    fun j m => pos D j (A.used_iff.mp m).1
  have nn : 0 ≤ bill D A i := sum_nonneg non
  by_cases narrow : A.gap i ≤ π/4
  · linarith only [up,cycle,narrow,nn]
  let x := (A.left i+A.right i)/2
  have l : A.left i+π/8 ≤ x := by unfold x; unfold Sweep.gap at narrow; linarith
  have u : x ≤ A.right i-π/8 := by unfold x; unfold Sweep.gap at narrow; linarith
  have cap : A.gap i/2 ≤ π := by linarith [(A.length i).2]
  have force (t : ℝ) (lo : 2.06 ≤ t) (hi : t ≤ 3)
      (near : ∀ j ∈ A.used D.B i, t ≤ D.r j-1) :
      ∃ j, Hit t (D.r j) (A.gap i/2) := by
    have ht : 0 ≤ t := by linarith
    obtain ⟨j,hj⟩ := cover t x ht (by unfold R;linarith)
    have out : j ∉ D.B := by
      intro m
      obtain ⟨a,b,_⟩ := tight l u (A.bounds i j).1 (A.bounds i j).2
        (outerClose ht (by linarith [outer D j m]) hj)
      exact (radial ht (D.pos j) hj).2.not_ge (near j (A.used_iff.mpr ⟨m,a,b⟩))
    have m : j ∈ S := by
      by_contra no
      linarith only [rest j out no,(radial ht (D.pos j) hj).1,lo]
    refine ⟨j,A.outsideHit (i:=i) ht (D.pos j) hj m ?_ ?_ ?_⟩
    all_goals dsimp only [x,Sweep.gap]; unfold Sweep.gap at narrow; linarith [pi_pos]
  by_cases has : (A.used D.B i).Nonempty
  · obtain ⟨j,m,least⟩ := exists_min_image _ D.r has
    rcases le_total (D.r j) 3.06 with e|e
    · exact wide D A i j m e (fun x => cover _ x (by norm_num) (by norm_num [R])) rest
    have bj := (A.used_iff.mp m).1
    obtain ⟨k,hk⟩ := force (min (D.r j-1) 3) (le_min (by linarith) (by norm_num))
      (min_le_right _ _) (fun k mk => (min_le_left _ _).trans (by linarith [least k mk]))
    have p := highPrice e (D.rim j bj) (D.cap j bj).2 cap (D.pos k) hk
    have b : loss D j ≤ bill D A i := single_le_sum non m
    unfold loss at b
    linarith only [p,b]
  obtain ⟨k,hk⟩ := force 3 (by norm_num) le_rfl (fun j m => False.elim (has ⟨j,m⟩))
  linarith only [far (D.pos k) hk cap,nn,up]

theorem unique (size : D.B.card = 14) (a b : Label) (ha : D.r a ≤ 1.06)
    (hb : D.r b ≤ 1.06) : a = b := by
  by_contra ne
  have na : a ∈ D.Bᶜ := mem_compl.mpr (fun h => by linarith [outer D a h])
  have nb : b ∈ D.Bᶜ := mem_compl.mpr (fun h => by linarith [outer D b h])
  let S := (D.Bᶜ.erase a).erase b
  have c : S.card = 6 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,nb⟩),card_erase_of_mem na,card_compl,size]
    decide
  obtain ⟨φ,A,cov⟩ := recut D S c
  have rest (j) (p : j ∉ D.B) (q : j ∉ S) : D.r j ≤ 1.06 := by
    by_cases h : j=a
    · rwa [h]
    by_cases k : j=b
    · rwa [k]
    exact (q (mem_erase.mpr ⟨k,mem_erase.mpr ⟨h,mem_compl.mpr p⟩⟩)).elim
  have h := sum_le_sum (s:=univ) (fun i _ => gap D A i cov rest)
  rw [← mul_sum,A.sumGap,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  have y := A.cost D.B (loss D) (pos D)
  change (∑ i, bill D A i) ≤ _ at y
  have t : ∑ j ∈ D.B, loss D j = 14*M-π := by
    unfold loss
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,size,D.total]
    norm_num
  rw [t] at y
  rw [← mul_sum] at h
  push_cast at h
  unfold M at y
  linarith only [h,y,cycle,up]

theorem center (size : D.B.card = 14) :
    ∃ c ∉ D.B, D.r c < 0.94 ∧ ∀ j, j ≠ c → 1.06 < D.r j := by
  obtain ⟨c,hc⟩ := D.cover 0 0 le_rfl (by norm_num [R])
  have small : D.r c ≤ 1.06 := by linarith [(radial le_rfl (D.pos c) hc).2]
  have rest (j) (ne : j ≠ c) : 1.06 < D.r j := lt_of_not_ge fun h => ne (unique D size j c h small)
  refine ⟨c,fun m => by linarith [outer D c m],?_,rest⟩
  obtain ⟨j,h⟩ := D.cover 0.06 (π+D.φ c) (by norm_num) (by norm_num [R])
  have eq := unique D size j c (by linarith [(radial (by norm_num) (D.pos j) h).2]) small
  subst j
  unfold Hit at h
  rw [add_sub_cancel_right,cos_pi] at h
  nlinarith

open Plantri in
theorem isolated {g : Mesh 22} {z : Layout 22} {s : ℝ} (d : Disk g)
    (w : Witness g z s) (lt : s < cutoff) (b : g.b.card = 14) :
    ∃ D : Data R, D.B = g.b.image Prod.fst ∧
      (∀ i, D.r i*cos (D.φ i) = R*(z i).1 ∧ D.r i*sin (D.φ i) = R*(z i).2) ∧
      ∃ c ∉ D.B, D.r c < 0.94 ∧ (∀ j, j ≠ c → 1.06 < D.r j) ∧
        ∀ j ∈ D.B, ¬edge g c j := by
  have t : R^2*s < 1 := by unfold cutoff at lt; unfold R; linarith
  obtain ⟨E,eq,q⟩ := extractData d w lt (by norm_num [R] : 1 < R) t
  have size : E.B.card = 14 := by rw [eq,(TwentyOne.rimOwners w).2,b]
  obtain ⟨c,n,p,r⟩ := center E size
  refine ⟨E,eq,q,c,n,p,r,?_⟩
  intro j m e
  have k := edge_distance w e
  have u := mul_le_mul_of_nonneg_left k (sq_nonneg R)
  have v : (R*(z c).1-R*(z j).1)^2 + (R*(z c).2-R*(z j).2)^2 < 4 := by
    unfold DiskCover.d at u
    linarith only [u,t]
  rw [← (q c).1,← (q c).2,← (q j).1,← (q j).2] at v
  have o := outer E j m
  have y : 4 ≤ (E.r j-E.r c)^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left (cos_le_one (E.φ c-E.φ j)) (mul_nonneg (E.pos c) (E.pos j))
  rw [cos_sub] at h
  linarith only [h,y,v,congrArg (E.r c^2 * ·) (cos_sq_add_sin_sq (E.φ c)),
    congrArg (E.r j^2 * ·) (cos_sq_add_sin_sq (E.φ j))]
end
end DiskCover.TwentyTwo.Polar.Center
