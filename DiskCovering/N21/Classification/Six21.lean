import DiskCovering.N21.Classification.Blocks
import DiskCovering.N21.Classification.Hops21
namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Finset Real

theorem six_obstruction {c : Layout 6} {s : ℝ} (cov : Covers c s) :
    (5542/10000:ℝ)^2 ≤ s := by
  by_contra! small
  have lt : s < (5/9:ℝ)^2 := by linarith
  obtain ⟨g,z,ok,_,w⟩ := same_radius cov (by linarith)
  have chord : 4*(5/9:ℝ)^2 ≤ 2 - 2*cos (3*π/8) := by
    rw [show 3*π/8 = π/2-π/8 by ring, cos_pi_div_two_sub,sin_pi_div_eight]
    have a : (14142:ℝ)/10000 ≤ √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
    have b : √(2:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sq_sqrt (sub_nonneg.mpr b)]
  have h := rim_required (m:=5) (by positivity) (by norm_num; linarith [pi_pos]) chord
    (show FeasibleBelow ((5/9:ℝ)^2) g from ⟨z,s,lt,w⟩)
  obtain ⟨owners,eq⟩ := rimOwners w
  have full : g.b.image Prod.fst = univ := eq_univ_of_card _ (by
    rw [eq,Fintype.card_fin]
    have k := card_le_univ (g.b.image Prod.fst)
    rw [eq,Fintype.card_fin] at k
    omega)
  have cover := witness_covers ok w
  obtain ⟨i,u⟩ := cover (0,0) (by simp [D,sq])
  obtain ⟨p,hp,k⟩ := owners.2 i (by rw [full]; exact mem_univ i)
  obtain ⟨a,y,lo,hi,v⟩ := Probe.aligned cover small u hp k
  exact Probe.eliminate a y lo hi v

theorem seven_needed {n : ℕ} {c : Layout n} {s : ℝ} (cov : Covers c s)
    (lt : s < (5542/10000:ℝ)^2) : 7 ≤ n := by
  have h := six_needed cov (by linarith)
  by_contra! no
  obtain rfl : n = 6 := by omega
  exact lt.not_ge (six_obstruction cov)

theorem rim_range {n : ℕ} {c : Layout n} {s : ℝ} {B : Finset (Fin n)}
    (cov : Covers c s) (hb : Outer c s B) (lt : s < limit) :
    12 ≤ B.card ∧ B.card + 7 ≤ n := by
  unfold limit at lt
  obtain ⟨z,hz⟩ := central cov hb (a:=474308/1000000) (by norm_num) (by norm_num) (by linarith)
  have k := seven_needed hz (by rw [div_lt_iff₀ (by norm_num : (0:ℝ) < (474308/1000000)^2)]; linarith)
  exact ⟨(bounds cov hb lt).1,by omega⟩

noncomputable def remaining := (Icc 12 14).biUnion (fun l => layer 21 l 9)

private theorem member14 (l : ℕ) (h : Mesh 21) (a : 12 ≤ l) (b : l ≤ 14) (m : h ∈ layer 21 l 9) :
    h ∈ remaining := by
  unfold remaining
  rw [Finset.mem_biUnion]
  exact ⟨l,mem_Icc.mpr ⟨a,b⟩,m⟩

attribute [local irreducible] remaining FixedRim.layer

theorem preserved {t : ℝ} (le : t ≤ limit) : ImprovementPreserved remaining t := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [limit])))
  obtain ⟨hb,e⟩ := rimOwners w
  have b := rim_range (witness_covers d w) hb (lt.trans_le le)
  rw [e] at b
  obtain ⟨h,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le le,w⟩ span (by omega) (by omega)
  have a : h ∈ remaining := by
    apply TwentyOne.member14 g.b.card h b.1 _ m
    omega
  have f : FeasibleBelow t h := eq.dominates.below ⟨z,s,lt,w⟩
  exact Exists.intro h (And.intro a f)

#print axioms six_obstruction
#print axioms rim_range
#print axioms preserved
end DiskCover.TwentyOne
