import DiskCovering.N21.Classification.Capacity
import DiskCovering.Certificates.WitnessCover
import DiskCovering.Reduction.Improvement

namespace DiskCover.TwentyOne
open Finset Real Plantri
variable {n : ℕ} {c : Layout n} {s : ℝ} {B : Finset (Fin n)}

theorem central (cov : Covers c s) (hb : Outer c s B)
    {a : ℝ} (ha : 0 < a) (le : a ≤ 1) (gap : 4*s < (1-a)^2) :
    ∃ z : Layout (n - B.card), Covers z (s/a^2) := by
  classical
  have size : Fintype.card ↥(Bᶜ : Finset (Fin n)) = n - B.card := by simp
  let e := Fintype.equivFinOfCardEq size
  refine ⟨fun i => ((c (e.symm i)).1/a,(c (e.symm i)).2/a), ?_⟩
  intro p hp
  change sq p ≤ 1 at hp
  let x : P := (a*p.1,a*p.2)
  have hx : sq x ≤ a^2 := by
    unfold sq x
    unfold sq at hp
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg a)]
  obtain ⟨i,hi⟩ := cov x (show sq x ≤ 1 by nlinarith)
  have outside : i ∉ B := by
    intro h
    obtain ⟨y,hy,hit⟩ := hb.2 i h
    have near := (diameter hit hi).trans_lt gap
    have bad := mul_lt_mul_of_pos_left near ha
    unfold d at bad
    unfold sq at hx hy
    linarith only [bad,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr le),
      congrArg (fun t => (a-a^2)*t) hy, sq_nonneg (a*y.1-x.1),sq_nonneg (a*y.2-x.2)]
  let j : ↥(Bᶜ : Finset (Fin n)) := ⟨i, mem_compl.mpr outside⟩
  refine ⟨e j, ?_⟩
  simp only [Equiv.symm_apply_apply,j,d]
  unfold d x at hi
  field_simp
  linarith only [hi]

theorem six_needed (cov : Covers c s) (lt : s < (5/9:ℝ)^2) : 6 ≤ n := by
  obtain ⟨g,z,_,_,w⟩ := same_radius cov (by linarith)
  have chord : 4*(5/9:ℝ)^2 ≤ 2 - 2*cos (3*π/8) := by
    rw [show 3*π/8 = π/2-π/8 by ring, cos_pi_div_two_sub,sin_pi_div_eight]
    have a : (14142:ℝ)/10000 ≤ √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
    have b : √(2:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sq_sqrt (sub_nonneg.mpr b)]
  have h := rim_required (m:=5) (by positivity) (by norm_num; linarith [pi_pos]) chord
    (show FeasibleBelow ((5/9:ℝ)^2) g from ⟨z,s,lt,w⟩)
  obtain ⟨l,_,u,θ,_,_,inj,edges,_⟩ := w.1
  have hl : g.b.card ≤ l := by
    have sub : g.b ⊆ (range l).image (fun i => (u i,u (i+1))) := by
      intro x m
      obtain ⟨i,hi,rfl⟩ := (edges x).mp m
      exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (card_range l).le)
  have un := Fintype.card_le_of_injective (fun i : Fin l => u i)
    (fun i j e => Fin.ext (inj i i.isLt j j.isLt e))
  simp only [Fintype.card_fin] at un
  omega

set_option maxHeartbeats 16000000
def probes : Data 23
  | 0 => (100000000,0,100000000)
  | 1 => (96293605,26986668,100003693)
  | 2 => (85438437,51958084,99996845)
  | 3 => (68253328,73082496,99997840)
  | 4 => (46001520,88789248,99998352)
  | 5 => (20342328,97908854,99999770)
  | 6 => (-6812588,99768816,100001140)
  | 7 => (-33490611,94232780,100007189)
  | 8 => (-57667440,81704558,100005842)
  | 9 => (-77577128,63115254,100008730)
  | 10 => (-91722456,39849370,100004906)
  | 11 => (-99075405,13608628,100005653)
  | 12 => (-99075405,-13608628,100005653)
  | 13 => (-91722456,-39849370,100004906)
  | 14 => (-77577128,-63115254,100008730)
  | 15 => (-57667440,-81704558,100005842)
  | 16 => (-33490611,-94232780,100007189)
  | 17 => (-6812588,-99768816,100001140)
  | 18 => (20342328,-97908854,99999770)
  | 19 => (46001520,-88789248,99998352)
  | 20 => (68253328,-73082496,99997840)
  | 21 => (85438437,-51958084,99996845)
  | _ => (96293605,-26986668,100003693)

theorem valid : Valid probes 692 := by decide +kernel

theorem bounds (cov : Covers c s) (hb : Outer c s B) (lt : s < (131423/500000:ℝ)^2) :
    12 ≤ B.card ∧ B.card + 6 ≤ n := by
  have h := capacity valid (by decide) cov (by norm_num; linarith) (by linarith) hb
  obtain ⟨z,hz⟩ := central cov hb (a:=474308/1000000) (by norm_num) (by norm_num) (by linarith)
  have k := six_needed hz (by rw [div_lt_iff₀ (by norm_num : (0:ℝ) < (474308/1000000)^2)]; linarith)
  omega

#print axioms central
#print axioms bounds
end DiskCover.TwentyOne
