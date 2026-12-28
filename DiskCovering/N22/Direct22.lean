import DiskCovering.N22.Lower.Rigid22
import DiskCovering.N22.Upper.Exact22
import DiskCovering.Reduction.Dualization

namespace DiskCover.TwentyTwo.Direct
open Plantri Plantri.FixedRim Stress Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000

theorem candBound : 0.2532514598350923 < candidate ∧ candidate < 0.2532514598350924 := by
  have c : Disk8.Wheel.a = 2*(2*cos (π/7)^2-1) := by
    unfold Disk8.Wheel.a Disk8.Wheel.tau Disk8.Wheel.h
    rw [cos_two_mul]
  let A := Disk8.Wheel.a
  let N := 5+6*A+2*A^2
  have lo : 1.246979603717467 ≤ A := Stress.aRange.1
  have hi : A ≤ 1.24697960371746707 := by
    by_contra! g
    let x : ℝ := 1.24697960371746707
    have eq : A^3+A^2-2*A-1 = 0 := Disk8.Wheel.cubic
    have m : 0 < A^2+(x+1)*A+x^2+x-2 := by unfold x; nlinarith [sq_nonneg A]
    have k := mul_pos (sub_pos.mpr g) m
    unfold x at k
    linarith only [eq,k]
  have pos : 0 < N := by unfold N; nlinarith [sq_nonneg A]
  have formula : candidate = 1 / √N := by
    unfold candidate N A
    rw [c]
    ring_nf
  rw [formula,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  have a : 0.2532514598350923^2*N < 1 := by
    unfold N
    linarith only [hi,pow_le_pow_left₀ (show 0 ≤ A by linarith) hi 2]
  have b : 1 < 0.2532514598350924^2*N := by
    unfold N A
    linarith only [Stress.aRange.1,Stress.a2Range.1]
  rw [← sq_sqrt pos.le,← mul_pow] at a b
  constructor <;> nlinarith [sqrt_nonneg N]

theorem candCutStrict : candidate^2 < cutoff := by
  have b : 0.2532514598350924^2 < cutoff := by norm_num [cutoff]
  have a : candidate^2 ≤ 0.2532514598350924^2 := by
    exact pow_le_pow_left₀ exactMem.1 candBound.2.le 2
  exact a.trans_lt b

def pattern : List (Face 22) := [(0, 1, 14),
  (1, 2, 14),
  (2, 3, 15),
  (3, 4, 15),
  (4, 5, 16),
  (5, 6, 16),
  (6, 7, 17),
  (7, 8, 17),
  (8, 9, 18),
  (9, 10, 18),
  (10, 11, 19),
  (11, 12, 19),
  (12, 13, 20),
  (13, 0, 20),
  (0, 14, 20),
  (12, 20, 19),
  (10, 19, 18),
  (8, 18, 17),
  (6, 17, 16),
  (4, 16, 15),
  (2, 15, 14),
  (14, 15, 21),
  (15, 16, 21),
  (16, 17, 21),
  (17, 18, 21),
  (14, 21, 20),
  (20, 21, 19),
  (19, 21, 18)]

def Matches (z : Layout 22) (r : ℝ) (u : ℕ → Fin 22) (θ : ℕ → ℝ) : Prop :=
  (∀ i < 14, (u i).val = i) ∧ Arcs z r 14 u θ ∧ θ 14 = θ 0 + 2*π ∧
  ∀ x ∈ pattern, meet z r x

theorem terminal {z : Layout 22} {r : ℝ} {u : ℕ → Fin 22} {θ : ℕ → ℝ}
    (le : r ≤ candidate^2) (matchZ : Matches z r u θ) :
    r = candidate^2 ∧ ∀ i : Fin 22, z i = frame (θ 0) (28+i.val) := by
  obtain ⟨seq,ar,lap,hit⟩ := matchZ
  have align (i : ℕ) (hi : i < 14) : u i = ⟨i,by omega⟩ := Fin.ext (seq i hi)
  have endpoints (i : ℕ) (hi : i < 14) :
      dist2 (z ⟨i,by omega⟩) (Plantri.pt (θ i)) ≤ candidate^2 ∧
      dist2 (z ⟨i,by omega⟩) (Plantri.pt (θ (i+1))) ≤ candidate^2 := by
    rw [← align i hi,dist2_comm,dist2_comm _ (Plantri.pt (θ (i+1)))]
    obtain ⟨h,g⟩ := ar i hi
    exact ⟨(g _ ⟨le_rfl,h⟩).trans le,(g _ ⟨h,le_rfl⟩).trans le⟩
  have seam : Plantri.pt (θ 14) = Plantri.pt (θ 0) := by rw [lap]; simp [Plantri.pt]
  have final := (endpoints 13 (by decide)).2
  rw [show 13+1 = (14:ℕ) by rfl,seam] at final
  obtain ⟨v0,_,d0a,d0b,d0c⟩ := hit (0, 1, 14) (by decide +kernel)
  obtain ⟨v1,_,d1a,d1b,d1c⟩ := hit (1, 2, 14) (by decide +kernel)
  obtain ⟨v2,_,d2a,d2b,d2c⟩ := hit (2, 3, 15) (by decide +kernel)
  obtain ⟨v3,_,d3a,d3b,d3c⟩ := hit (3, 4, 15) (by decide +kernel)
  obtain ⟨v4,_,d4a,d4b,d4c⟩ := hit (4, 5, 16) (by decide +kernel)
  obtain ⟨v5,_,d5a,d5b,d5c⟩ := hit (5, 6, 16) (by decide +kernel)
  obtain ⟨v6,_,d6a,d6b,d6c⟩ := hit (6, 7, 17) (by decide +kernel)
  obtain ⟨v7,_,d7a,d7b,d7c⟩ := hit (7, 8, 17) (by decide +kernel)
  obtain ⟨v8,_,d8a,d8b,d8c⟩ := hit (8, 9, 18) (by decide +kernel)
  obtain ⟨v9,_,d9a,d9b,d9c⟩ := hit (9, 10, 18) (by decide +kernel)
  obtain ⟨v10,_,d10a,d10b,d10c⟩ := hit (10, 11, 19) (by decide +kernel)
  obtain ⟨v11,_,d11a,d11b,d11c⟩ := hit (11, 12, 19) (by decide +kernel)
  obtain ⟨v12,_,d12a,d12b,d12c⟩ := hit (12, 13, 20) (by decide +kernel)
  obtain ⟨v13,_,d13a,d13b,d13c⟩ := hit (13, 0, 20) (by decide +kernel)
  obtain ⟨v14,_,d14a,d14b,d14c⟩ := hit (0, 14, 20) (by decide +kernel)
  obtain ⟨v15,_,d15a,d15b,d15c⟩ := hit (12, 20, 19) (by decide +kernel)
  obtain ⟨v16,_,d16a,d16b,d16c⟩ := hit (10, 19, 18) (by decide +kernel)
  obtain ⟨v17,_,d17a,d17b,d17c⟩ := hit (8, 18, 17) (by decide +kernel)
  obtain ⟨v18,_,d18a,d18b,d18c⟩ := hit (6, 17, 16) (by decide +kernel)
  obtain ⟨v19,_,d19a,d19b,d19c⟩ := hit (4, 16, 15) (by decide +kernel)
  obtain ⟨v20,_,d20a,d20b,d20c⟩ := hit (2, 15, 14) (by decide +kernel)
  obtain ⟨v21,_,d21a,d21b,d21c⟩ := hit (14, 15, 21) (by decide +kernel)
  obtain ⟨v22,_,d22a,d22b,d22c⟩ := hit (15, 16, 21) (by decide +kernel)
  obtain ⟨v23,_,d23a,d23b,d23c⟩ := hit (16, 17, 21) (by decide +kernel)
  obtain ⟨v24,_,d24a,d24b,d24c⟩ := hit (17, 18, 21) (by decide +kernel)
  obtain ⟨v25,_,d25a,d25b,d25c⟩ := hit (14, 21, 20) (by decide +kernel)
  obtain ⟨v26,_,d26a,d26b,d26c⟩ := hit (20, 21, 19) (by decide +kernel)
  obtain ⟨v27,_,d27a,d27b,d27c⟩ := hit (19, 21, 18) (by decide +kernel)
  let y : Points := fun i => match i with
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => v3
    | 4 => v4
    | 5 => v5
    | 6 => v6
    | 7 => v7
    | 8 => v8
    | 9 => v9
    | 10 => v10
    | 11 => v11
    | 12 => v12
    | 13 => v13
    | 14 => v14
    | 15 => v15
    | 16 => v16
    | 17 => v17
    | 18 => v18
    | 19 => v19
    | 20 => v20
    | 21 => v21
    | 22 => v22
    | 23 => v23
    | 24 => v24
    | 25 => v25
    | 26 => v26
    | 27 => v27
    | 28 => z 0
    | 29 => z 1
    | 30 => z 2
    | 31 => z 3
    | 32 => z 4
    | 33 => z 5
    | 34 => z 6
    | 35 => z 7
    | 36 => z 8
    | 37 => z 9
    | 38 => z 10
    | 39 => z 11
    | 40 => z 12
    | 41 => z 13
    | 42 => z 14
    | 43 => z 15
    | 44 => z 16
    | 45 => z 17
    | 46 => z 18
    | 47 => z 19
    | 48 => z 20
    | 49 => z 21
    | 50 => Plantri.pt (θ 0)
    | 51 => Plantri.pt (θ 1)
    | 52 => Plantri.pt (θ 2)
    | 53 => Plantri.pt (θ 3)
    | 54 => Plantri.pt (θ 4)
    | 55 => Plantri.pt (θ 5)
    | 56 => Plantri.pt (θ 6)
    | 57 => Plantri.pt (θ 7)
    | 58 => Plantri.pt (θ 8)
    | 59 => Plantri.pt (θ 9)
    | 60 => Plantri.pt (θ 10)
    | 61 => Plantri.pt (θ 11)
    | 62 => Plantri.pt (θ 12)
    | 63 => Plantri.pt (θ 13)
    | _ => (0,0)
  have short : Short y := by
    constructor
    · exact le_trans d0a le
    · exact le_trans d0b le
    · exact le_trans d0c le
    · exact le_trans d1a le
    · exact le_trans d1b le
    · exact le_trans d1c le
    · exact le_trans d2a le
    · exact le_trans d2b le
    · exact le_trans d2c le
    · exact le_trans d3a le
    · exact le_trans d3b le
    · exact le_trans d3c le
    · exact le_trans d4a le
    · exact le_trans d4b le
    · exact le_trans d4c le
    · exact le_trans d5a le
    · exact le_trans d5b le
    · exact le_trans d5c le
    · exact le_trans d6a le
    · exact le_trans d6b le
    · exact le_trans d6c le
    · exact le_trans d7a le
    · exact le_trans d7b le
    · exact le_trans d7c le
    · exact le_trans d8a le
    · exact le_trans d8b le
    · exact le_trans d8c le
    · exact le_trans d9a le
    · exact le_trans d9b le
    · exact le_trans d9c le
    · exact le_trans d10a le
    · exact le_trans d10b le
    · exact le_trans d10c le
    · exact le_trans d11a le
    · exact le_trans d11b le
    · exact le_trans d11c le
    · exact le_trans d12a le
    · exact le_trans d12b le
    · exact le_trans d12c le
    · exact le_trans d13b le
    · exact le_trans d13a le
    · exact le_trans d13c le
    · exact le_trans d14a le
    · exact le_trans d14b le
    · exact le_trans d14c le
    · exact le_trans d15a le
    · exact le_trans d15c le
    · exact le_trans d15b le
    · exact le_trans d16a le
    · exact le_trans d16c le
    · exact le_trans d16b le
    · exact le_trans d17a le
    · exact le_trans d17c le
    · exact le_trans d17b le
    · exact le_trans d18a le
    · exact le_trans d18c le
    · exact le_trans d18b le
    · exact le_trans d19a le
    · exact le_trans d19c le
    · exact le_trans d19b le
    · exact le_trans d20a le
    · exact le_trans d20c le
    · exact le_trans d20b le
    · exact le_trans d21a le
    · exact le_trans d21b le
    · exact le_trans d21c le
    · exact le_trans d22a le
    · exact le_trans d22b le
    · exact le_trans d22c le
    · exact le_trans d23a le
    · exact le_trans d23b le
    · exact le_trans d23c le
    · exact le_trans d24a le
    · exact le_trans d24b le
    · exact le_trans d24c le
    · exact le_trans d25a le
    · exact le_trans d25c le
    · exact le_trans d25b le
    · exact le_trans d26c le
    · exact le_trans d26a le
    · exact le_trans d26b le
    · exact le_trans d27c le
    · exact le_trans d27a le
    · exact le_trans d27b le
    · exact (endpoints 0 (by decide)).1
    · exact (endpoints 0 (by decide)).2
    · exact (endpoints 1 (by decide)).1
    · exact (endpoints 1 (by decide)).2
    · exact (endpoints 2 (by decide)).1
    · exact (endpoints 2 (by decide)).2
    · exact (endpoints 3 (by decide)).1
    · exact (endpoints 3 (by decide)).2
    · exact (endpoints 4 (by decide)).1
    · exact (endpoints 4 (by decide)).2
    · exact (endpoints 5 (by decide)).1
    · exact (endpoints 5 (by decide)).2
    · exact (endpoints 6 (by decide)).1
    · exact (endpoints 6 (by decide)).2
    · exact (endpoints 7 (by decide)).1
    · exact (endpoints 7 (by decide)).2
    · exact (endpoints 8 (by decide)).1
    · exact (endpoints 8 (by decide)).2
    · exact (endpoints 9 (by decide)).1
    · exact (endpoints 9 (by decide)).2
    · exact (endpoints 10 (by decide)).1
    · exact (endpoints 10 (by decide)).2
    · exact (endpoints 11 (by decide)).1
    · exact (endpoints 11 (by decide)).2
    · exact (endpoints 12 (by decide)).1
    · exact (endpoints 12 (by decide)).2
    · exact final
    · exact (endpoints 13 (by decide)).1
  have hd : ∀ i < 14, delta y (frame (θ 0)) (50+i) =
      motion (phase (θ 0) i) (θ i-phase (θ 0) i) := by
    intro i hi
    have hy : y (50+i) = Plantri.pt (θ i) := by interval_cases i <;> rfl
    simp only [delta,hy,anchor _ i hi,Plantri.pt,motion,add_sub_cancel]
  have eq := rigid (θ 0) (fun i => θ i-phase (θ 0) i) (window (le.trans_lt candCutStrict) ar lap)
    (by norm_num [phase]) y short hd
  constructor
  · have d : dist2 (y 0) (y 28) ≤ r := d0a
    rw [eq 0 (by decide),eq 28 (by decide),unit0_28] at d
    exact le_antisymm le d
  · intro i
    have h := eq (28+i.val) (by omega)
    exact (show z i = y (28+i.val) from by fin_cases i <;> rfl).trans h

def Exclude (b : ℕ) : Prop :=
  ∀ {g : Mesh 22} {c : Layout 22} {s : ℝ}, Disk g → Witness g c s →
    s ≤ candidate^2 → g.b.card = b → False

def Recognize14 : Prop :=
  ∀ {g : Mesh 22} {c : Layout 22} {s : ℝ}, Disk g → Witness g c s →
    s ≤ candidate^2 → g.b.card = 14 →
    ∃ (σ : Equiv.Perm (Fin 22)), ∃ u θ, Matches (c ∘ σ) s u θ

theorem fromTopology (no13 : Exclude 13) (ring14 : Recognize14) (no15 : Exclude 15)
    {c : Layout 22} {s : ℝ} (cov : Covers c s) (le : s ≤ candidate^2) :
    s = candidate^2 ∧ ∃ (σ : Equiv.Perm (Fin 22)) (t : ℝ),
      ∀ i, c (σ i) = frame t (28+i.val) := by
  have small := le.trans_lt candCutStrict
  obtain ⟨v,ne,cells,one,sub⟩ := prepare cov (small.trans (by norm_num [cutoff]))
  obtain ⟨g,du⟩ := dualization 22 c v ne cells one
  have w := extract sub du
  obtain ⟨lo,hi⟩ := range22 du.2.1 w small
  have b14 : g.b.card = 14 := by
    have n13 : g.b.card ≠ 13 := no13 du.2.1 w le
    have n15 : g.b.card ≠ 15 := no15 du.2.1 w le
    omega
  obtain ⟨σ,u,θ,m⟩ := ring14 du.2.1 w le b14
  obtain ⟨e,f⟩ := terminal le m
  exact ⟨e,σ,θ 0,f⟩

end DiskCover.TwentyTwo.Direct
