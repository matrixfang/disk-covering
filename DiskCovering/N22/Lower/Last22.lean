import DiskCovering.N22.Lower.Impossible22
import DiskCovering.N22.Classification.After14_22

namespace DiskCover.TwentyTwo
open Plantri Plantri.FixedRim Stress Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000

theorem terminal22 : Terminal22 := by
  intro z r u θ L lt seq ar lap eq hit
  simp only [Tree14.terminal,Option.some.injEq] at eq
  subst L
  have align (i : ℕ) (hi : i < 14) : u i = ⟨i,by omega⟩ := Fin.ext (seq i hi)
  have endpoints (i : ℕ) (hi : i < 14) :
      dist2 (z ⟨i,by omega⟩) (Plantri.pt (θ i)) < candidate^2 ∧
      dist2 (z ⟨i,by omega⟩) (Plantri.pt (θ (i+1))) < candidate^2 := by
    rw [← align i hi,dist2_comm,dist2_comm _ (Plantri.pt (θ (i+1)))]
    obtain ⟨h,g⟩ := ar i hi
    exact ⟨(g _ ⟨le_rfl,h⟩).trans_lt lt,(g _ ⟨h,le_rfl⟩).trans_lt lt⟩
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
  have strict : Strict y := by
    constructor
    · exact lt_of_le_of_lt d0a lt
    · exact lt_of_le_of_lt d0b lt
    · exact lt_of_le_of_lt d0c lt
    · exact lt_of_le_of_lt d1a lt
    · exact lt_of_le_of_lt d1b lt
    · exact lt_of_le_of_lt d1c lt
    · exact lt_of_le_of_lt d2a lt
    · exact lt_of_le_of_lt d2b lt
    · exact lt_of_le_of_lt d2c lt
    · exact lt_of_le_of_lt d3a lt
    · exact lt_of_le_of_lt d3b lt
    · exact lt_of_le_of_lt d3c lt
    · exact lt_of_le_of_lt d4a lt
    · exact lt_of_le_of_lt d4b lt
    · exact lt_of_le_of_lt d4c lt
    · exact lt_of_le_of_lt d5a lt
    · exact lt_of_le_of_lt d5b lt
    · exact lt_of_le_of_lt d5c lt
    · exact lt_of_le_of_lt d6a lt
    · exact lt_of_le_of_lt d6b lt
    · exact lt_of_le_of_lt d6c lt
    · exact lt_of_le_of_lt d7a lt
    · exact lt_of_le_of_lt d7b lt
    · exact lt_of_le_of_lt d7c lt
    · exact lt_of_le_of_lt d8a lt
    · exact lt_of_le_of_lt d8b lt
    · exact lt_of_le_of_lt d8c lt
    · exact lt_of_le_of_lt d9a lt
    · exact lt_of_le_of_lt d9b lt
    · exact lt_of_le_of_lt d9c lt
    · exact lt_of_le_of_lt d10a lt
    · exact lt_of_le_of_lt d10b lt
    · exact lt_of_le_of_lt d10c lt
    · exact lt_of_le_of_lt d11a lt
    · exact lt_of_le_of_lt d11b lt
    · exact lt_of_le_of_lt d11c lt
    · exact lt_of_le_of_lt d12a lt
    · exact lt_of_le_of_lt d12b lt
    · exact lt_of_le_of_lt d12c lt
    · exact lt_of_le_of_lt d13b lt
    · exact lt_of_le_of_lt d13a lt
    · exact lt_of_le_of_lt d13c lt
    · exact lt_of_le_of_lt d14a lt
    · exact lt_of_le_of_lt d14b lt
    · exact lt_of_le_of_lt d14c lt
    · exact lt_of_le_of_lt d15a lt
    · exact lt_of_le_of_lt d15c lt
    · exact lt_of_le_of_lt d15b lt
    · exact lt_of_le_of_lt d16a lt
    · exact lt_of_le_of_lt d16c lt
    · exact lt_of_le_of_lt d16b lt
    · exact lt_of_le_of_lt d17a lt
    · exact lt_of_le_of_lt d17c lt
    · exact lt_of_le_of_lt d17b lt
    · exact lt_of_le_of_lt d18a lt
    · exact lt_of_le_of_lt d18c lt
    · exact lt_of_le_of_lt d18b lt
    · exact lt_of_le_of_lt d19a lt
    · exact lt_of_le_of_lt d19c lt
    · exact lt_of_le_of_lt d19b lt
    · exact lt_of_le_of_lt d20a lt
    · exact lt_of_le_of_lt d20c lt
    · exact lt_of_le_of_lt d20b lt
    · exact lt_of_le_of_lt d21a lt
    · exact lt_of_le_of_lt d21b lt
    · exact lt_of_le_of_lt d21c lt
    · exact lt_of_le_of_lt d22a lt
    · exact lt_of_le_of_lt d22b lt
    · exact lt_of_le_of_lt d22c lt
    · exact lt_of_le_of_lt d23a lt
    · exact lt_of_le_of_lt d23b lt
    · exact lt_of_le_of_lt d23c lt
    · exact lt_of_le_of_lt d24a lt
    · exact lt_of_le_of_lt d24b lt
    · exact lt_of_le_of_lt d24c lt
    · exact lt_of_le_of_lt d25a lt
    · exact lt_of_le_of_lt d25c lt
    · exact lt_of_le_of_lt d25b lt
    · exact lt_of_le_of_lt d26c lt
    · exact lt_of_le_of_lt d26a lt
    · exact lt_of_le_of_lt d26b lt
    · exact lt_of_le_of_lt d27c lt
    · exact lt_of_le_of_lt d27a lt
    · exact lt_of_le_of_lt d27b lt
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
  apply impossible (θ 0) (fun i => θ i-phase (θ 0) i) (window (lt.trans_le candidateCut) ar lap)
    (by norm_num [phase]) y strict
  intro i hi
  have hy : y (50+i) = Plantri.pt (θ i) := by interval_cases i <;> rfl
  simp only [delta,hy,anchor _ i hi,Plantri.pt,motion,add_sub_cancel]

theorem ban14 : Ban22 14 (candidate^2) := by
  intro g d size feas
  obtain ⟨z,r,u,θ,L,lt,seq,ar,lap,e,m⟩ := topology14 d size feas
  exact terminal22 z r u θ L lt seq ar lap e m
end DiskCover.TwentyTwo
