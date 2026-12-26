import DiskCovering.N21.Exact.Coords21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {x : Z}

theorem along0 (h : Root x) : d (1, 0) (Plantri.pt (0*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 0 (10000000) (by decide) (by decide +kernel)
  have s := near_sin 0 (0) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (by norm_num : |(1:ℝ) - (10000000)/10000000| ≤ 2/10000000) c
  have v := near_sq (by norm_num : |(0:ℝ) - (0)/10000000| ≤ 2/10000000) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along1 (h : Root x) : d (x 40, x 41) (Plantri.pt (775537*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 775537 (8836077) (by decide) (by decide +kernel)
  have s := near_sin 775537 (4682280) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound40 h) c
  have v := near_sq (bound41 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along2 (h : Root x) : d (x 42, x 43) (Plantri.pt (1582266*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 1582266 (5452013) (by decide) (by decide +kernel)
  have s := near_sin 1582266 (8383051) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound42 h) c
  have v := near_sq (bound43 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along3 (h : Root x) : d (x 44, x 45) (Plantri.pt (2322115*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 2322115 (1115359) (by decide) (by decide +kernel)
  have s := near_sin 2322115 (9937604) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound44 h) c
  have v := near_sq (bound45 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along4 (h : Root x) : d (x 46, x 47) (Plantri.pt (3146349*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 3146349 (-3950415) (by decide) (by decide +kernel)
  have s := near_sin 3146349 (9186633) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound46 h) c
  have v := near_sq (bound47 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along5 (h : Root x) : d (x 48, x 49) (Plantri.pt (3823668*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 3823668 (-7390676) (by decide) (by decide +kernel)
  have s := near_sin 3823668 (6736313) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound48 h) c
  have v := near_sq (bound49 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along6 (h : Root x) : d (x 50, x 51) (Plantri.pt (4659170*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 4659170 (-9771574) (by decide) (by decide +kernel)
  have s := near_sin 4659170 (2125167) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound50 h) c
  have v := near_sq (bound51 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along7 (h : Root x) : d (x 52, x 53) (Plantri.pt (5340830*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 5340830 (-9771574) (by decide) (by decide +kernel)
  have s := near_sin 5340830 (-2125167) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound52 h) c
  have v := near_sq (bound53 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along8 (h : Root x) : d (x 62, x 63) (Plantri.pt (6176332*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 6176332 (-7390676) (by decide) (by decide +kernel)
  have s := near_sin 6176332 (-6736313) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound62 h) c
  have v := near_sq (bound63 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along9 (h : Root x) : d (x 56, x 57) (Plantri.pt (6853651*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 6853651 (-3950415) (by decide) (by decide +kernel)
  have s := near_sin 6853651 (-9186633) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound56 h) c
  have v := near_sq (bound57 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along10 (h : Root x) : d (x 54, x 55) (Plantri.pt (7677885*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 7677885 (1115359) (by decide) (by decide +kernel)
  have s := near_sin 7677885 (-9937604) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound54 h) c
  have v := near_sq (bound55 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along11 (h : Root x) : d (x 58, x 59) (Plantri.pt (8417734*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 8417734 (5452013) (by decide) (by decide +kernel)
  have s := near_sin 8417734 (-8383051) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound58 h) c
  have v := near_sq (bound59 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along12 (h : Root x) : d (x 60, x 61) (Plantri.pt (9224463*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 9224463 (8836077) (by decide) (by decide +kernel)
  have s := near_sin 9224463 (-4682280) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound60 h) c
  have v := near_sq (bound61 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
end
end Cover21
