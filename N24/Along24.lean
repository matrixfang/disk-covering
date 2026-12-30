import Coords24

namespace Cover24
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {x : Z}

theorem along0 (h : Root x) : d (1, 0) (Plantri.pt (0*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 0 (10000000) (by decide) (by decide +kernel)
  have s := near_sin 0 (0) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (by norm_num : |(1:ℝ) - (10000000)/10000000| ≤ 2/10000000) c
  have v := near_sq (by norm_num : |(0:ℝ) - (0)/10000000| ≤ 2/10000000) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along1 (h : Root x) : d (x 62, x 63) (Plantri.pt (672062*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 672062 (9121614) (by decide) (by decide +kernel)
  have s := near_sin 672062 (4098312) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound62 h) c
  have v := near_sq (bound63 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along2 (h : Root x) : d (x 64, x 65) (Plantri.pt (1381931*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 1381931 (6461304) (by decide) (by decide +kernel)
  have s := near_sin 1381931 (7632270) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound64 h) c
  have v := near_sq (bound65 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along3 (h : Root x) : d (x 66, x 67) (Plantri.pt (2004069*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 2004069 (3065845) (by decide) (by decide +kernel)
  have s := near_sin 2004069 (9518434) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound66 h) c
  have v := near_sq (bound67 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along4 (h : Root x) : d (x 68, x 69) (Plantri.pt (2731920*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 2731920 (-1452045) (by decide) (by decide +kernel)
  have s := near_sin 2731920 (9894017) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound68 h) c
  have v := near_sq (bound69 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along5 (h : Root x) : d (x 70, x 71) (Plantri.pt (3303455*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 3303455 (-4836549) (by decide) (by decide +kernel)
  have s := near_sin 3303455 (8752588) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound70 h) c
  have v := near_sq (bound71 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along6 (h : Root x) : d (x 72, x 73) (Plantri.pt (4058207*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 4058207 (-8299680) (by decide) (by decide +kernel)
  have s := near_sin 4058207 (5578110) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound72 h) c
  have v := near_sq (bound73 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along7 (h : Root x) : d (x 48, x 49) (Plantri.pt (4630484*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 4630484 (-9731685) (by decide) (by decide +kernel)
  have s := near_sin 4630484 (2300935) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound48 h) c
  have v := near_sq (bound49 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along8 (h : Root x) : d (x 46, x 47) (Plantri.pt (5369516*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 5369516 (-9731685) (by decide) (by decide +kernel)
  have s := near_sin 5369516 (-2300935) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound46 h) c
  have v := near_sq (bound47 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along9 (h : Root x) : d (x 50, x 51) (Plantri.pt (5941793*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 5941793 (-8299680) (by decide) (by decide +kernel)
  have s := near_sin 5941793 (-5578110) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound50 h) c
  have v := near_sq (bound51 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along10 (h : Root x) : d (x 52, x 53) (Plantri.pt (6696545*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 6696545 (-4836549) (by decide) (by decide +kernel)
  have s := near_sin 6696545 (-8752588) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound52 h) c
  have v := near_sq (bound53 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along11 (h : Root x) : d (x 54, x 55) (Plantri.pt (7268080*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 7268080 (-1452045) (by decide) (by decide +kernel)
  have s := near_sin 7268080 (-9894017) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound54 h) c
  have v := near_sq (bound55 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along12 (h : Root x) : d (x 56, x 57) (Plantri.pt (7995931*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 7995931 (3065845) (by decide) (by decide +kernel)
  have s := near_sin 7995931 (-9518434) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound56 h) c
  have v := near_sq (bound57 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along13 (h : Root x) : d (x 58, x 59) (Plantri.pt (8618069*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 8618069 (6461304) (by decide) (by decide +kernel)
  have s := near_sin 8618069 (-7632270) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound58 h) c
  have v := near_sq (bound59 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along14 (h : Root x) : d (x 60, x 61) (Plantri.pt (9327938*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 9327938 (9121614) (by decide) (by decide +kernel)
  have s := near_sin 9327938 (-4098312) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound60 h) c
  have v := near_sq (bound61 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
end
end Cover24
