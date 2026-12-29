import Coords23

namespace Cover23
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
theorem along1 (h : Root x) : d (x 46, x 47) (Plantri.pt (426806*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 426806 (9642574) (by decide) (by decide +kernel)
  have s := near_sin 426806 (2649674) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound46 h) c
  have v := near_sq (bound47 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along2 (h : Root x) : d (x 48, x 49) (Plantri.pt (1148535*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 1148535 (7507195) (by decide) (by decide +kernel)
  have s := near_sin 1148535 (6606211) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound48 h) c
  have v := near_sq (bound49 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along3 (h : Root x) : d (x 50, x 51) (Plantri.pt (1870265*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 1870265 (3854304) (by decide) (by decide +kernel)
  have s := near_sin 1870265 (9227369) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound50 h) c
  have v := near_sq (bound51 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along4 (h : Root x) : d (x 52, x 53) (Plantri.pt (2297071*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 2297071 (1271589) (by decide) (by decide +kernel)
  have s := near_sin 2297071 (9918824) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound52 h) c
  have v := near_sq (bound53 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along5 (h : Root x) : d (x 54, x 55) (Plantri.pt (3072014*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 3072014 (-3517192) (by decide) (by decide +kernel)
  have s := near_sin 3072014 (9361056) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound54 h) c
  have v := near_sq (bound55 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along6 (h : Root x) : d (x 56, x 57) (Plantri.pt (3657882*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 3657882 (-6650186) (by decide) (by decide +kernel)
  have s := near_sin 3657882 (7468268) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound56 h) c
  have v := near_sq (bound57 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along7 (h : Root x) : d (x 58, x 59) (Plantri.pt (4436424*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 4436424 (-9379571) (by decide) (by decide +kernel)
  have s := near_sin 4436424 (3467513) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound58 h) c
  have v := near_sq (bound59 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along8 (h : Root x) : d (x 60, x 61) (Plantri.pt (5054343*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 5054343 (-9994171) (by decide) (by decide +kernel)
  have s := near_sin 5054343 (-341381) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound60 h) c
  have v := near_sq (bound61 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along9 (h : Root x) : d (x 62, x 63) (Plantri.pt (5832090*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 5832090 (-8664157) (by decide) (by decide +kernel)
  have s := near_sin 5832090 (-4993233) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound62 h) c
  have v := near_sq (bound63 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along10 (h : Root x) : d (x 64, x 65) (Plantri.pt (6464981*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 6464981 (-6054424) (by decide) (by decide +kernel)
  have s := near_sin 6464981 (-7958891) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound64 h) c
  have v := near_sq (bound65 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along11 (h : Root x) : d (x 66, x 67) (Plantri.pt (7242728*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 7242728 (-1609457) (by decide) (by decide +kernel)
  have s := near_sin 7242728 (-9869633) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound66 h) c
  have v := near_sq (bound67 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along12 (h : Root x) : d (x 68, x 69) (Plantri.pt (7860646*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 7860646 (2246663) (by decide) (by decide +kernel)
  have s := near_sin 7860646 (-9744358) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound68 h) c
  have v := near_sq (bound69 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along13 (h : Root x) : d (x 70, x 71) (Plantri.pt (8639188*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 8639188 (6562009) (by decide) (by decide +kernel)
  have s := near_sin 8639188 (-7545863) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound70 h) c
  have v := near_sq (bound71 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
theorem along14 (h : Root x) : d (x 72, x 73) (Plantri.pt (9225056*Grid.unit)) ≤ 1/1000000 := by
  have c := near_cos 9225056 (8837821) (by decide) (by decide +kernel)
  have s := near_sin 9225056 (-4678987) (by decide) (by decide +kernel)
  push_cast at c s
  have u := near_sq (bound72 h) c
  have v := near_sq (bound73 h) s
  norm_num [d,Plantri.pt] at u v ⊢ <;> linarith only [u,v]
end
end Cover23
