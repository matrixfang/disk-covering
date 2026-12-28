import DiskCovering.N22.Classification.Tangent13

namespace DiskCover.TwentyTwo.Area13
open Real Polar
set_option maxHeartbeats 2800000

theorem mix45 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0*sin x^2 + 0 + (-0.45)*(x-π/3) ≤ 1.3371 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 1400025 637411889 770523258 (by decide)
    (cosBound 1400025 637411889 (by decide +kernel)) (by have bnd := (cosBound 3599975 (-637411884) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 1099975 770523258 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 2800050 (-187412171) 982281366 (by decide)
    (cosBound 2800050 (-187412171) (by decide +kernel)) (by have bnd := (cosBound 2199950 187412176 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-300050) 982281366 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0)]

theorem mix35 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0*sin x^2 + 0 + (-0.35)*(x-π/3) ≤ 1.3222 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 1458300 608778047 793340593 (by decide)
    (cosBound 1458300 608778047 (by decide +kernel)) (by have bnd := (cosBound 3541700 (-608778042) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 1041700 793340593 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 2916600 (-258778582) 965936669 (by decide)
    (cosBound 2916600 (-258778582) (by decide +kernel)) (by have bnd := (cosBound 2083400 258778587 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-416600) 965936669 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0)]

theorem mix70 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0*sin x^2 + 0 + (-0.7)*(x-π/3) ≤ 1.3904 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 1254177 705248558 708960139 (by decide)
    (cosBound 1254177 705248558 (by decide +kernel)) (by have bnd := (cosBound 3745823 (-705248553) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 1245823 708960139 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 2508354 (-5248946) 999986227 (by decide)
    (cosBound 2508354 (-5248946) (by decide +kernel)) (by have bnd := (cosBound 2491646 5248951 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-8354) 999986227 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0)]

theorem inner30 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0*sin x^2 + 0 + (0.3)*(x-π/3) ≤ 1.3169 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 1858464 392261600 919853708 (by decide)
    (cosBound 1858464 392261600 (by decide +kernel)) (by have bnd := (cosBound 3141536 (-392261595) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 641536 919853708 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 3716928 (-692261675) 721646571 (by decide)
    (cosBound 3716928 (-692261675) (by decide +kernel)) (by have bnd := (cosBound 1283072 692261680 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-1216928) 721646571 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0)]

theorem inner60 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0*sin x^2 + 0 + (0.6)*(x-π/3) ≤ 1.3731 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 2077517 262347297 964973524 (by decide)
    (cosBound 2077517 262347297 (by decide +kernel)) (by have bnd := (cosBound 2922483 (-262347292) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 422483 964973524 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 4155034 (-862347792) 506316388 (by decide)
    (cosBound 4155034 (-862347792) (by decide +kernel)) (by have bnd := (cosBound 844966 862347797 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-1655034) 506316388 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0)]

theorem base45 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0.41529*sin x^2 + 1.17985 + (0.45)*(x-π/3) ≤ 2.1694 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 1734547 462620111 886556619 (by decide)
    (cosBound 1734547 462620111 (by decide +kernel)) (by have bnd := (cosBound 3265453 (-462620106) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 765453 886556619 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 3469094 (-571965267) 820277840 (by decide)
    (cosBound 3469094 (-571965267) (by decide +kernel)) (by have bnd := (cosBound 1530906 571965272 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-969094) 820277840 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0.88656)]

theorem bare35 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0.49*sin x^2 + 0.80183 + (0.35)*(x-π/3) ≤ 1.7347 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 1611214 529864442 848082355 (by decide)
    (cosBound 1611214 529864442 (by decide +kernel)) (by have bnd := (cosBound 3388786 (-529864437) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 888786 848082355 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 3222428 (-438487349) 898737363 (by decide)
    (cosBound 3222428 (-438487349) (by decide +kernel)) (by have bnd := (cosBound 1777572 438487354 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-722428) 898737363 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0.85)]

theorem bare65 {x : ℝ} (l : 0 ≤ x) (r : x ≤ π/2) :
    sin x*(1+cos x) - 0.49*sin x^2 + 0.80183 + (0.65)*(x-π/3) ≤ 1.749 := by
  have a := supportSin l (by linarith [pi_pos] : x ≤ π) 1881928 378658183 925536594 (by decide)
    (cosBound 1881928 378658183 (by decide +kernel)) (by have bnd := (cosBound 3118072 (-378658178) (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound 618072 925536594 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  have b := supportSin (show 0 ≤ 2*x by linarith) (by linarith) 3763856 (-713235962) 700924006 (by decide)
    (cosBound 3763856 (-713235962) (by decide +kernel)) (by have bnd := (cosBound 1236144 713235967 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
    (by have bnd := (cosBound (-1263856) 700924006 (by decide +kernel)); norm_num at bnd ⊢; exact bnd)
  rw [sin_two_mul] at b
  norm_num [Polar.U,Plantri.Grid.unit] at a b
  linarith only [a,b,l,r,pi_gt_d20,pi_lt_d20,sq_nonneg (sin x - 0.85)]
end DiskCover.TwentyTwo.Area13
