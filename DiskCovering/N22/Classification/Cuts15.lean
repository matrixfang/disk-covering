import DiskCovering.N22.Classification.Polar22

namespace DiskCover.TwentyTwo.Polar
open Real
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rimWidth {d x : ℝ} (hd : 0 ≤ d) (h : Hit 3.948 d x) (hx : x ≤ π) :
    x ≤ 408000 * U := by
  have a := boundAny h hd le_rfl hx (by have := up; positivity)
    (cosBound 408000 967320880 (by decide +kernel)) (by norm_num)
  simpa only [Int.cast_ofNat] using a

theorem farGap {d x : ℝ} (hd : 0 ≤ d) (h : Hit 2.5 d x) (hx : x ≤ π) :
    x ≤ 692000 * U := by
  have a := boundAny h hd le_rfl hx (by have := up; positivity)
    (cosBound 692000 906955814 (by decide +kernel)) (by norm_num)
  simpa only [Int.cast_ofNat] using a

theorem priceTwo {d w x : ℝ} (lo : 2.948 ≤ d) (rim : Hit 3.948 d w)
    (hw : w ≤ π) (hx : x ≤ π) (hit : Hit 2 d x) :
    8*x + 5*w ≤ 2040000 * U := by
  have hd : 0 ≤ d := by linarith
  by_cases e : d ≤ 2.96069
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 73963 998920357 (by decide +kernel)) (by norm_num)
    have b := boundInner hit (by norm_num) hd (show 2.94800 ≤ d by linarith) hx
      (by have := up; positivity) (cosBound 208773 991408767 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 2.98046
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 117296 997285441 (by decide +kernel)) (by norm_num)
    have b := boundInner hit (by norm_num) hd (show 2.96069 ≤ d by linarith) hx
      (by have := up; positivity) (cosBound 181690 993490914 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.00000
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 202747 991896901 (by decide +kernel)) (by norm_num)
    have b := boundInner hit (by norm_num) hd (show 2.98046 ≤ d by linarith) hx
      (by have := up; positivity) (cosBound 128283 996753371 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  linarith [(radial (by norm_num) hd hit).2]

theorem priceGap {d r w x : ℝ} (lo : 2.948 ≤ d) (rim : Hit 3.948 d w)
    (hw : w ≤ π) (hx : x ≤ π) (hr : 0 ≤ r) (hit : Hit (min (d-1) 2.5) r x) :
    8*x + 5*w ≤ 7580000 * U := by
  have hd : 0 ≤ d := by linarith
  by_cases e : d ≤ 2.99707
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 143222 995953720 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 1.94800 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 857986 858176960 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.02797
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 180489 993576590 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 1.99707 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 834694 865597623 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.05102
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 202878 991886441 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.02797 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 820701 869966649 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.07007
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 219070 990541774 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.05102 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 810581 873084526 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.08706
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 232137 989381862 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.07007 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 802414 875574969 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.10321
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 243560 988313247 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.08706 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 795275 877733050 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.11946
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 254222 987269884 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.10321 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 788611 879731606 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.13676
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 264763 986194807 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.11946 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 782023 881692209 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.15628
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 275782 985024732 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.13676 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 775136 883725643 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.17978
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 287974 983675080 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.15628 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 767516 885956216 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.21038
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 302324 982012589 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.17978 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 758547 888555652 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.25463
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 320492 979793270 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.21038 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 747192 891806122 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.33000
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 345782 976491469 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.25463 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 731386 896255123 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.50000
  · have a := boundRim rim (by norm_num) hd e hw (by have := up; positivity)
      (cosBound 386387 970674826 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.33000 ≤ min (d-1) 2.5 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 706008 903213321 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  rw [min_eq_right (by linarith : 2.5 ≤ d-1)] at hit
  linarith only [farGap hr hit hx, rimWidth hd rim hw,up]

end DiskCover.TwentyTwo.Polar
