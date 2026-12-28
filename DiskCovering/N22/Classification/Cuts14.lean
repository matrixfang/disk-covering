import DiskCovering.N22.Classification.Polar22

namespace DiskCover.TwentyTwo.Polar.Center
open Real
set_option maxHeartbeats 4500000
abbrev R : ℝ := 3.94863
noncomputable abbrev M : ℝ := 407510*U

theorem width {d x : ℝ} (hd : 0 ≤ d) (h : Hit R d x) (hx : x ≤ π) :
    x ≤ 407510 * U := by
  have a := boundAny h hd le_rfl hx (by have := up; positivity)
    (cosBound 407510 967398898 (by decide +kernel)) (by norm_num [R])
  simpa only [Int.cast_ofNat] using a

theorem radius {d x : ℝ} (hd : 0 ≤ d) (h : Hit 2.06 d x) (hx : x ≤ π) :
    x ≤ 807000 * U := by
  have a := boundAny h hd le_rfl hx (by have := up; positivity)
    (cosBound 807000 874179349 (by decide +kernel)) (by norm_num)
  simpa only [Int.cast_ofNat] using a

theorem far {d x : ℝ} (hd : 0 ≤ d) (h : Hit 3 d x) (hx : x ≤ π) :
    x ≤ 630000 * U := by
  have a := boundAny h hd le_rfl hx (by have := up; positivity)
    (cosBound 630000 922672741 (by decide +kernel)) (by norm_num)
  simpa only [Int.cast_ofNat] using a

theorem lowPrice {d w x : ℝ} (lo : 2.94863 ≤ d) (rim : Hit R d w)
    (hw : w ≤ π) (hx : x ≤ π) (hit : Hit 2.06 d x) :
    3*x+531000*U ≤ 5*(M-w) := by
  have hd : 0 ≤ d := by linarith
  unfold M
  by_cases h : d ≤ 2.98464
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 123344 996998432 (by decide +kernel)) (by norm_num [R])
    have b := boundInner hit (by norm_num) hd (show 2.94863 ≤ d by linarith)
      hx (by have := up; positivity) (cosBound 296610 982684146 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.00614
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 154487 995292694 (by decide +kernel)) (by norm_num [R])
    have b := boundInner hit (by norm_num) hd (show 2.98464 ≤ d by linarith)
      hx (by have := up; positivity) (cosBound 244704 988203420 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.02533
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 176975 993824019 (by decide +kernel)) (by norm_num [R])
    have b := boundInner hit (by norm_num) hd (show 3.00614 ≤ d by linarith)
      hx (by have := up; positivity) (cosBound 207225 991535519 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.05006
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 201405 992003674 (by decide +kernel)) (by norm_num [R])
    have b := boundInner hit (by norm_num) hd (show 3.02533 ≤ d by linarith)
      hx (by have := up; positivity) (cosBound 166507 994532378 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.06000
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 247712 987912210 (by decide +kernel)) (by norm_num [R])
    have b := boundInner hit (by norm_num) hd (show 3.05006 ≤ d by linarith)
      hx (by have := up; positivity) (cosBound 89329 998425291 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  linarith [(radial (by norm_num) hd hit).2]

theorem highPrice {d w x r : ℝ} (lo : 3.06 ≤ d) (rim : Hit R d w)
    (hw : w ≤ π) (hx : x ≤ π) (hr : 0 ≤ r) (hit : Hit (min (d-1) 3) r x) :
    3*x ≤ 1890000*U+5*(M-w) := by
  have hd : 0 ≤ d := by linarith
  unfold M
  by_cases h : d ≤ 3.20924
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 301482 982112343 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.06000 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 806713 874266903 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.30224
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 336942 977673671 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.20924 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 747612 891686701 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.36932
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 356424 975028321 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.30224 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 715142 900735301 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.42439
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 369420 973182407 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.36932 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 693483 906562924 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.47598
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 379494 971706875 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.42439 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 676693 910965017 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.53257
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 388484 970357241 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.47598 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 661710 914807753 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.61201
  · have a := boundRim rim (by norm_num [R]) hd h hw (by have := up; positivity)
      (cosBound 397884 968912945 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.53257 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 646043 918739201 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  · have a := width hd rim hw
    have b := boundAny hit hr (show 2.61201 ≤ min (d-1) 3 by
      apply le_min <;> linarith) hx (by have := up; positivity) (cosBound 625297 923808105 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]

end DiskCover.TwentyTwo.Polar.Center
