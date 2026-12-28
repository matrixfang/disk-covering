import DiskCovering.N22.Classification.Cuts15

namespace DiskCover.TwentyTwo.Polar
open Real
set_option maxHeartbeats 4000000

theorem halfStep {d w t r x : ℝ} (lo : 2.948 ≤ d) (rim : Hit 3.948 d w)
    (hw : w ≤ π) (ht : d-1 ≤ t) (hr : 0 ≤ r) (hit : Hit t r x) (hx : x ≤ π) :
    x + w ≤ 1068000*U := by
  have hd : 0 ≤ d := by linarith
  by_cases h : d ≤ 3.05914
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 210006 991307137 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 1.94800 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 857994 858174380 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.13028
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 260913 986592486 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.05914 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 807087 874152803 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.18448
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 290291 983412058 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.13028 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 777709 882967881 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.23116
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 311212 980942842 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.18448 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 756788 889062146 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.27594
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 328310 978798951 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.23116 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 739690 893928744 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.32390
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 343972 976735980 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.27594 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 724028 898296092 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.38255
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 359999 974527015 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.32390 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 708001 902675162 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.47010
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 378624 971835840 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.38255 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 689376 907649060 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases h : d ≤ 3.50000
  · have a := boundRim rim (by norm_num) hd h hw (by have := up; positivity)
      (cosBound 404612 967858442 (by decide +kernel)) (by norm_num)
    have b := boundAny hit hr (show 2.47010 ≤ t by linarith) hx (by have := up; positivity)
      (cosBound 663388 914381417 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  have b := boundAny hit hr (show 2.5 ≤ t by linarith) hx (by have := up; positivity)
    (cosBound 660000 915241174 (by decide +kernel)) (by norm_num)
  norm_num only [Int.cast_ofNat] at b
  linarith only [b,rimWidth hd rim hw,up]

theorem shadow {d r x : ℝ} (lo : 2.948 ≤ d) (hr : 0 ≤ r)
    (h : Hit (d/2) (r/2) x) (hx : x ≤ π) : x ≤ 1200000*U := by
  have a := boundAny h (by positivity) (show 1.474 ≤ d/2 by linarith)
    hx (by have := up; positivity) (cosBound 1200000 728968629 (by decide +kernel)) (by norm_num)
  simpa only [Int.cast_ofNat] using a

end DiskCover.TwentyTwo.Polar
