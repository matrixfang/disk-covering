import DiskCovering.N22.Classification.Cuts14

namespace DiskCover.TwentyTwo.Polar.Center
open Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

theorem ordinary {d w t r x : ℝ} (lo : 2.94863 ≤ d) (rim : Hit R d w)
    (hw : w ≤ π) (ht : d-1 ≤ t) (hr : 0 ≤ r) (hit : Hit t r x) (hx : x ≤ π) :
    6*x ≤ 3970000*U + 5*(M-w) := by
  have hd : 0 ≤ d := by linarith
  unfold M
  by_cases e : d ≤ 3.02107
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 172294 994146094 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 1.94863 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 857680 858275644 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.06332
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 212968 991060561 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.02107 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 823785 869009499 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.09190
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 235162 989103834 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.06332 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 805290 874700589 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.11294
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 249589 987728707 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.09190 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 793267 878336878 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.12936
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 259924 986693711 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.11294 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 784655 880910731 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.14274
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 267828 985874087 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.12936 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 778068 882861971 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.15403
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 274165 985199394 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.14274 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 772787 884415419 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.16383
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 279444 984625419 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.15403 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 768388 885701987 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.17256
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 283975 984124134 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.16383 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 764612 886800950 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.18050
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 287972 983675306 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.17256 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 761281 887766258 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.18787
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 291576 983265289 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.18050 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 758278 888633179 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.19485
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 294895 982883236 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.18787 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 755512 889428884 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.20157
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 298015 982520192 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.19485 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 752912 890174385 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.20815
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 300997 982169678 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.20157 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 750427 890884692 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.21470
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 303898 981825375 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.20815 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 748010 891573478 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.22134
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 306766 981481782 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.21470 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 745620 892252548 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.22818
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 309654 981132573 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.22134 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 743213 892934414 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.23535
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 312608 980772041 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.22818 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 740751 893629749 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.24301
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 315684 980393028 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.23535 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 738188 894351336 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.25135
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 318944 979987347 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.24301 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 735471 895113749 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.26065
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 322468 979544188 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.25135 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 732535 895934681 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.27127
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 326360 979049170 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.26065 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 729291 896838188 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.28377
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 330762 978482231 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.27127 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 725623 897855298 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.29900
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 335885 977813009 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.28377 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 721354 899033054 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.31840
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 342042 976995310 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.29900 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 716223 900440065 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.34461
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 349754 975950469 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.31840 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 709796 902189256 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.38325
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 359950 974533919 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.34461 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 701300 904478970 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.44931
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 374525 972439551 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.38325 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 689154 907707598 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  by_cases e : d ≤ 3.61603
  · have a := boundRim rim (by norm_num [R]) hd e hw (by have := up; positivity)
      (cosBound 398268 968853225 (by decide +kernel)) (by norm_num [R])
    have b := boundAny hit hr (show 2.44931 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 669368 912853790 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]
  · have a := width hd rim hw
    have b := boundAny hit hr (show 2.61603 ≤ t by linarith) hx
      (by have := up; positivity) (cosBound 624283 924051841 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a b
    linarith only [a,b,up]


theorem maxHalf {t r x : ℝ} (ht : 1.94863 ≤ t) (hr : 0 ≤ r) (h : Hit t r x)
    (hx : x ≤ π) : x ≤ 858000*U := by
  have k := boundAny h hr ht hx (by have := up; positivity)
    (cosBound 858000 858172444 (by decide +kernel)) (by norm_num)
  simpa only [Int.cast_ofNat] using k

theorem pairHalf {d w r x : ℝ} (lo : 2.94863 ≤ d) (rim : Hit R d w)
    (hw : w ≤ π) (hr : 0 ≤ r) (hit : Hit (d/2) (r/2) x) (hx : x ≤ π) :
    x ≤ 1190000*U ∧ 6*x ≤ 6580000*U+5*(M-w) := by
  have h := boundAny hit (by positivity) (show 1.474315 ≤ d/2 by linarith) hx
    (by have := up; positivity) (cosBound 1190000 733255348 (by decide +kernel)) (by norm_num)
  norm_num only [Int.cast_ofNat] at h
  refine ⟨h,?_⟩
  unfold M
  by_cases e : d ≤ 3.15
  · have a := boundRim rim (by norm_num [R]) (by linarith) e hw (by have := up; positivity)
      (cosBound 272000 985431656 (by decide +kernel)) (by norm_num [R])
    norm_num only [Int.cast_ofNat] at a
    linarith only [a,h,up]
  have b := boundAny hit (by positivity) (show 1.575 ≤ d/2 by linarith) hx
    (by have := up; positivity) (cosBound 1096000 772112830 (by decide +kernel)) (by norm_num)
  norm_num only [Int.cast_ofNat] at b
  linarith only [b,width (by linarith) rim hw,up]
end DiskCover.TwentyTwo.Polar.Center
