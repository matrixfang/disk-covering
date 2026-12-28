import DiskCovering.N22.Classification.Offer14

namespace DiskCover.TwentyTwo.Polar.Center
open Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

set_option hygiene false in
local macro "cell " A:term:max B:term:max C:term:max D:term:max E:term:max F:term:max G:term:max H:term:max : tactic =>
  `(tactic| (
    have m := boundRim rim (by norm_num [R]) (by linarith) (show d ≤ $A by linarith)
      hw (by have := up; positivity) (cosBound $B $C (by decide +kernel)) (by norm_num [R])
    have f : $D ≤ t := by linarith
    have n := boundAny right hr f hy (by have := up; positivity) (cosBound $E $F (by decide +kernel)) (by norm_num)
    have r := boundRim (closer left f pos (by linarith)) (by norm_num) pos top hx
      (by have := up; positivity) (cosBound $G $H (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at m n r
    unfold M at basic ⊢
    constructor <;> linarith only [m,n,r,e,up,basic]))

set_option hygiene false in
local macro "tailCell " A:term:max B:term:max C:term:max D:term:max E:term:max : tactic =>
  `(tactic| (
    have m := width (by linarith) rim hw
    have f : $A ≤ t := by linarith
    have n := boundAny right hr f hy (by have := up; positivity) (cosBound $B $C (by decide +kernel)) (by norm_num)
    have r := boundRim (closer left f pos (by linarith)) (by norm_num) pos top hx
      (by have := up; positivity) (cosBound $D $E (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at m n r
    unfold M at basic ⊢
    constructor <;> linarith only [m,n,r,e,up,basic]))

set_option hygiene false in
local macro "flatCell " A:term:max B:term:max C:term:max D:term:max E:term:max F:term:max G:term:max H:term:max : tactic =>
  `(tactic| (
    have m := boundRim rim (by norm_num [R]) (by linarith) (show d ≤ $A by linarith)
      hw (by have := up; positivity) (cosBound $B $C (by decide +kernel)) (by norm_num [R])
    have f : $D ≤ t := by linarith
    have n := boundAny right hr f hy (by have := up; positivity) (cosBound $E $F (by decide +kernel)) (by norm_num)
    have r := boundAny left pos f hx (by have := up; positivity) (cosBound $G $H (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at m n r
    unfold M at basic ⊢
    constructor <;> linarith only [m,n,r,e,up,basic]))

theorem band106 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.13) :
    Price u 3006313 344771 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 1.98396
  · cell 2.98396 122217 997053005 1.94863 857680 858275644 619912 925098206
  by_cases h : t ≤ 2.01968
  · cell 3.01968 170741 994251048 1.98396 840787 863674278 555932 939611699
  by_cases h : t ≤ 2.06576
  · cell 3.06576 215006 990888912 2.01968 824409 868815438 482882 954325094
  by_cases h : t ≤ 2.10158
  · cell 3.10158 241979 988464185 2.06576 804249 875017410 368176 973361912
  by_cases h : t ≤ 2.14595
  · cell 3.14595 269663 985680324 2.10158 789280 879531667 244726 988201303
  linarith [(radial (by linarith) pos left).1]

theorem band113 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.20) :
    Price u 3286125 530731 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 1.99056
  · cell 2.99056 132784 996521683 1.94863 857680 858275644 695571 906008417
  by_cases h : t ≤ 2.02931
  · cell 3.02931 181210 993525224 1.99056 837709 864647478 634832 921497844
  by_cases h : t ≤ 2.08334
  · cell 3.08334 228864 989678659 2.02931 820108 870150318 573010 935885270
  by_cases h : t ≤ 2.12878
  · cell 3.12878 259575 986729340 2.08334 796828 877265088 473578 956055351
  by_cases h : t ≤ 2.17263
  · cell 3.17263 284013 984119896 2.12878 778299 882793798 369915 973110816
  by_cases h : t ≤ 2.24268
  · cell 3.24268 315556 980408873 2.17263 761254 887774066 229245 989644325
  linarith [(radial (by linarith) pos left).1]

theorem band120 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.27) :
    Price u 3475474 663792 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 1.99405
  · cell 2.99405 137989 996243820 1.94863 857680 858275644 750012 891003103
  by_cases h : t ≤ 2.03175
  · cell 3.03175 183734 993343801 1.99405 836091 865157759 695359 906064789
  by_cases h : t ≤ 2.07618
  · cell 3.07618 223377 990166830 2.03175 819026 870485134 646353 918662272
  by_cases h : t ≤ 2.13559
  · cell 3.13559 263664 986308915 2.07618 799833 876357227 583188 933613149
  by_cases h : t ≤ 2.18052
  · cell 3.18052 287982 983674175 2.13559 775600 883589163 485829 953770239
  by_cases h : t ≤ 2.22737
  · cell 3.22737 309319 981173246 2.18052 758270 888635485 396476 969131436
  by_cases h : t ≤ 2.30341
  · cell 3.30341 337320 977623737 2.22737 741042 893547674 273700 985249433
  linarith [(radial (by linarith) pos left).1]

theorem band127 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.34) :
    Price u 3619622 769608 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 1.99761
  · cell 2.99761 143079 995961790 1.94863 857680 858275644 789579 879442256
  by_cases h : t ≤ 2.03503
  · cell 3.03503 187068 993100325 1.99761 834447 865675325 739497 893983090
  by_cases h : t ≤ 2.07412
  · cell 3.07412 221756 990308797 2.03503 817576 870933192 698554 905213522
  by_cases h : t ≤ 2.12837
  · cell 3.12837 259323 986755038 2.07412 800702 876094105 652817 917050249
  by_cases h : t ≤ 2.18284
  · cell 3.18284 289129 983544227 2.12837 778462 882745682 583047 933644886
  by_cases h : t ≤ 2.22749
  · cell 3.22749 309369 981167178 2.18284 757397 888886911 502912 950489529
  by_cases h : t ≤ 2.27606
  · cell 3.27606 328071 978829698 2.22749 740999 893559804 425803 964424163
  by_cases h : t ≤ 2.35415
  · cell 3.35415 352395 975587392 2.27606 723981 898309067 321202 979703946
  linarith [(radial (by linarith) pos left).1]

theorem band134 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.41) :
    Price u 3735415 857991 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 2.00209
  · cell 3.00209 149205 995608850 1.94863 857680 858275644 817966 870812751
  by_cases h : t ≤ 2.04067
  · cell 3.04067 192621 992685128 2.00209 832389 866321924 770897 884969012
  by_cases h : t ≤ 2.07793
  · cell 3.07793 224740 990046664 2.04067 815095 871698159 734659 895341096
  by_cases h : t ≤ 2.12393
  · cell 3.12393 256591 987032041 2.07793 799097 876579874 697573 905475285
  by_cases h : t ≤ 2.19161
  · cell 3.19161 293367 983059656 2.12393 780233 882222308 648472 918135494
  by_cases h : t ≤ 2.24061
  · cell 3.24061 314732 980510721 2.19161 754117 889829169 567764 937041437
  by_cases h : t ≤ 2.28651
  · cell 3.28651 331705 978359807 2.24061 736320 894875792 500696 950921291
  by_cases h : t ≤ 2.34344
  · cell 3.34344 349424 975995648 2.28651 720425 899288496 427996 964058985
  by_cases h : t ≤ 2.45616
  · cell 3.45616 375849 972245254 2.34344 701675 904378449 314618 980524791
  linarith [(radial (by linarith) pos left).1]

theorem band141 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.48) :
    Price u 3831402 934042 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 2.00785
  · cell 3.00785 156653 995159877 1.94863 857680 858275644 837548 864698294
  by_cases h : t ≤ 2.04910
  · cell 3.04910 200537 992072358 2.00785 829758 867146443 792330 878618165
  by_cases h : t ≤ 2.08721
  · cell 3.08721 231743 989417812 2.04910 811416 872828605 758663 888522212
  by_cases h : t ≤ 2.13146
  · cell 3.13146 261198 986563245 2.08721 795214 877751414 725773 897813797
  by_cases h : t ≤ 2.19799
  · cell 3.19799 296366 982712541 2.13146 777234 883107945 685139 908763241
  by_cases h : t ≤ 2.25502
  · cell 3.25502 320347 979811489 2.19799 751749 890507084 618104 925528980
  by_cases h : t ≤ 2.30366
  · cell 3.30366 337401 977613029 2.25502 731252 896292463 553335 940168900
  by_cases h : t ≤ 2.35724
  · cell 3.35724 353234 975471486 2.30366 714668 900864626 490752 952836054
  by_cases h : t ≤ 2.44075
  · cell 3.44075 372822 972688476 2.35724 697282 905552867 410198 966969787
  · tailCell 2.44075 671865 912212102 232526 989346310

theorem band148 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.55) :
    Price u 3912632 1000858 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 2.01510
  · cell 3.01510 165459 994600927 1.94863 857680 858275644 849948 860758660
  by_cases h : t ≤ 2.06059
  · cell 3.06059 210668 991252325 2.01510 826471 868173214 805809 874542495
  by_cases h : t ≤ 2.10186
  · cell 3.10186 242171 988445907 2.06059 806459 874344365 773316 884260248
  by_cases h : t ≤ 2.14887
  · cell 3.14887 271305 985505829 2.10186 789166 879565748 742053 893262296
  by_cases h : t ≤ 2.21797
  · cell 3.21797 305321 981655295 2.14887 770392 885116719 704133 903718323
  by_cases h : t ≤ 2.28202
  · cell 3.28202 330160 978560205 2.21797 744433 892589062 643173 919449757
  by_cases h : t ≤ 2.33617
  · cell 3.33617 347343 976279581 2.28202 721948 898869565 579745 934386037
  by_cases h : t ≤ 2.39603
  · cell 3.39603 363038 974097004 2.33617 704013 903750601 519203 947258907
  by_cases h : t ≤ 2.49225
  · cell 3.49225 382289 971290592 2.39603 685232 908738854 441728 961730753
  · tailCell 2.49225 657125 915967497 271542 985480557

theorem band155 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.62) :
    Price u 3970000 1072872 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 2.16352
  · cell 3.16352 279283 984643085 1.94863 857680 858275644 856326 858711926
  by_cases h : t ≤ 2.26804
  · cell 3.26804 325193 979198214 2.16352 764731 886766393 719722 899481591
  by_cases h : t ≤ 2.34341
  · cell 3.34341 349414 975997016 2.26804 726734 897547729 636615 921062163
  by_cases h : t ≤ 2.41945
  · cell 3.41945 368353 973336408 2.34341 701685 904375767 566971 937215321
  by_cases h : t ≤ 2.53979
  · cell 3.53979 389488 970204592 2.41945 678164 910583387 484818 953960957
  · tailCell 2.53979 644098 919221071 308393 981285447

theorem band162 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.69) :
    Price u 3970000 1187300 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 2.21016
  · flatCell 3.21016 301898 982063092 1.94863 857680 858275644 857680 858275644
  by_cases h : t ≤ 2.35888
  · cell 3.35888 353676 975410316 2.21016 747275 891782527 709195 902352074
  by_cases h : t ≤ 2.51830
  · cell 3.51830 386408 970671654 2.35888 696763 905691160 596047 930687945
  · tailCell 2.51830 649920 917774589 433601 963117328

theorem band169 {u : ℝ} (pos : 0 ≤ u) (top : u ≤ 1.76) :
    Price u 3970000 1289478 := by
  intro g l o
  obtain ⟨basic,d,w,t,r,x,y,rim,hd,hw,rfl,ht,hr,hx,hy,left,right,e⟩ := o
  have tl : 1.94863 ≤ t := by linarith
  by_cases h : t ≤ 2.26029
  · flatCell 3.26029 322333 979561253 1.94863 857680 858275644 857680 858275644
  by_cases h : t ≤ 2.48014
  · cell 3.48014 380226 971598142 2.26029 729416 896803443 696479 905766795
  · tailCell 2.48014 660530 915106952 531014 944854620

theorem endPrice {u v x : ℝ} (hu : 1.06 ≤ u) (hv : 0 ≤ v) (hx : x ≤ π)
    (hit : Hit u v x) :
    ∃ a b : ℝ, Price u a b ∧ a*U+b*U+2*x ≤ 7275000*U := by
  by_cases h : u ≤ 1.13
  · have a := boundAny hit hv (show 1.06 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1961958 331659183 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band106 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.20
  · have a := boundAny hit hv (show 1.13 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1729072 465667161 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band113 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.27
  · have a := boundAny hit hv (show 1.20 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1567867 552763211 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band120 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.34
  · have a := boundAny hit hv (show 1.27 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1442885 616433296 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band127 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.41
  · have a := boundAny hit hv (show 1.34 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1340797 665638241 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band134 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.48
  · have a := boundAny hit hv (show 1.41 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1254778 704980790 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band141 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.55
  · have a := boundAny hit hv (show 1.48 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1180755 737192671 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band148 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.62
  · have a := boundAny hit hv (show 1.55 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1116064 764040389 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band155 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.69
  · have a := boundAny hit hv (show 1.62 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1058850 786734673 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band162 (by linarith) h,by linarith only [a,up]⟩
  by_cases h : u ≤ 1.76
  · have a := boundAny hit hv (show 1.69 ≤ u by linarith) hx (by have := up; positivity)
      (cosBound 1007761 806141124 (by decide +kernel)) (by norm_num)
    norm_num only [Int.cast_ofNat] at a
    exact ⟨_,_,band169 (by linarith) h,by linarith only [a,up]⟩
  have a := boundAny hit hv (show 1.76 ≤ u by linarith) hx (by have := up; positivity)
    (cosBound 961779 822898004 (by decide +kernel)) (by norm_num)
  norm_num only [Int.cast_ofNat] at a
  exact ⟨_,_,costTail (by linarith : 1.76 ≤ u),by linarith only [a,up]⟩
end DiskCover.TwentyTwo.Polar.Center
