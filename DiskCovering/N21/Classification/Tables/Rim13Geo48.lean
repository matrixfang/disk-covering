import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo48
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "-.mudcc&rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8S&!#$%&'()*d#f#h#j#l#n#p#r#+,d#w=w=w=w=w=w=w=w=-_4") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "%.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6U#!#d#$%d#&d#'d#(d#)d#*d#+d#,d#w=-z=i#l#o#r#u#x#{#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "(.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6Z$!#$%&d#f#h#j#'(d#)d#*d#+d#,d#w=w=w=w=-u9l#o#r#u#") (by decide +kernel)
def fs : List Pattern := [[[10,11,18],[11,12,0],[0,13,18],[13,2,19],[14,4,19]],
[[5,6,15],[12,0,19],[0,13,2],[2,14,19],[14,4,15]],
[[2,3,14],[7,8,16],[11,12,0],[14,4,15],[15,6,16]],
[[4,5,15],[9,10,17],[11,12,0],[15,6,16],[16,8,17]],
[[1,2,13],[8,9,17],[11,12,0],[0,13,18],[10,18,17]],
[[1,2,13],[12,0,19],[14,4,20],[15,6,20],[13,20,19]],
[[0,1,13],[2,3,13],[9,10,17],[3,14,20],[17,18,20]],
[[0,1,13],[2,3,13],[11,18,19],[5,15,20],[13,20,19]],
[[2,3,14],[5,6,15],[14,4,15],[18,12,20],[14,15,20]],
[[0,1,13],[1,2,13],[4,5,15],[16,8,20],[13,15,20]],
[[0,1,13],[1,2,13],[3,4,14],[16,8,20],[13,14,20]],
[[2,3,14],[12,0,19],[14,4,20],[15,6,20],[14,20,19]],
[[6,7,16],[7,8,16],[9,10,17],[13,2,20],[16,17,20]]]
def ts : List Trace := [DiskCover.Shared.path63,
path0,
DiskCover.Shared.path1,
path1,
path2,
DiskCover.Shared.path70,
DiskCover.Shared.path68,
DiskCover.Shared.path73,
DiskCover.Shared.path74,
DiskCover.Shared.path65,
DiskCover.Shared.path65,
DiskCover.Shared.path74,
DiskCover.Shared.path75]
def db : List (List Row) := [(rowData% "x58P$f4`%3]7p#}#y57~#p8d#g#^77p$T:Y$%q8e#f#h;Q%CU:_%Y${<~#|#i;R%D`>?d$|<P$}#s?Bh$a>@e$WAZ$W$t?Ai$kB_&>XAY$X$~C{#g#lBt#a#TCh$|#ZNi$}#hDz#f#Y5{#g#Z5e#S#_GT#R%]Nh$|#`GS#Q%Q8X$DpOS#_$w:S#_$qOT#^$#m}vn$vUzi$x$m#oS~w2$icd]$rjgW$W$#_~WV-%ewPz#n~Su#z#Y#wQwl-&a]mh#jdpc#Ej#oxo|*']qYV#fx]Q#.|$mcuV1(XVvDb^y?R#Y#aXWS*)Tkc3^rf.a#7}|tY)*!!a#%P^g{(+^rf.Tkc3i#2{fjn),b^y?XVvDT$u${iXq3-fx]Q#]qYV#(w$e`dg0"),
(rowData% "e4c$0VEIR$p8c#e#^7Q%c#T:3g$q8b#d#h;G}#U:p#Q${<d#Fi;(l#`>x$J|<q#n%s?t$Aa>y$IWAv#r#t?u$BkB=[$XAw#s#~CBh$lB>]$cER&n#PDAi$V<B1i=-y$RJ5h$zEW%3nOX%4Z5b$/P8c$0Q8@p#rHi$T$pOW%3sHh$S$w:T$5VJ6i$!Zhlv%dooq%i#a$gyy_0%qiZQ%zp^{$n#w${R]t2&m}vn$vUzi$t#R#izuj,'icd]$rjgW$h$%_WQ{.(ewPz#n~Su#^#G{yiz))a]mh#jdpc#W#t$Tgo_1*]qYV#fx]Q#&j#T[YQ*+XVvDb^y?NQ#{m[S),Tkc3^rf.Z#9}Res(-!!_#-ypYq(.^rf.Tkc3a%Jet{S3"),
(rowData% "x5q$Nf4[$X#]7i#R&y5p$Mp8$k#^7d#ET:t#{#q8C|#h;b#_#U:-^${<^$5i;c#^#`>z#K|<R$l#s?Ah#a>k#*WA=W$t?}%w#kB8r#XA>X$~C]$W#lB7s#}7%[%a9B4oH=y$|>2D`@[%/fK{$5iD[$X#Z5]$W#rH>x$v:R$4UJn$g$VJo$f$m=.R$iKz$6#uTnc%~[q^%6V$k[hs,$qiZQ%zp^{$W#T%Tglf2%m}vn$vUzi$b#FZdPX*&icd]$rjgW$h$#RT}z.'ewPz#n~Su#n#Om~ly+(a]mh#jdpc#Kr#w]uR,)]qYV#fx]Q#(h$_ly{.*XVvDb^y?J`#ZvoY*+Tkc3^rf.a%1gWbr1,!!T#6Zswk'-^rf.Tkc3u#<qxra+"),
(rowData% "x5d#d#f4y$']79x#y5e#e#p8>Y$^7:y#T:}%t#q8=Z$h;k#)U:Ag#{<R$m#i;z#L`>c#_#|<^$6s?/_$a>b#^#WAC}#t?r#z#kBd#HXA$j#~Cx$(lBi#S&s:[%0V<2CRJ{$6rAB3UC%]%xL=x$iDy$'Z5x$(UJz$5l=.Q$hKo$g$iKn$f$c@R$3{L>y$#XVvDb^y?e#j#ceyl,$Tkc3^rf.L5RxQX'%!!V#1a`Uv'&^rf.Tkc3a%6Vtu|1'b^y?XVvDJ_#uuXQ*(fx]Q#]qYV#(i$_ly{.)jdpc#a]mh#Ks#w]uR,*n~Su#ewPz#p#P#qezR,+rjgW$icd]$f$$}vrp.,vUzi$m}vn$b#CymkR*-zp^{$qiZQ%`#|%_T{n6"),
(rowData% "x5h4o.f4z/vB]7n2`#y5{*d/p8r=r(^7kDn;T:h3S3q8s=s(h;p'|6U:i3T3{<y'j7i;q'}6`>q5S5|<x'k7s?_MT&a>p5T5WAs0w(t?|/g+kBT+X<XAt7~#~C[$V9lBh9S)k6m+F}7z3P=]G_*t=`@`?j/rAR)v&xL_8c4iD]$U9Z5[$V9[5X2q+`G^*u=^Nx)fGXCe0S5_Ny)gG{L^8b4#ewPz#n~Su#dBW6ufwn[&$a]mh#jdpc#r)t0Xwhfx#%]qYV#fx]Q#w(bBkcvdl%&XVvDb^y?Z,`,TZ_|j#'Tkc3^rf.w-x%]~{da#(!!k-=oyuc^#)^rf.Tkc3w/g$w}`of#*b^y?XVvDm9X9oxg{i%+fx]Q#]qYV#F_2ehmlv#,jdpc#a]mh#p.X:muWxQ%-n~Su#ewPz#t;R2mzuib%"),
(rowData% "e4f&X&VEj%|#x5z*g(f4d*Y-]7W'By5>b'p8~)'^7P(z)T:l&f-q8P*(h;f$p%U:c*r#{<V't'i;g$q%`>,I|<yCa-s?P#Ma>+JWAo#3t?ONkB}#<XAn#4~Co#u#lB|#;cEv4u8PDn#t#k6_*S#}7GZ)]Gf)U(zEc8v6Y5{.R)nO^Eu/u:t%Z/RQ#u%Y/l=~Hj'SQ#PIk'aGg)V(TQ#tLo)qO_Et/!m}vn$ScRY$Q*Z$_xUpJ#icd]$~vnv#`3r&}[Tsz#$ewPz#z[[e#j&p&a^i|A%a]mh#vpwR#~#Q*isfcJ&]qYV#rUeAc%`-ssat[#'XVvDnjQ0{'d'ZisVI(Tkc3!m)S$uYzSI)!!TDg,ZckTv%*!Tkc3F%_j{Z%+njQ0XVvD@<kPjW&,rUeA]qYV#0Ne_Ty&-vpwR#a]mh#/Z#Pm[U(.z[[e#ewPz#f6P7a}nUU%"),
(rowData% "e4Qnu&hS]&VEZj[&[rT$x5r]*xR*f4yn.lg(]7Qk&nb0y5q]1of&p8ae7Wk4^7Rf+uV,T:m{E^vx$q8olY6Zzq%h;Zd`$nq]$U:l{E_vx${<]_f%dTIi;Yd`$oq]$`>uur%qhU#|<[_f%eTIs?q^z$_vU%a>tur%phU#WA|yq&Xcw*t?p^z$^vU%kBd^q$aZg$XASYy$rkx#~CvVs$]dZ&lB^kU(l}X*cEYj[&]rT$PDwVs$[dZ&X5X~h&Vkc&k6|~(Zl%]GY~a&`Wg&~7~y&yZ&b9YT]&Yck&^GZ~a&aWg&sARTl)dv}(VCsxv*]sq'yLt|c2XS]#d9t|c2XS]#SQ#u|c2WS]#{Lu|c2WS]#TQ#t|c2XS]#!k^g^#vpwR#vS;tua(_}X|mbB#]qYV#rUeAVb&fj0ZpY[Wm#$XVvDnjQ0oq,~z+ko`xYj#%Tkc3!cz@bd*kTbdre%&!!]i~6{SIoTWYtv`$'`}s(Tkc3mgj#oT=e{RYTd*(diW:XVvDRzU#Zmd#_rYsQZ+)hTkK]qYV#ig.Vm}#]`_{nS,*lo}]#a]mh#ShHm^P$w][a{P-+pZbo#ewPz#nXm)ykq'_vVPqZR#,tutQ$icd]$hgk'mn>]l|XZe>-xaXd$m}vn$Urx*`j}%}hzedZS#.|{ku$qiZQ%bch#~pU$wRqjeY/"),
(rowData% "e4S#e$VEQ#Gx5',f4-']73,y5+3p8-!^7!-T:`#*q80n$h;O~#U:a#){<ECi;V%t#`>-K|<FDs?,Ga>.LWABAt?+HkBT#-XAAB~Cw#V%lBS#.cER#HPDz#Z#X5a#^$k62*]Gp#V$~74$b9#o$^G1p$iD&`&oO%a&Y<U$u%SQ#V$t%aGR$<TQ#U$u%qO&`&!{jTv$W}ek$U$m#ZwUi/#m}vn$ScRY$3&w}f{#$icd]$~vnv#=)sUiS%%ewPz#z[[e#--uQfu#&a]mh#lo}]#Q#f$VSom/']qYV#hTkK2W$X]cU-(XVvDdiW:a$h$o^XX3)Tkc3`}s(:)m}St$*!!8&cgPf$+`}s(Tkc38(X|Pf$,diW:XVvD46Tvp{$-hTkK]qYV#Dc%Zwk_3.lo}]#a]mh#IR$VuY[-"),
(rowData% "e4eHr]#VEwx#mP$x5ce#xBf4dHs]#]7RS$ea#y5be#yBp8i<yI^7zJu4T:`+qb$q8vw#S/h;fc#wQ$U:tX$rR#{<WAq3i;SG^F`>p4Z6|<jS&xQ's?Q8m(a>q4Y6WAp4j&t?R8l(kBj,^,XAq4k&~Cv#r(lBk,_,cEuk)z]$PDw#s(}7UX#Yt#a9_]#t<oHW&Pa$W<kY$h[#j=ss&Xo&SJ^}(nc%qHx^#^/u:Vc$|_#TJ[T#]m#|Ele+_.SQ#me+^.sHRc#pR$VJkR*cu#TQ#le+_.!muff&hZST&]q$yCsmY_y/#}ZeW&dooq%}=y;]zwxQ&$yoQu%`T]`%o>_S$oRSmj,%uTnc%[ix|$b0o]#Zj^pc(&qiZQ%W}ek$WR$mT$}|{`_0'm}vn$ScRY$[l%TOmkvxW4(icd]$~vnv#[g#l4Prw[h))ewPz#z[[e#[g&nl&V|wWaA*a]mh#vpwR#`%l/Zl~ag#+]qYV#rUeAa%W-aZuzZ#,XVvDnjQ0V*r'P[uQP#-Tkc3!s*k%kq|b?.!!mm)WV$uSRQWI"),
(rowData% "e4)e$VE1%x53R#f4=!]79Fy5K3p8=R#^7Of#T:l#!q8>Q#h;=1U:2A{<K5i;a#S#`>9E|<L6s?V#Y#a>:FWA$)t?P%NkB*)XA#*~C0%lB)*cE2&PD/&X5Fd$k6H!]Gl#e$l68?~7i#B^G~##u:]#BX<Ce#TJ9U$b@U&.SQ#V&-aGm%b$VJ:V$TQ#U&.!uTnc%[ix|$9a$ZV{n-#qiZQ%W}ek$OR#eWiQ)$m}vn$ScRY$d#4crv[)%icd]$~vnv#l#5yVvU*&ewPz#z[[e#OQ#eWiQ)'a]mh#vpwR#-Q#cbS['(]qYV#rUeA6h#aunp))XVvDnjQ041R]ri$*Tkc3!o#5ctie*+!!R%FT^Wn1,!Tkc3(!wpj<-njQ0XVvD(&P[{B.rUeA]qYV#$*aikI"),
(rowData% "e4'y#VE1%x5-Jf49#]77By5C1p8[#F^7G`#T:?!q8#Ch;K&U:<d#{<E3i;L%`>5A|<F4s?X#U#a>6BWA$'t?X%HkB('XA#(~C.%lB'(cE2&PD-&X5@v#k6>$]G[#u#l64;~7_#@^Gp#%c9_##u:&e#qHb#b#b@`&0SQ#a&/aG}$p#sHc#c#TQ#`&0!uTnc%[ix|$7u#i~Z|*#qiZQ%W}ek$EH{cZi'$m}vn$ScRY$Y#2i[RW(%icd]$~vnv#S$;P]Tj,&ewPz#z[[e#AC__h{&'a]mh#vpwR#1`#_oXt((]qYV#rUeA(7PT_c$)XVvDnjQ02/yssZ$*Tkc3!m#5uip[*+!!Z%Bmn[i2,!Tkc3&!Zfq3-njQ0XVvD($e}{9.rUeA]qYV#&*sbjJ"),
(rowData% "e4P)t#VEe%o&x5y)v&f4a$_0]7u,u&y5x)w&p8_%{%^7v&_$T:[#q-q8|*Y#h;<_'U:|,f${<x(]%i;;^'`>9<|<h:Y<s?=*a>:;WA9't?>)kB//XA:(~C%1lB00cEi@Y/PD&2}7|'S)a9o'p$oH0u+zE|Ck*Y5`+h.nO_M}%qHd'p#u:Z.Y+RQ#t({,l=cA}8SQ#bA|8sHV'S*TQ#XHR.qO^M|%!muff&hZST&e,y$]jplW##}ZeW&dooq%Z,g+_q^~f#$yoQu%`T]`%{$m+aTP}R#%uTnc%[ix|$h#Z(RsqZA&qiZQ%W}ek$Y,g,Xz|cj#'m}vn$ScRY$b,w$a}yiV#(icd]$~vnv#d)Q$irllG)ewPz#z[[e#Q;n;}YUzu%*a]mh#vpwR#%3qp_|#+]qYV#rUeA&/ojri#,XVvDnjQ0,)a[x_#-Tkc3!,#y|fS#.!!m@x.uYpZd%"),
(rowData% "e4''VE.$x5#%f4((]7Z%Iy5$&p86A^7V#V#T:F3q85Bh;L&U:E4{<<g#i;K%`>%N|<E!s?3Ba>G3WA[#Dt?K^#kB3$XA)?~C1&lB%v#cE-#PD2%i=,f#{>>!eKGg#|>0;`@_#>fKl##sAe#%VC8u#yLz#p#Q8`&-SQ#a&.iKe$d#{L{#q#TQ#`&-!XVvDnjQ0(%P[{B#Tkc3!&$aog.$!!]%EsZis2%!Tkc3k#6oZxQ*&njQ0XVvD20yssZ$'rUeA]qYV#(8PT_c$(vpwR#a]mh#1c#kwd~()z[[e#ewPz#INPQqZ(*~vnv#icd]$Y#0VroS(+ScRY$m}vn$W$;_|Z{,,W}ek$qiZQ%;=co{P&-[ix|$uTnc%5r#q^ur*.`T]`%yoQu%&'w|]@")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo48
