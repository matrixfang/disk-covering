import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo64
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "*2mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8m$}$~$!#$%&'()d#f#h#j#l#n#p#*+d#,d#-d#.d#cCcCcCcCcCcC/01o<p#s#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "!2!#mX`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$TiSRY)!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#0d#1PBPBPBPBPBPBPBPB") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "+1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$`%!#$%&'d#f#h#j#l#()d#*d#+d#,-.q2e#g#/j#V-V-XI}H}H}H}H0tCw#z#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "(*TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)]e}ns8Z$!#$d#f#%&d#'d#(d#q2q2)c1j#m#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% ",*TiSRY)kjSRY)k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8q%!#$%d#f#h#&'d#(d#q2q2q2)Q0k#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "!.!TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$]e}ns8TiSRY)|[`xT$wZ`xT$Y[`xT$k[`xT$!#$%&'(d#f#h#j#l#)q2q2*V-+f#,d#-d#P>w=w=") (by decide +kernel)
def fs : List Pattern := [[[4,5,15],[5,6,15],[9,10,17],[13,2,20],[15,17,20]],
[[2,3,14],[3,4,14],[12,0,20],[16,7,15],[14,15,20]],
[[0,1,13],[2,3,13],[7,8,16],[12,0,18],[17,18,16]],
[[2,3,13],[10,11,17],[0,13,18],[7,16,19],[17,18,19]],
[[2,3,13],[4,5,14],[0,13,19],[7,16,20],[14,20,19]],
[[0,1,13],[2,3,13],[3,4,14],[10,11,18],[14,15,18]],
[[0,1,13],[2,3,13],[3,4,14],[17,10,20],[13,14,20]],
[[0,1,13],[2,3,13],[5,6,15],[10,11,17],[8,17,16],[15,7,16]],
[[0,1,13],[2,3,13],[4,5,15],[9,10,17],[15,7,16],[8,17,16]],
[[0,1,13],[2,3,13],[6,7,15],[11,12,17],[15,9,16],[10,17,16]]]
def ts : List Trace := [DiskCover.Shared.path75,
path0,
DiskCover.Shared.path68,
DiskCover.Shared.path68,
path1,
path2,
DiskCover.Shared.path73,
path3,
path4,
path5]
def db : List (List Row) := [(rowData% "e4''VE*$x5#'f4((]7P$Ky5$(p8<C^7FV#T:s#2q8;Dh;F<U:3B{<8Di;E:`>>N|<l#&s?!T#a>=MWAr#>t?!S#kB7#XA-C~C+&lB9~$cE)#PD,%s:`#Q#V<2;RJP#m#W<19j=V#GSJEa#sAP$(VCP#R%yL~$W%Q8t$+SQ#u$,VJ+|${LP%X%TQ#t$+!XVvDnjQ0$%sPz3#Tkc3!&!Zfq3$!!R$ETrxg,%!Tkc3a#4P^g{(&njQ0XVvDX#T#]zTv)'rUeA]qYV#4]#{~ed((vpwR#a]mh#/]#_Uw_()z[[e#ewPz#OR#eWiQ)*~vnv#icd]$=(TVP~$+ScRY$m}vn$r#7]uku*,W}ek$qiZQ%CEmxaZ'-[ix|$uTnc%Cz$erum0.`T]`%yoQu%$'uUj@"),
(rowData% "e4+FVE9!x5#]#f4r#E]7n#Hy5$[#p8O#^7$MT:C5q86Mh;M7U:e#U#{<;Gi;N8`>V#^#|<<Hs?$)a>Z%T#WA*)t?#*kB.%XA)*~C0&lB-&cE3{$PD/%}7m#(a9#BoHj#Gb9>0t:Ak#pH&x#{ELz$Z5}#!RQ#x${$~>`&,UJa&+sHg#q$VJ`&,TQ#y$z$!qiZQ%W}ek$CFmxaZ'#m}vn$ScRY$t#8g}s~*$icd]$~vnv#l#5yVvU*%ewPz#z[[e#MOVmor(&a]mh#vpwR#/b#Ty}y(']qYV#rUeA8l#m_bX*(XVvDnjQ041R]ri$)Tkc3!q#7RPpq**!!]%LsZis2+!Tkc3(!wpj<,njQ0XVvD&&osZ=-rUeA]qYV#$*aikI.vpwR#a]mh#Aw$axTY0"),
(rowData% "e4Y,l3VEi)[0x5W%p#f4e*x1]7f#l$y5u%:p8>S$^7y#c#T:Z%t-q8e/k.h;Z-z,U:Y%u-{<Z3Y&i;Y-{,`>X8mA|<Y3Z&s?e%c+a>U+_&WAc'_.t?^5z#kBn#T/XAb'^.~C~)],lBo#S/cE|3r%PDP*[,X5R1T*k6=X#]Gd0[+~73Z#b9Q0f,^Ge0]+}>Q/zEa@y1f)gKv$cM|Ee,P4[5[/c;^Nw$bM_Nv$cMiKw$bM!k^g^#vpwR#p$xA]v`Ti%#]qYV#rUeA]'j3y~xe|#$XVvDnjQ0_$S$q`aU1%Tkc3!g$Acmlr.&!!o2F{yvix#'`}s(Tkc3P*JmeXpG(diW:XVvDP(q(wy[QO)hTkK]qYV#}&wEcRj_~%*lo}]#a]mh#p'q/g}}Wn#+pZbo#ewPz#z/c,agw~z#,tutQ$icd]$Q)FiP_{E-xaXd$m}vn$`(v${]nYE.|{ku$qiZQ%|+~/]zcSz#"),
(rowData% "e4U2pGVEc.S'x5[#;f4i$n%]7/d#y5]#<p8:I^7J8T:w$`,q8q;y0h;c*Y*U:v$a,{<g.S%i;b*Z*`>i2X<|<f.T%s?q+y)a>x2a+WAa&y-t?p+x)kB[*_/XA`&x-~CS)y%lBr#v)cEb.T'PD]&j2}7;Na9Y<~/]Gu<R/UCP,f'hDw$q.xLv.Y)Z5m/aK_Gt<Q/]NX/^>~>2hEpO1iE{Lw.Z)_NW/_>qO2hE!k^g^#vpwR#r%tLVe{mr&#]qYV#rUeA]#Y&kwof7$XVvDnjQ0NIwi_^(%Tkc3!c#3VysV)&!!i>i&izihX%'`}s(Tkc3k'V$gslX@(diW:XVvDT&V']zjZC)hTkK]qYV#R&]?R_^r[%*lo}]#a]mh#W)Z3uiyiR$+pZbo#ewPz#`'P&_nywC,tutQ$icd]$l.e#}P}^c#-xaXd$m}vn$v*|%V`WQS#.|{ku$qiZQ%U*f-usT^j#"),
(rowData% "e4X&U#VE(<x5$#f4$$]7$#y5#$p8!$^7!$T:FLq8MX#h;(>U:;${<*P#i;Y#9`>`#H|<)Os?=@a>S#~#WAE,t?>?kBC)XAF+~C77lBD*cE';PD88}7#!a9NY#]GKZ#t:+MW<T#%pHIR#Z5Y&T#_GLY#oO_%(~>e$X#SQ#d$W#sHJQ#TQ#e$X#qO^%'!!!_&;ybTU8#!Tkc3&!Zfq3%rUeA]qYV#!&TPx2&vpwR#k^g^#)T$ZmUm,'z[[e#oxyo#5@mku|%(~vnv#sd^R$Q#8mn[v')ScRY$w~pd$h#)q`~s)*W}ek${jTv$p#`#Tbi{,+[ix|$PVhX%)5_Q{a$,`T]`%Tqzj%$3wZb~#-dooq%X]_|%./k^uP$.hZST&]wq_&2%ie[t#"),
(rowData% "e4@{#VEd#%x5$(f4'!]7#*y5''p8-$^7#'T:n#%q8Y#S$h;G.U:'S%{<C)i;H-`>77|<D*s?);a>88WA.It?*<kBP%+XA-J~CT#.lB#R#cEe#&PDU#X$X59z#k6&!]G6{#~7&#b92}#^G5z#c9V#&u:u#X%qHz$[%WC|$GjD$d$^N{$]%sH{$]%_Nz$[%!PVhX%[ix|$Ew#mngR,#qiZQ%W}ek$%(RmfB$m}vn$ScRY$)$kv|I%icd]$~vnv#/%yRti#&ewPz#pZbo#x$W$iVsZ4'a]mh#lo}]#Mv${`X{0(]qYV#hTkK&5Z~WZ$)XVvDdiW:./k^uP$*Tkc3`}s(0%{Yck#+!!6/]zrZ$,`}s(Tkc3s$@si{v/-diW:XVvDR#_#crUf*.hTkK]qYV#0]$Tznj-"),
(rowData% "e4E}#VEIAx5'.f4-']75.y5-7p83#^7!1T:b#=q8$h$h;K+U:g#U${<;;i;L,`>)?|<<<s?*Aa>*@WA@=t?)BkB}$y#XA?>~CV#(lBG{#cEJBPDU#'X5R#v#k64,]Gd#m#~76&b9!c$^G5f$c92*u:%s$qH-z$WCU$t%SQ#V$u%aGy#JsH.{$TQ#U$t%!{jTv$W}ek$n#]#__{h,#m}vn$ScRY$3(yns}#$icd]$~vnv#A+sqhh%%ewPz#z[[e#33qjpp$&a]mh#lo}]#`#U%VbX[3']qYV#hTkK<`$RVW~-(XVvDdiW:21cQsd$)Tkc3`}s(4%VpT}#*!!2#PrXu#+`}s(Tkc38&aVv`$,diW:XVvD_$g$guYy2-hTkK]qYV#0R$cVxe,.lo}]#a]mh#-<yoWV%"),
(rowData% "e4r%k#VE!l$T:v#v#q8s%j#h;1r$U:w#w#{<:l#i;Bo#`>m#Y#|<3}#s?a%s#a>`#q#cE!m$PDS&f#X5s%j#]Gr%k#b9r%k#^Gs%j#X<1T#k='1TJ8CjDT&g#zLS&f#c@`%r#{LT&g#iKC.WJ7DQ?-7jKD-!sd^R$tutQ$r%Q#ilY|5&XVvDYh^D{#b%V~PP6'Tkc3U|y2g#KyR^{*(!!Z#$mho[()U|y2Tkc3Z#Dmyb_)*Yh^DXVvDP$e%iW~c6.tutQ$sd^R$S&V#Z`{t7"),
(rowData% "e4g$_%VEj$@T:S&g#q8f$^%s?`#p#a>_%t#WA3z#t?o#]#kBBr#XA:m#~C{#x#lB1u$cEk$?PDz#y#X5f$^%]Gg$_%b9g$_%^Gf$^%u:T&f#TJS&g#tA'0WC1Q#zL8DVJT&f#P?^%u#iKE/d@/6|L7CjKF0!_rt`%`T]`%%}%}~R`6&sd^R$tutQ$j(v#wsSPE*XVvDYh^D}#f%Z{|g6+Tkc3U|y2]#?Rq{]),!!Z#'mho[(-U|y2Tkc3k#LP}V_+.Yh^DXVvD@Z#uuXT)"),
(rowData% "e4a=[7VET._?T:q7].q8`=]7h;k.s7U:p7[.{<S>ZCi;j.r7WA$!kBW:W+XA_5lA~CS2t3lBZ:c%cEx$Y7PDk1y/X5`=]7]Ga=[7b9a=[7^G`=]7k=T>YCTJS>ZCjD:{%|EY+S*zLq*X&VJT>YCuA`5mAiKr*m#YC#u'|Lp*W&jKs*l#!!!eIR*]|Zkc&&lo}]#k^g^#n'iCVScRu%'pZbo#oxyo#U+g+ePhlf#(tutQ$sd^R$nJg-wfQ}q&+[ix|$PVhX%$!Wl],,`T]`%_rt`%x&tJm{urj&-dooq%c^Xr%V*b0manzw#.hZST&gxkT&q.`)svPan#")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo64
