import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo64
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "*2mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8m$}$~$!#$%&'()d#f#h#j#l#n#p#*+d#,d#-d#.d#cCcCcCcCcCcC/01o<p#s#")
private noncomputable def path1 := certify_kernel% (routeData% "!2!#mX`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$TiSRY)!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#0d#1PBPBPBPBPBPBPBPB")
private noncomputable def path2 := certify_kernel% (routeData% "+1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$`%!#$%&'d#f#h#j#l#()d#*d#+d#,-.q2e#g#/j#V-V-XI}H}H}H}H0tCw#z#")
private noncomputable def path3 := certify_kernel% (routeData% "(*TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)]e}ns8Z$!#$d#f#%&d#'d#(d#q2q2)c1j#m#")
private noncomputable def path4 := certify_kernel% (routeData% ",*TiSRY)kjSRY)k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8q%!#$%d#f#h#&'d#(d#q2q2q2)Q0k#")
private noncomputable def path5 := certify_kernel% (routeData% "!.!TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$]e}ns8TiSRY)|[`xT$wZ`xT$Y[`xT$k[`xT$!#$%&'(d#f#h#j#l#)q2q2*V-+f#,d#-d#P>w=w=")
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
private noncomputable def ts : List Trace := [DiskCover.Shared.path75,
path0,
DiskCover.Shared.path68,
DiskCover.Shared.path68,
path1,
path2,
DiskCover.Shared.path73,
path3,
path4,
path5]
private noncomputable def db : List (List Row) := [(rowData% "e4''VE*$x5#'f4((]7P$Ky5$(p8<C^7FV#T:s#2q8;Dh;F<U:3B{<8Di;E:`>>N|<l#&s?!T#a>=MWAr#>t?!S#kB7#XA-C~C+&lB9~$cE)#PD,%s:`#Q#V<2;RJP#m#W<19j=V#GSJEa#sAP$(VCP#R%yL~$W%Q8t$+SQ#u$,VJ+|${LP%X%TQ#t$+!XVvDnjQ0$%sPz3#Tkc3!&!Zfq3$!!R$ETrxg,%!Tkc3a#4P^g{(&njQ0XVvDX#T#]zTv)'rUeA]qYV#4]#{~ed((vpwR#a]mh#/]#_Uw_()z[[e#ewPz#OR#eWiQ)*~vnv#icd]$=(TVP~$+ScRY$m}vn$r#7]uku*,W}ek$qiZQ%CEmxaZ'-[ix|$uTnc%Cz$erum0.`T]`%yoQu%$'uUj@"),
(rowData% "e4+FVE9!x5#]#f4r#E]7n#Hy5$[#p8O#^7$MT:C5q86Mh;M7U:e#U#{<;Gi;N8`>V#^#|<<Hs?$)a>Z%T#WA*)t?#*kB.%XA)*~C0&lB-&cE3{$PD/%}7m#(a9#BoHj#Gb9>0t:Ak#pH&x#{ELz$Z5}#!RQ#x${$~>`&,UJa&+sHg#q$VJ`&,TQ#y$z$!qiZQ%W}ek$CFmxaZ'#m}vn$ScRY$t#8g}s~*$icd]$~vnv#l#5yVvU*%ewPz#z[[e#MOVmor(&a]mh#vpwR#/b#Ty}y(']qYV#rUeA8l#m_bX*(XVvDnjQ041R]ri$)Tkc3!q#7RPpq**!!]%LsZis2+!Tkc3(!wpj<,njQ0XVvD&&osZ=-rUeA]qYV#$*aikI.vpwR#a]mh#Aw$axTY0"),
(rowData% "e4Y,l3VEi)[0x5W%p#f4e*x1]7f#l$y5u%:p8>S$^7y#c#T:Z%t-q8e/k.h;Z-z,U:Y%u-{<Z3Y&i;Y-{,`>X8mA|<Y3Z&s?e%c+a>U+_&WAc'_.t?^5z#kBn#T/XAb'^.~C~)],lBo#S/cE|3r%PDP*[,X5R1T*k6=X#]Gd0[+~73Z#b9Q0f,^Ge0]+}>Q/zEa@y1f)gKv$cM|Ee,P4[5[/c;^Nw$bM_Nv$cMiKw$bM!k^g^#vpwR#p$xA]v`Ti%#]qYV#rUeA]'j3y~xe|#$XVvDnjQ0_$S$q`aU1%Tkc3!g$Acmlr.&!!o2F{yvix#'`}s(Tkc3P*JmeXpG(diW:XVvDP(q(wy[QO)hTkK]qYV#}&wEcRj_~%*lo}]#a]mh#p'q/g}}Wn#+pZbo#ewPz#z/c,agw~z#,tutQ$icd]$Q)FiP_{E-xaXd$m}vn$`(v${]nYE.|{ku$qiZQ%|+~/]zcSz#"),
(rowData% "e4U2pGVEc.S'x5[#;f4i$n%]7/d#y5]#<p8:I^7J8T:w$`,q8q;y0h;c*Y*U:v$a,{<g.S%i;b*Z*`>i2X<|<f.T%s?q+y)a>x2a+WAa&y-t?p+x)kB[*_/XA`&x-~CS)y%lBr#v)cEb.T'PD]&j2}7;Na9Y<~/]Gu<R/UCP,f'hDw$q.xLv.Y)Z5m/aK_Gt<Q/]NX/^>~>2hEpO1iE{Lw.Z)_NW/_>qO2hE!k^g^#vpwR#r%tLVe{mr&#]qYV#rUeA]#Y&kwof7$XVvDnjQ0NIwi_^(%Tkc3!c#3VysV)&!!i>i&izihX%'`}s(Tkc3k'V$gslX@(diW:XVvDT&V']zjZC)hTkK]qYV#R&]?R_^r[%*lo}]#a]mh#W)Z3uiyiR$+pZbo#ewPz#`'P&_nywC,tutQ$icd]$l.e#}P}^c#-xaXd$m}vn$v*|%V`WQS#.|{ku$qiZQ%U*f-usT^j#"),
(rowData% "e4X&U#VE(<x5$#f4$$]7$#y5#$p8!$^7!$T:FLq8MX#h;(>U:;${<*P#i;Y#9`>`#H|<)Os?=@a>S#~#WAE,t?>?kBC)XAF+~C77lBD*cE';PD88}7#!a9NY#]GKZ#t:+MW<T#%pHIR#Z5Y&T#_GLY#oO_%(~>e$X#SQ#d$W#sHJQ#TQ#e$X#qO^%'!!!_&;ybTU8#!Tkc3&!Zfq3%rUeA]qYV#!&TPx2&vpwR#k^g^#)T$ZmUm,'z[[e#oxyo#5@mku|%(~vnv#sd^R$Q#8mn[v')ScRY$w~pd$h#)q`~s)*W}ek${jTv$p#`#Tbi{,+[ix|$PVhX%)5_Q{a$,`T]`%Tqzj%$3wZb~#-dooq%X]_|%./k^uP$.hZST&]wq_&2%ie[t#"),
(rowData% "e4@{#VEd#%x5$(f4'!]7#*y5''p8-$^7#'T:n#%q8Y#S$h;G.U:'S%{<C)i;H-`>77|<D*s?);a>88WA.It?*<kBP%+XA-J~CT#.lB#R#cEe#&PDU#X$X59z#k6&!]G6{#~7&#b92}#^G5z#c9V#&u:u#X%qHz$[%WC|$GjD$d$^N{$]%sH{$]%_Nz$[%!PVhX%[ix|$Ew#mngR,#qiZQ%W}ek$%(RmfB$m}vn$ScRY$)$kv|I%icd]$~vnv#/%yRti#&ewPz#pZbo#x$W$iVsZ4'a]mh#lo}]#Mv${`X{0(]qYV#hTkK&5Z~WZ$)XVvDdiW:./k^uP$*Tkc3`}s(0%{Yck#+!!6/]zrZ$,`}s(Tkc3s$@si{v/-diW:XVvDR#_#crUf*.hTkK]qYV#0]$Tznj-"),
(rowData% "e4E}#VEIAx5'.f4-']75.y5-7p83#^7!1T:b#=q8$h$h;K+U:g#U${<;;i;L,`>)?|<<<s?*Aa>*@WA@=t?)BkB}$y#XA?>~CV#(lBG{#cEJBPDU#'X5R#v#k64,]Gd#m#~76&b9!c$^G5f$c92*u:%s$qH-z$WCU$t%SQ#V$u%aGy#JsH.{$TQ#U$t%!{jTv$W}ek$n#]#__{h,#m}vn$ScRY$3(yns}#$icd]$~vnv#A+sqhh%%ewPz#z[[e#33qjpp$&a]mh#lo}]#`#U%VbX[3']qYV#hTkK<`$RVW~-(XVvDdiW:21cQsd$)Tkc3`}s(4%VpT}#*!!2#PrXu#+`}s(Tkc38&aVv`$,diW:XVvD_$g$guYy2-hTkK]qYV#0R$cVxe,.lo}]#a]mh#-<yoWV%"),
(rowData% "e4r%k#VE!l$T:v#v#q8s%j#h;1r$U:w#w#{<:l#i;Bo#`>m#Y#|<3}#s?a%s#a>`#q#cE!m$PDS&f#X5s%j#]Gr%k#b9r%k#^Gs%j#X<1T#k='1TJ8CjDT&g#zLS&f#c@`%r#{LT&g#iKC.WJ7DQ?-7jKD-!sd^R$tutQ$r%Q#ilY|5&XVvDYh^D{#b%V~PP6'Tkc3U|y2g#KyR^{*(!!Z#$mho[()U|y2Tkc3Z#Dmyb_)*Yh^DXVvDP$e%iW~c6.tutQ$sd^R$S&V#Z`{t7"),
(rowData% "e4g$_%VEj$@T:S&g#q8f$^%s?`#p#a>_%t#WA3z#t?o#]#kBBr#XA:m#~C{#x#lB1u$cEk$?PDz#y#X5f$^%]Gg$_%b9g$_%^Gf$^%u:T&f#TJS&g#tA'0WC1Q#zL8DVJT&f#P?^%u#iKE/d@/6|L7CjKF0!_rt`%`T]`%%}%}~R`6&sd^R$tutQ$j(v#wsSPE*XVvDYh^D}#f%Z{|g6+Tkc3U|y2]#?Rq{]),!!Z#'mho[(-U|y2Tkc3k#LP}V_+.Yh^DXVvD@Z#uuXT)"),
(rowData% "e4a=[7VET._?T:q7].q8`=]7h;k.s7U:p7[.{<S>ZCi;j.r7WA$!kBW:W+XA_5lA~CS2t3lBZ:c%cEx$Y7PDk1y/X5`=]7]Ga=[7b9a=[7^G`=]7k=T>YCTJS>ZCjD:{%|EY+S*zLq*X&VJT>YCuA`5mAiKr*m#YC#u'|Lp*W&jKs*l#!!!eIR*]|Zkc&&lo}]#k^g^#n'iCVScRu%'pZbo#oxyo#U+g+ePhlf#(tutQ$sd^R$nJg-wfQ}q&+[ix|$PVhX%$!Wl],,`T]`%_rt`%x&tJm{urj&-dooq%c^Xr%V*b0manzw#.hZST&gxkT&q.`)svPan#")]
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := rimExcludeAll_kernel% (13) (21) (fs) (ts) (db)
end DiskCover.FaceProjection.Rim13Geo64
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo80
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "..mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)]e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)e&!#$%&'d#f#h#j#l#(q2q2q2)*+q2e#g#,m#V-V-w@m@-")
private noncomputable def path1 := certify_kernel% (routeData% ".-TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8e&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,")
private noncomputable def path2 := certify_kernel% (routeData% "$.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+d#,d#-]?h#k#n#q#t#w#z#}#")
private noncomputable def path3 := certify_kernel% (routeData% "!.!~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$]e}ns8mX`xT$!#$%&'()*+,d#f#h#j#l#n#p#r#t#-w=w=w=w=w=w=w=w=w=")
private noncomputable def path4 := certify_kernel% (routeData% "'1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$x#!#d#$%d#&d#'d#(d#)d#*d#+d#,-.w=e#g#/j#V-V-XI0[Is#v#y#|#P$S$")
private noncomputable def path5 := certify_kernel% (routeData% "'2mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8h#x#y#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#.d#cCcCcC/01t@m#p#s#v#y#")
private noncomputable def path6 := certify_kernel% (routeData% ")1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$l$!#$%d#f#h#&'d#(d#)d#*d#+d#,-.]8e#g#/j#V-V-XI}H}H0hFu#x#{#~#")
private noncomputable def path7 := certify_kernel% (routeData% "*.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT${wxTf6}$!#$%&'()d#f#h#j#l#n#p#*+d#,d#w=w=w=w=w=w=w=-p5o#")
def fs : List Pattern := [[[0,1,13],[2,3,13],[3,4,14],[5,6,14],[8,9,16],[11,18,16]],
[[2,3,13],[4,5,15],[7,8,16],[0,13,20],[15,6,16],[14,15,20]],
[[2,3,14],[5,6,15],[8,9,18],[11,0,19],[14,4,15],[18,10,19]],
[[0,1,13],[3,4,14],[5,6,16],[8,10,17],[13,2,14],[16,7,17]],
[[2,3,13],[0,13,18],[11,18,17],[9,17,16],[7,16,19],[5,15,19]],
[[5,6,16],[0,20,19],[11,19,18],[9,18,17],[7,17,16],[13,3,20]],
[[0,1,13],[1,2,13],[10,11,18],[11,12,18],[14,4,20],[13,20,18]],
[[0,1,13],[2,3,13],[3,4,14],[12,0,19],[15,6,20],[19,14,20]],
[[0,1,13],[2,3,13],[9,10,17],[6,16,20],[16,8,17],[13,14,20]],
[[2,3,13],[3,4,14],[7,8,15],[11,12,18],[0,13,18],[14,6,15]],
[[4,5,14],[7,8,16],[0,13,18],[11,18,17],[9,17,16],[3,14,13]],
[[6,7,15],[9,10,17],[0,13,18],[11,18,17],[5,15,14],[3,14,13]],
[[2,3,14],[5,6,15],[8,9,17],[10,11,12],[12,0,18],[10,18,17],[4,15,14]]]
private noncomputable def ts : List Trace := [path0,
path1,
path2,
path3,
DiskCover.Shared.path68,
path4,
path5,
DiskCover.Shared.path67,
DiskCover.Shared.path64,
DiskCover.Shared.path76,
path6,
DiskCover.Shared.path73,
path7]
private noncomputable def db : List (List Row) := [(rowData% "e4}%v#VE5k#x5]#'f4?e#]7]#>y5f#>p8/m#^7`#+T::]#q8f#Bh;-m#U:IS#{<Y#Ni;)[#`>f#J|<F[&s?Y#Ma>g#IcE6j#PDZ#NX5^%4k6,7]GT%&~7&3b9P%8^GS%%c9Y#t$u:2)qHJ}$Y<61l=6_%rHI|$c@Z#NiKY#MlDY#MjKZ#N!gxkT&hZST&i%-ayuz0#c^Xr%dooq%>_#}`ya)$_rt`%`T]`%+Z#klW](%ZWb}$[ix|$n#c#}TSh,&{jTv$|{ku$M}#iwjl,'w~pd$xaXd$U#:yWs^((sd^R$tutQ$b#/wz|^))oxyo#pZbo#Ab%mxUz0*k^g^#lo}]#.v#sRVt*.!!o#={ccg*"),
(rowData% "e4uLo)VES$m)T:Z#i0q8S1}&h;v#o'U:Y'f${<W-q)i;j(n+`>^*{'|<Y)j3s?z(3a>X&U(WA[.~$t?V0W,kB[*Q*XA].P%~Ct$W,lB]*R*cET$l)PDu$X,a9T1|&]GS1}&t:P&Q.W<c*P&SJb.R*}>V&,a@Y)k,gKT%t,[5tLn)`GT1|&SQ#q=m.VJ^1n6m=c4y+iKS%u,WJq=m.UQ#p=l.!]wq_&hZST&qJ]1eyQ{t&&qiZQ%|{ku$x/g5RjhXn$'m}vn$xaXd$Q)X%sZpVI(icd]$tutQ$r3|#w{de}#)ewPz#pZbo#h1n-m}WbV$*a]mh#lo}]#r$h(oyqwE+]qYV#hTkKy#W/oshcf#,XVvDdiW:P&Q'{ymmB-Tkc3`}s(g'U${f[u?.!!y&k$kRoP;"),
(rowData% "x5?`$f4Z&V#]7P$~$y5@a$p8R#G^7&c#T:y#%q8Oc#h;q#BU:l#L{<Dc#i;b#)`>N]%|<d%p#s?U$_%a>M[%WAQ#Jt?)h#kBx#$XAP#f#~Ch#`#lBi#O}7S$m#a9#;oHV$Q#W</9j=q$0SJb$,a@_$t#sA$>]N`$X#jDi#a#[5Y&U#pOq$+sHU$R#w:-GVJc$+`Na$W#YC2NrOp$,#Tkc3^rf.k%Y#T`z|4$!!o$?{}pm/%^rf.Tkc3V#<gYnf(&b^y?XVvDJ_#uuXQ*'fx]Q#]qYV#&m#Ppf[*(jdpc#a]mh#?Z#V|WS))n~Su#ewPz#f$k#cn[P1*rjgW$icd]$S%$_hxu1+vUzi$m}vn$Y#?ca}R),zp^{$qiZQ%Id#y`wk*-~[q^%uTnc%!`$RpUQ."),
(rowData% "e4P$~$VE<V$x5R#Gf4&c#]7y#%y5Oc#p8s#B^7l#LT:Dc#q8d#)h;'}%U:d%p#{<9]#i;KY#`>j#N|<(t#s?|#5a>Fl#~Ct#r#lBX&U#cE;U$PDu#s#X5S$m#k6#;]GV$Q#b9/9t:q$0pHb$,X<R#r$k=4:gKd#Z$b@}#6WCW&V#zLZ$j#aGU$R#R8-GsHc$+jKe#Y$Q?F@|LY$k#!!!k$IouVX/#^rf.Tkc3V#<gYnf($b^y?XVvDJ_#uuXQ*%fx]Q#]qYV#(m#RhY[*&jdpc#a]mh#AZ#qS[W)'n~Su#ewPz#j%]$uu~l7(rjgW$icd]$d#$udRa))vUzi$m}vn$d#Guonf**zp^{$qiZQ%W#Q$VRzR.-dooq%Zhlv%c$x$iqQx4.hZST&_SPY&Z#3gouc("),
(rowData% "e4d#j$VEX#;x5'#f4,/]7#'y5($p8&%^7&$T:6l#q8s%X$h;_$OU:5m#{<X#1i;9V#`>c#Z#|<W#2s?P#La>j#2WA7R$t?OKkB-i#XAl#^#~CW$@lB.h#cEW#<PD!Y$}7#&a9v%S$]Gy%P$Y5Z#y$^Gx%~#[No$IiDX$k#]Nn$JyL8d$tAT$CzL7e$hKl#p#P?*j#iKm#q#qOt#'[<t#'rOu#(!k^g^#vpwR#-U%adX{1#]qYV#rUeA&1qRWr#$XVvDnjQ0&%osZ=%Tkc3!*#]rmJ&!!X&<gm]e7'`}s(Tkc3y#>sUox+(diW:XVvD@FZbfV')hTkK]qYV#,k#ZrcP**lo}]#a]mh#;]#Xxp}(+pZbo#ewPz#f#V#kmZd+,tutQ$icd]$x#,cqii+-xaXd$m}vn$z#IoZin,.|{ku$qiZQ%W#n#}gk],"),
(rowData% "e4l$n#VEDQ#x5#!f4!)]7#!y5$!p8!#^7$!T:/W#q8a&'h;g#~#U:0X#{<D9i;&J`>o#.|<AP#s?]#.a>S#P#WA>}#t?[#-kB:a#XA|#/~Cf#m#lB9`#cECR#PDS#x#V<j#V#i=#7eKm#?Y5m$w#QQ#`&*nOs#~#iDk$.oOr#P$]NG[$tAa#n#^NH]$zLW$=P?;[#{LX$>iKl#@f9`&*UQ#a&)!oxyo#z[[e#x#p$sffl2#a]mh#vpwR##)kZXJ%XVvDnjQ0$#_bm/&Tkc3`}s(R&^#efq^7'!!u#G_XZW+(`}s(Tkc3H2RQ{h&)diW:XVvDN]#olr~)*hTkK]qYV#*]#sxte(+lo}]#a]mh#?q#c~gW+,pZbo#ewPz#d#R#w_n}*-tutQ$icd]$~#.q[uX,.xaXd$m}vn$v#GcqQW,"),
(rowData% "e4Q#*VE!^#x5=-f447]7/5y5</p85=^7T#!T:HMq86>h;$'U:_%V#{<('i;#(`>,#|<'(s?.&a>+$WA,.t?-%kBz#e$XA+-~C?<lB7-cE?4PD9AX5@0k6+0]G5=l6..~7E6^G:AVCc$W$iDB4]NS%u#jD8-|E@L^NU#?w:U&)TQ#V&*bG%_#UQ#U&)`NZ&U#!ewPz#z[[e#Q#U#ZZVe)#a]mh#vpwR#+CVmWq%$]qYV#rUeA.Cw_Pt%%XVvDnjQ0@=oP~`&&Tkc3!]#1sT|f('!!a%P#PdSY3(!Tkc3&!Zfq3)njQ0XVvD&&osZ=*rUeA]qYV#$(uUj@+vpwR#a]mh##*kZXJ,z[[e#ewPz#U$X$yPnw0-~vnv#icd]$U#0uQiq'.ScRY$m}vn$W#/ebTz'"),
(rowData% "e4V#s#VEAg#x5**f4-,]7&,y5-%p8',^7''T:KHq8`#S#h;OHU:#l#{<v#S#i;P#G`>O-|<g#h$s???a>P#.WA+Gt?@@kB,GXA,H~CDAlB+HcEs$o#PDCBX5^#Q#k6&%]GZ#V#~7$%b9X#Z#^GY#U#c901u:NFqH[#5|EQ$U%[56KpOm#R&m=2m%TQ#1l%rOl#Q&tH]#6UQ#2m%!Tqzj%`T]`%6Z%]~pe2#uTnc%[ix|$%4qp_|#$qiZQ%W}ek$)(iWsO%m}vn$ScRY$-&kTh_#&icd]$tutQ$[$-cQai-'ewPz#pZbo#Q#EeVVm((a]mh#lo}]#Gz#q]xi,)]qYV#hTkK8t$VvbZ0*XVvDdiW:23{^rm$+Tkc3`}s(6)o]~a$,!!6!]zrZ$-`}s(Tkc3:(uWyn$.diW:XVvDP$a$aabi1"),
(rowData% "e4u%t#VE0V#x5,%f4(,]78!y5!4p8.*^7',T:X#8q8`#s#h;DR#U:W#7{<b#}#i;CQ#`>/X#|<Y$d#s?W#:a>0W#WAM(t?:Y#kB=3XAB/~CKIlBs#'cE/U#PDLJX5z%k#k6+/]GV&[#~71+b9T#z#^GCV$sA.*VCU#:yLJAl=m%9hK+c#SQ#b%IiK,b#c@@B{LIBbGb%IUQ#c%J!!!T&?Zer~6#!Tkc32(PrXu#$njQ0XVvD84y~o|$%rUeA]qYV#(4abn~#&vpwR#k^g^#)Z$_|~[-'z[[e#oxyo#5<s_Ul%(~vnv#sd^R$U$L{Z}q-)ScRY$w~pd$h$-gY`w.*W}ek${jTv$I?qeeh'+[ix|$PVhX%5S#_S^{',`T]`%Tqzj%&AidUj%-dooq%X]_|%HOeo_j(.hZST&]wq_&>-qbd`%"),
(rowData% "e4e'Z9VEQ1)x5}%_,f4b1p#]7z'c-y5|%^,p8Y?Q$^7~#|-T:d-T&q8~1n:h;|,i#U:T)r,{<|*l.i;},h#`>f)U/|<}8f(s?V$d,a>{*X(WA_'j5t?_;e?kBu3^3XA^'k5~CPHy)lBt3_3cEq+u&PDS*}(}7{)<a9q(cJ]Gl0|Jb9iHp/t:a&o(pHxLR)}>d#}(a@d=~4TJy>R.jDz?v0|Ea'l&^Nk:e5]5}+h7aGm0}J_Nj:d5tHyLQ)n=~/T5WJx>Q.!PVhX%[ix|$l+R9{dbjs$#{jTv$W}ek$d-m*_haik#$w~pd$ScRY$x+T#mwn_T#%sd^R$~vnv#YA~/V}rct%&ewPz#pZbo#d=j6a^lut%'a]mh#lo}]#x%Y+_TToT#(]qYV#hTkKP$U0}so^k#)XVvDdiW:g1l5ibUms$*Tkc3`}s(R-[&sQh~^#+!!m@y+uYpZd%,`}s(Tkc3g.]$uvwU`#-diW:XVvDZ6X;a`Sfj%.hTkK]qYV#m#s-usfR_#"),
(rowData% "e4U%e#VE5Q#x5#&f4)']7%$y5$%p8%%^7&#T:E7q8]#|$h;+=U:@${<1[#i;{#B`>X#l#|<2]#s?>5a>&BWAc#,t?;HkBR#,XAKH~C6q#lBQ#+cE6R#PDn#'s:(6V<p#%oHk#1|>[#L`@#3fK_#9Z5_%^#_Gr$c%]N;S$jDZ#j#^N<T$zLt#9uA7Q#{Lu#:iK^#:f9W#R%tHj#2bGs$b%!w~pd$ScRY$j%4s}QX4#icd]$~vnv#+#]WiR#$ewPz#z[[e###}Ws/%a]mh#vpwR#!'ssV<&]qYV#hTkK8d%y^ek3'XVvDdiW:6;yQzl%(Tkc3`}s(k#;oqfc*)!!i#1inkv)*`}s(Tkc3B.qg{s%+diW:XVvDHR#}{^s(,hTkK]qYV#(R#]Vp_'-lo}]#a]mh#=g#cXgT*.pZbo#ewPz#Y#LXwvq)"),
(rowData% "e4z7i=VEv(|'x5!@f4[#1]71<y5!?p8Y#3^72;T:z*o#q8|&vDh;h)^*U:{*n#{<|&l)i;a/~$`>D[(|<c'{%s?a%[.a>m,i0WAk2U)t?`%].kBm(?XAj$u'~C}+c+lBU*R&cEw(}'PDp,a%i=5q%{>`-[*RJu-k&rA~/a#UCi#b%xLg.R$Z5X9W=_Gd-}K]Nr-t0jDDr.^Ns-u0zLf.Q$Z<v'_-VJt-j&sHm3r(f9X(ZEtHl3s(bGe-|K!{jTv$W}ek$r>k7ZdiU}%#m}vn$ScRY$[#0uR[]($icd]$~vnv#1%Xnzr#%ewPz#z[[e#IMPQqZ(&a]mh#lo}]#x/WC]`P[}%']qYV#hTkKc#|+_md|T#(XVvDdiW:c*l,PV{jg#)Tkc3`}s(V(`$iss[C*!!}/]$w_xpj#+`}s(Tkc3Z/V'ybixj#,diW:XVvDR&V'TprTC-hTkK]qYV#w#e/iueqg#.lo}]#a]mh#x%_+g`[SU#"),
(rowData% "e4P#Z$VEb$(x5Lo%f4v%Q$]7b$m%y5Kn%p8^#L^7#t#T:S$$q8]#l#h;r#CU:w#O{<Ab#i;g#*`>Cr$|<q%u#s?]$`%a>Ds$WA]#Mt?(m#kBs$>XAW#u#}7e$v#a9$BoHf$V#W<.<j=~$3SJs$)a@b$s#sA%GyLg$KWCb$(|Ec$']5w$)_Nv$*YC1C`Nw$)|Lf$Ly:.NXJr$*uHg$U#!qiZQ%zp^{$b#a$mXv}/#m}vn$vUzi$z$m#gnxQ3$icd]$rjgW$^%#sv}z2%ewPz#n~Su#`#IZecY*&a]mh#jdpc#Gj#mW{R+']qYV#fx]Q#&r#s}]{*(XVvDb^y?FY#c|qc))Tkc3^rf.}$Mm^pk1*!!P%=}pyc1+^rf.Tkc3c#@ybgx),b^y?XVvDk#c$Rs^n0")]
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := rimExcludeAll_kernel% (13) (21) (fs) (ts) (db)
end DiskCover.FaceProjection.Rim13Geo80
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo96
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "(.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&]e}ns8Z$!#$%&'d#f#h#j#l#()d#*d#+d#,d#w=w=w=w=w=-d8m#p#s#")
private noncomputable def path1 := certify_kernel% (routeData% "-1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$S&!#$%&'()d#f#h#j#l#n#p#*+d#,-.V-e#g#/j#V-V-XI}H}H}H}H}H}H0QA")
private noncomputable def path2 := certify_kernel% (routeData% ")1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$VVZfo3l$!#$%d#f#h#&'d#(d#)d#*d#+d#,-.]8e#g#/p#V-V-V-}H}H0p.y#|#sJx#")
private noncomputable def path3 := certify_kernel% (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$VVZfo3g#!#$d#%d#&d#'d#(d#)d#*d#+d#,-.d#f#/o#s+s+0e*u#x#{#~#R$pQ#w#")
private noncomputable def path4 := certify_kernel% (routeData% "&/TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8rY`xT$V#g#!#$d#%d#&d#'d#(d#)d#*d#+d#,-._?j#m#p#s#v#y#|#")
def fs : List Pattern := [[[0,1,13],[3,4,14],[7,8,17],[9,10,11],[11,12,18],[9,18,17],[13,2,14]],
[[0,1,13],[3,4,14],[7,8,17],[8,9,10],[11,12,18],[10,18,17],[13,2,14]],
[[0,1,13],[3,4,14],[5,6,16],[8,9,17],[10,11,12],[13,2,14],[16,7,17]],
[[0,1,13],[1,2,13],[4,5,15],[5,6,15],[9,10,17],[13,14,15],[15,16,17]],
[[0,1,13],[1,2,13],[5,6,15],[6,7,16],[11,12,18],[13,14,15],[16,17,18]],
[[3,4,14],[6,7,16],[9,10,17],[0,13,20],[3,14,20],[16,8,17],[15,16,14]],
[[0,1,13],[4,5,14],[8,9,17],[11,12,18],[0,20,18],[10,18,17],[13,3,14]],
[[0,1,13],[2,3,13],[4,5,15],[0,20,18],[10,18,17],[8,17,16],[6,16,15]],
[[2,3,13],[5,6,15],[7,8,17],[0,13,19],[11,19,18],[9,18,17],[3,14,15]],
[[0,1,13],[2,3,13],[4,15,14],[15,6,16],[16,8,17],[17,10,18],[18,12,19],[13,14,19]],
[[9,10,18],[0,13,20],[13,2,14],[14,4,15],[15,6,16],[16,8,17],[12,20,18],[17,18,20]],
[[0,1,13],[5,6,15],[6,7,16],[9,10,17],[11,12,0],[13,2,14],[14,4,15],[16,8,17]]]
private noncomputable def ts : List Trace := [path0,
DiskCover.Shared.path77,
DiskCover.Shared.path62,
DiskCover.Shared.path69,
DiskCover.Shared.path69,
path1,
path2,
path3,
DiskCover.Shared.path78,
path4,
DiskCover.Shared.path36,
DiskCover.Shared.path66]
private noncomputable def db : List (List Row) := [(rowData% "e4b$m%VE[$p%x5^#Lf4#t#]7S$$y5]#l#p8r#C^7w#OT:Ab#q8g#*h;Cn$U:q%u#{<Dn$i;Do$`>o%t#|<Co$s?k#)a>Ag#WAR${#t?z#LcE-e$PDU$S#X5e$v#k6$B]Gf$V#b9.<t:~$3pHs$)}>|$0a@2CyLm$6tAU$S#jDV$T#}Ei$]#_Nh$[#vA&G`Ni$]#|Ll$5cGg$U#T8.NuHr$*!icd]$rjgW$n&%_vzv9#ewPz#n~Su#`#IZecY*$a]mh#jdpc#Gj#mW{R+%]qYV#fx]Q#&r#s}]{*&XVvDb^y?FY#c|qc)'Tkc3^rf.}$I}p[a1(!!g#!cR_l))^rf.Tkc3{$JafcW1*b^y?XVvDJ_#uuXQ*+fx]Q#]qYV#(w$e`dg0.~vnv#uok{#b$a#PmiR0"),
(rowData% "e4d$m%VEY$p%x5^#Lf4#t#]7S$$y5]#l#p8t#C^7y#OT:?b#q8g#*h;Cn$U:q%u#{<Dn$i;Do$`>s%t#|<Co$s?a$*a>KP$~C]#{#lBp$<cE)y#PD`#Q#X5g$v#k6$B]Gh$V#b90<t:Q%3pHs$)}>v$+yLw$,b@`$)WCa$*kD&I}Ec$w#_Nf$MYC2C`Ng$N|Lv$+cGi$U#T8,NuHr$*!icd]$rjgW$n&%_vzv9#ewPz#n~Su#`#IZecY*$a]mh#jdpc#Gj#mW{R+%]qYV#fx]Q#&r#s}]{*&XVvDb^y?HY#TQ[i)'Tkc3^rf.}$I}p[a1(!!g#!cR_l))^rf.Tkc3P%Jk{Tj1*b^y?XVvDe#X$u[o`/-z[[e#qTXj#d#g$uleo0.~vnv#uok{#h#Hqjmx*"),
(rowData% "e4]$d%VEq#s$x5X#Kf4(k#]7V$%y5U#k#p8{#D^7v#R#T:Jm#q8l#)h;#c&U:z%z#{<;g#i;Q#f#`>p#X#|<*Q$s?z#0a>P#x#WA`#Et?a#?kBp#r$XAT&9X5b$y#k6#?]Ge$Y#b9/;t:R%0pHr$.X<T#z$k=4<gKf#a$b@<2tAr$_#zLX$n#XCq#s$}Ep#r$bGd$Z#S8/MtHs$-kKg#`$R?BB}LW$o#!!!}%Awoz_6#^rf.Tkc3_#@Tjdf)$b^y?XVvDP#g#ykSV+%fx]Q#]qYV#&u#_ugV+&jdpc#a]mh#Ce#XzS]*'n~Su#ewPz#|%g$mqrz9(rjgW$icd]$l#!gr[Z*)vUzi$m}vn$h#I}zl}**zp^{$qiZQ%Kj#m}y]++~[q^%uTnc%!d#}zPa),SwTp%yoQu%c$[%kUSf6"),
(rowData% "e4_?Y5VEo#X(x5k-x%f4P&T*]7i-Q#y5Ow,p8{2g#^7l.{.T:V,]?q8z2f#h;Q%c4U:~0*{<|)R/i;l3S(`>l(y1|<j;n:s?~._+a>m(x1WA^3[*t?P/^+kBr%h'XAa)f(~C`'W'lB}?j3cEn#W(PDa'X'X5^CV-k6v%l)]GVGh%l6r(@~7T#x-^Go'Z-u:y&d?X<]/)TJU4m?Y<c)U.l=iCm-UJzJ:uA}+s0XCY<T9{L]2vGbGtLp)WJuLq)XJ]2vG}L[2wG!!!}@Q/w{xPf%#!Tkc3k1Z&]Z~yr#$njQ0XVvDi,u+o`mRi#%rUeA]qYV#_&c0oxi]l#&vpwR#a]mh#t(u=myvhQ%'z[[e#ewPz#Q4k4Pdv]s$(~vnv#icd]$j;}(qQn]v$)ScRY$m}vn$WBt*aTkri%*W}ek$qiZQ%b(j(mzbqN+[ix|$uTnc%^&j3m~l[{#,`T]`%yoQu%m%~-eVnV`#-dooq%}ZeW&m:r8_f]fj%.hZST&muff&q%OuPc}4"),
(rowData% "e4k@W4VEg>a2x5w+Y%f4u%{(]7k+S#y57g+p8k/J^7Q,y,T:q-c*q8j/Ih;|$g9U:p-b*{<z7{4i;`/`+`>t/e,|<p<d7s?l-u*a>p%f:WAf/]#t?m-t*kBb-p'XAg/[#~C?n1lBc-q'cE_%r'PDR*q$X5`D]-k6v%z(]GXH`&l6h'@~78t+^GR'V+X<_2U0k={<{4TJYMt&l=q7b2~>g3R0hKWIa$kDb)}.}EtAl,_NXI`$bGYMt&WJZMu&kKXI`$aNWIa$!!!R^#v#T|o^l(#!Tkc3m/q%{ZRyh#$njQ0XVvDT+c*g|e`_#%rUeA]qYV#i%s-owvu^#&vpwR#a]mh#x#i)uR|tG'z[[e#ewPz#n0T1_g[kZ$(~vnv#icd]$[Ek+u]RZy%)ScRY$m}vn$fJ~,]Wmne&*W}ek$qiZQ%^1p1usj}_$+[ix|$uTnc%x#h)uR|tG,`T]`%yoQu%T$|(ubUeE-dooq%}ZeW&s,|+{kdej#.hZST&muff&a-Q%yZhW]#"),
(rowData% "e4qFa9VE|+q+x56$f4/8]740y55#p8Y#{#^73/T:n%V3q8~Jy$h;l(s0U:[)^2{<r6V&i;m(r0`>j*Q$|<c&~)s?~,`0a>T0Q*WAr)r-t?c8t(kBLj+XA]*P(~CV%h-lBs0}6cE}+p+PDU%i-a9$/s:{,GoH|,V#j=a2y%|>h'T,fKv,|/sA9s'VCn1b-yLX2o'[5bFv9SQ#cFw9e9XLf&sHt'_>TQ#bFv9jKk=f1d@b-V7|LW2n'kKr2e?uHs2d?!X]_|%dooq%s<RCZaqRp&#yoQu%`T]`%(:Rlrk$$uTnc%[ix|$#.Zrr[#%qiZQ%W}ek$l#m#{cgR-&m}vn$xaXd$nNP6sUUPc''icd]$tutQ$x/j#i{zri#(ewPz#pZbo#U0l,oeoj|#)a]mh#lo}]#W&Q,qdgUY#*]qYV#hTkKT%b8Zqckg$+XVvDdiW:o0h4iQnql$,Tkc3`}s(X+j%w_hyS#-!!y3e+kcgu~#.`}s(Tkc3w(w#aww}D"),
(rowData% "e4ha(yR%VEj`#^Y$x5no#T~#f4^p'xu$]7tw#Rf#y5q(lr$p8pP%Ya#^7uw#Qf#T:Uu$pl#q8gh%So%h;rCpV$U:m^$u){<^a#n}&i;cx)uo$`>Za#b}&|<_a#o}&s?cx)tn$a>Ya#c}&WAR^$j)t?[C]V$kBih%Xt%XAft$wl#~C_n#Tq#lBn{$Vc#cEZ2mn#PDne#tGX5}l'no(k6}h#iD]GzU)V{'t:i8{d#W<nU)S:pHVn(vKa@UV)i9sAe8[e#yLqn(sLjDn*^J|EaOq;^NpFm0]5yd(oc(_Nxd(nc(YCx<^W'`NkZ)RT(|Lpn(rLcG{U)U{'g9t8_P'uHUn(wK!w~pd$ScRY$Sq)kIodeP]I#icd]$tutQ$|`)tGVVorfG$ewPz#pZbo#Sq#j]#ix_ts,%a]mh#lo}]#zW#[v$T`a{d1&]qYV#hTkKaCt['qTSXz<'XVvDdiW:yj#z}#cuadt.(Tkc3`}s(Th(x^$V}fwtD)!!iq$.iWxnz/*`}s(Tkc3Xh(m_$cQvVwD+diW:XVvDuj#q}#e_d]s.,hTkK]qYV#RDPb'{uTyf=-lo}]#a]mh#`^#ZT%ojTV~2.pZbo#ewPz#dT#wGTVuj|("),
(rowData% "e4Q#p#VEJ5x5G3f4]#z$]75Ay5L(p8(?^7:4T:y#n$q8}#]$h;P#AU:(V#{<_$6i;Ka#`>q#2|<f#a#s?Dq$a>p#1WA@q#t?j$-kBU$P$XA?p#~C;JlBd#t#cEI6PD<IX5]$R#k6%.]GW$^#~7%0b9S$l#^GX$_#u:~#i#X<%?TJT$I[5f$k%^Ng$j%XCk%+_Nf$k%{LS#`%d@w#d$|LT#a%jKz$Ko=Gt#kK{$LXJS$J!k^g^#vpwR#)U$]rSw,#]qYV#hTkK6^%cQ`y2$XVvDdiW:8;PTmr%%Tkc3`}s(@-P{fj%&!!w%3ezSo5'`}s(Tkc3V#6TP_V((diW:XVvDc#u#saqe-)hTkK]qYV#,q#sQ~n**lo}]#a]mh#Ma$R[_w.+pZbo#ewPz#z#e#XlkU.,tutQ$icd]$t$0kxeX0-xaXd$m}vn$~#K{sPV-.|{ku$qiZQ%/5kylp$"),
(rowData% "e4Q$R$VEAr#x5?P#f4`#x#]7[#(y5@Op8Of#^7FIT:I-q8_#x$h;7EU:J.{<*?i;<4`>P$r$|<V$c$s?R#Ea>(Z#WAc$4t?Me#kBu#4XAh#e#~CDy$lBt#3cEBs#PDn$-}78Da9p$P%]GZ$r%W<%4j=^$r#SJc$a#}>U$i#a@%?yLZ$I[5c%)`GY$s%pOW#j%kD{#l$qOX#k%_NS%MvAIv#`NT%N|LY$Jg9c$a#XJb$`#!w~pd$ScRY$r$0Tzj}/#sd^R$~vnv#~#IPtkQ-$oxyo#z[[e#=IVtYb'%k^g^#vpwR#+`$T[W|-&]qYV#hTkK6U%eevP2'XVvDdiW:49_db^%(Tkc3`}s(D-_rt|%)!!V&1aQPZ7*`}s(Tkc3X#6qZW`(+diW:XVvDe#w#_~Yt-,hTkK]qYV#.w#sVt`+-lo}]#a]mh#Q#g$VSom/.pZbo#ewPz#|#g#gVed."),
(rowData% "e4Q$Q$VE}#t%p8!#T:Z%t$q8g$i#h;m#x#U:V#{${<g%8i;l#y#`>e$4|<Q$_$s?_#T%a>d$3WAN]$t?[%9kBr#i$XAM[$~Cd#P$lB`#[%cEU%3PDe#~#X5R$R$]GQ$Q$b9f$f#^Gg$g#u:`&'TJR$U$qH_$]$UJQ$V$l=d#t$hKg%@iKf%?c@}#j${Li#Z%|Lh#Y%YCT%D`Nj#g$aNk#f$PFX#X&sOr$p#dG5<vH^$[$tOs$q#!k^g^#vpwR#%v'TxiU?%Tkc3!!#Wl],&!!q'[#R]x[?'`}s(Tkc3s$R#Zsww0(diW:XVvDy#a$codY1)hTkK]qYV#4q$Z^bu/*lo}]#a]mh#U#q$oYbv0+pZbo#ewPz#^$s#}hvm0,tutQ$icd]$p$.eSzp/-xaXd$m}vn$t$[#qvuf1.|{ku$qiZQ%p#b$alex0"),
(rowData% "e4y#o%VEU$e$x5e#P$f4U%4]7b#Z%y5d#~#p8M]$^7t#j$T:^%:q8N[$h;d$4U:_#S%{<Q$^$i;e$3`>l#x#|<i%9s?V#z$a>m#y#WAs$n#t?Z%w$qAr$o#ZNs$n#Y5]#Q&^Go#m$QQ#z$e#_Gn#l$P8X%?qHh#]%rHi#[%v:P$k$UJh%BVJi%Am=f#w$iKQ$U$jKR$V$d@`&&|L_$Y$PFV$d$VQ#48aNh$}#~L^$Z$bN+/WQ#i$z#!uTnc%Qh~W%-T(uxbn@#qiZQ%|{ku$p#c$alex0$m}vn$xaXd$v$Z#Pysj1%icd]$tutQ$r$/Tzj}/&ewPz#pZbo#`$r#wamu0'a]mh#lo}]#U#p$oYbv0(]qYV#hTkK4p$Z^bu/)XVvDdiW:{#b$kWch1*Tkc3`}s(s$Q#Zsww0+!!}'X#wugl@"),
(rowData% "x5e$/f4AZ%]7k$w#y5j$Hp8k#q#^7j$$T:+o$q8j#p#h;S#e$U:d#h${<r$Ji;6[$`>[$4|<Nz$s?^$S#a>e$KWAf#t#t?g$,kB!z#XAe#X#~Co$d%lB}#g%X5|#,k6(9]Gw#0W<@)j=7g$SJ)^$k=]$5}>):gKS$%tA$>WC|#j#zL{#NkDn$e%]5o$d%bGv#/S8!x#tHw#X$uHv#W$y:o#'XJ*_$lKT$&f@)J~Lz#M#yoQu%SwTp%s#{$_iVb3$uTnc%~[q^%!o$s{vk/%qiZQ%zp^{$Os#sWb],&m}vn$vUzi$t#Ne}Qa,'icd]$rjgW$h$%_WQ{.(ewPz#n~Su#^$b#Zqkt/)a]mh#jdpc#^#h$mlpi0*]qYV#fx]Q#(~#_cn[,+XVvDb^y?P#j#apWh+,Tkc3^rf.e#Ck[p[*-!!m&$uhPp9")]
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := rimExcludeAll_kernel% (13) (21) (fs) (ts) (db)
end DiskCover.FaceProjection.Rim13Geo96
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo112
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "*2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3~X`xT$aY`xT$rY`xT$mX`xT$}$_]`xT$p]`xT$]e}ns8|[`xT$!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<./0PBe#g#1|#V-V-")
def fs : List Pattern := [[[0,1,13],[5,6,15],[7,8,17],[10,11,18],[11,12,0],[9,18,17],[13,2,14],[14,4,15]],
[[0,1,13],[11,0,19],[13,2,14],[14,4,15],[15,6,16],[7,17,16],[17,9,18],[10,19,18]],
[[0,1,13],[2,3,13],[7,8,16],[10,11,17],[9,17,16],[5,15,20],[13,14,20],[15,16,20]],
[[0,1,13],[3,4,14],[6,7,16],[7,8,16],[12,0,19],[13,3,14],[13,14,19],[14,15,16]],
[[0,1,13],[2,3,13],[3,4,14],[8,9,16],[9,10,17],[11,12,17],[7,16,15],[5,15,14]],
[[0,1,13],[2,3,13],[3,4,14],[4,5,14],[6,7,15],[10,11,17],[9,17,20],[14,15,20]],
[[0,1,13],[4,5,15],[6,7,16],[9,10,17],[13,3,20],[15,6,16],[16,8,17],[15,16,20]],
[[5,6,15],[11,12,18],[0,13,19],[13,3,14],[4,15,14],[8,17,20],[17,10,18],[18,12,19],[14,15,20]],
[[2,3,14],[4,5,15],[5,6,15],[8,9,17],[9,10,17],[11,12,18],[0,13,20],[14,4,15],[17,10,18],[14,15,20],[15,16,17]],
[[0,1,13],[1,2,13],[4,5,15],[11,12,18],[12,0,19],[15,6,20],[6,16,20],[16,8,17],[17,10,18],[13,14,15],[13,20,19]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path66,
DiskCover.Shared.path1,
DiskCover.Shared.path64,
DiskCover.Shared.path67,
path0,
DiskCover.Shared.path64,
DiskCover.Shared.path64,
DiskCover.Shared.path64,
DiskCover.Shared.path69,
DiskCover.Shared.path70]
private noncomputable def db : List (List Row) := [(rowData% "x5q9^%f4f'VD]7m:q4y5h:a*p8q/P0^7Q9}#T:|#q8q8p/~/h;Y*y4U:^/b5{<j0g)i;o#h1`>SEV&|<s3^Gs?n4U(a>c5^+WAU0l3t?R9R&kB`&f7XAw4e0~Co=Y:lBq(g5X5z3i$k6HQ']GT3i$W<k(`%j=W%w?SJb%f<}>q1X'a@b&T$yL^-[)WC`$P$jD[&d.^Nm(e,kDb9oF]5c9nFvAp&X%`Nl(d,|L_-])cGS3h$T8j#n6uHo4X9vHn4W9z:]1^%YJc%g<#yoQu%SwTp%Z4w@idqc~%$uTnc%~[q^%&R=VhfhP%%qiZQ%zp^{$`+}1un]rR$&m}vn$vUzi$n1q*{ijq~#'icd]$rjgW$h79kfb]c$(ewPz#n~Su#z.Q*eZ`{p#)a]mh#jdpc#`3WCc}_sW&*]qYV#fx]Q#Dd1PkfVr#+XVvDb^y?{*j/V}`Vv#,Tkc3^rf.g0Q)wgheu#-!!aDr&P|Yew%"),
(rowData% "x5V{&yR$f4fz&uo']7cn$q`(y5[n'hZ#p8gR#yd&^7Sr&xb$T:he%{_&q8fR#xd&h;S]%]Z%U:f@fo'{<dW'b4i;T]%[Z%`>^~'nl$|<_`(Yc&s?lv%vt%a>i|'P;WAx9bc't?mv%wt%kBRT$Yw'XAmo$uu'~Cgj)Sq$lBQU#ux'X5tk%Uh#k6VC`H]Gox$g`$hDfj)Tq$Y5]g*nW&nOtLkf#_Gnx$f`$P8qS$v|%qH}E_^(rH|E^^(v:PU&k`#UJQ`%s|&VJR`%r|&m=xW#mu&iKWW$V)Q?u#oR$|L|X$hz#jKXW$U)}L}X$iz#wArV$b4aNY$Uh#[C~Nj#tOuLjf#bNZ$Vh##uTnc%~[q^%@or)V~wrlI$qiZQ%zp^{$x~$XU'ukeaa@%m}vn$vUzi$lo%PR$wbTug7&icd]$rjgW$~g&|&stvlR9'ewPz#n~Su#j{%Ye$Zc`}o9(a]mh#jdpc#`z#nm%]UYt|6)]qYV#fx]Q#P2x~(TrhryE*XVvDb^y?{U$vZ%_kZhw5+Tkc3^rf.s^%jm#a{uPw4,!!os&d#{RcXd:-^rf.Tkc3ee(qW%o[[ztF"),
(rowData% "e4c^*t[&VEoNXk%x5R3x)f4o+X1]7cE8y5p%w>p8g6_0^7^-a2T:yZ%mg#q8bs%Vf&h;m-sp'U:xZ%lg#{<g?eT&i;fg'l{#`>tg%Xn%|<f?dT&s?py#}Ca>j&bZ$WAdg%bP#t?yt#xS%kBli$UY#XAmT%Yz$~CtHvs#lByR${+cEnNWk%PDwm&RW$X5Qh*m{%k6`/|6]Gcu*nf%~7S:v2b9{^%dt&^Gvt$]V'}>al%tc#a@w&{`$gKWq%UMWCs7ZOjDQu%Y4zL__%~<uAw3mz%{L^_%P=iKg{$lg&[<yZ'Ut%UQ#xZ'Vt%cGjP(lo#VQ#kP(mo#lKqEsd'WQ#pErd'!!!R]+lATbzhkQ##!Tkc3q<_)RVRV~$$njQ0XVvDqA_?u_Wmk&%rUeA]qYV#X+o@kTtSc%&vpwR#k^g^#h9s|'Pq}m]@'z[[e#oxyo#[~$VY&qSf~T<(~vnv#sd^R$~w&wW$PxRf{<)ScRY$w~pd$[V&[7Zb^dT7*W}ek${jTv$[~#dg#ysvYk.+[ix|$PVhX%jq#[T&mheQg8,`T]`%Tqzj%P<`T&mYms|6-dooq%X]_|%TZ#zi#Pwn^}+.hZST&]wq_&Xo%Ud#asaWy5"),
(rowData% "e4e7sCVE~0}.x5P#m#f4l#J]7T#c$y5t$=p8Y'T&^7S#b$T:r3X0q8bF[6h;W1R.U:x$l;{<b7v$i;X1Q.`>x,n-|<]/z's?n$U/a>g0v#WAd'Q6t?cIk*kB]&j1XAe'R6~Cm.^.lB[&k1cE}<w'PDl._.X5l6zCk6u#O]Gw4{Db9y#h#t:m6e-pHf8z+k=V*s*}>v'm$gK^$`-~>Z$y,b@rFk&hKiDd1}E|-t4]5FAqOX-g5bGW5nDf9sIq3tHj6}2cG2-uHw,s5sOW-f5vHZBt<lKYBu<!Tqzj%`T]`%e(qP#uy~{X'#uTnc%[ix|$=g$Zcse.$qiZQ%W}ek$p#u#ufQ}-%m}vn$ScRY$^(q#oUxvA&icd]$tutQ$UX#S(iYqSP('ewPz#pZbo#Q4j/oricg$(a]mh#lo}]#Y(x0gijpt#)]qYV#hTkKc$j3}`bw|#*XVvDdiW:w-|0PxwnT$+Tkc3`}s(}Cf-Rg_Z{%,!!q+g&RiQvS#-`}s(Tkc3a*]%o^qcO.diW:XVvDa0V4Z}yXj$"),
(rowData% "e4v&XMVEhLa'x5)P#f4W#3]7EP#y55W#p8l#'^7*Q#T:lAu)q8?SJh;zHb1U:kA`,{<t;h;i;gGw&`>U'dG|<u;i;s?g(h5a>y1yHWAsI4t?Y&i5kBL'XA(e#~CR#4lBIBcE4T#PDI(X5P(tLk6>*]Gl(mL~7>$b9Y)kL^Gm(lLc9g+`$u:$k$qHh++b@[$!tAR$`+hK,a+uAzKi)XC#;{L}K|(lD)9~EVLd(|L|K}(R?r,d#kK+`+XJ},u,^<e#k,YJ|,t,vHi+,!{jTv$|{ku$`Q#iR#RrR[k)#m}vn$xaXd$`#>qVog)$icd]$tutQ$Y#)qlWY(%ewPz#pZbo#d#W#XTy_+&a]mh#bnTh#[B^BXm_o|&']qYV#^SqU#`)r;e{Wly$(XVvDYh^Dq-p6wz}To$)Tkc3U|y2o6z-}zffo$*!!a8a5PWpug$+U|y2Tkc3iE{5gTaVj&,diW:XVvDR#_#crUf*-hTkK]qYV#*T#TVqj'.lo}]#a]mh#7Z#uQyl("),
(rowData% "e4{1U0VEP&o0x5s#^#f4@{#]7e%7y5`#e$p8m(V-^7t$k#T:q+_4q8~.{5h;g$_,U:S-w#{<']1i;p1U*`>^'s*|<Y%p+s?h-{*a>X%W1WA^6W.t?i-z*kBn/|'XAZ4S=~C~&r*lB},Z#cE~%n0PDo4],X5j2Z.k63U#]G}2S-~7?S#b9m3~+^G|2T-c9Y-Q7u:k&~(qHo(R>v:W%U/Y<Z/W$rHQ,_1m=a%j'P?V$e(VJf'IYCq$s&lDn/h#|L},Y%wAT$]I}L|,Z%VQ#y*fLvHc%`MYJg'JWQ#x*gL!!!{5:qUa^Z$#!Tkc3c$>RzyW.$njQ0XVvDT$}#}Wu{/%rUeA]qYV#w%q._Ynpc#&vpwR#k^g^#^%ZHqg`dZ&'z[[e#oxyo#l*V.yvUcn#(~vnv#sd^R$v1V)mnz|z#)ScRY$w~pd$h*Mc[`fM*W}ek${jTv$`*[(sUSzV#+[ix|$PVhX%t*S7ZTwth$,`T]`%Tqzj%k&QC_zmSp%-dooq%X]_|%}'h)Zw}mR#.hZST&]wq_&o0b&uk{^o#"),
(rowData% "e4wDb6VEV&X1x5N9f4:N]7c#=y53i#p8m$k%^7b#>T:V1V.q8[5mFh;e&X+U:|+f#{<p(}3i;v,U,`>Q(s)|<f(U+s?t3]$a>Nz0WAU0P#t?s&h9kB|)h'XA_+`&~Cb/Q/lBR<|$cEU&W1PDc/R/X5`Ee5k6;O]G{Ed4t:W'n,W<c(NSJY#q+k=c(Y*}>T'X)gKf-R#tAw&a%WCS4g*zL]/v-aGzEe4e9o2WJTQ#]5s7WJp$n&n=u(=jKS&]'kK,SCe@R/]7}L[/w-YJ{%Q'lKa1u<WQ#[5r7!!!}HY'weZUa&#!Tkc3g#6cR_l)$njQ0XVvDP#LPR^l(%rUeA]qYV#Z#X&avaW7&vpwR#k^g^#U&sR#c[pzb''z[[e#oxyo#h'q)gfu}Q#(~vnv#sd^R$h3w)oT|[U$)ScRY$w~pd$h.b#sudxb#*W}ek${jTv$v2n.ezqp_$+[ix|$PVhX%b+h8calpp$,`T]`%Tqzj%a#x+gTYgT#-dooq%X]_|%o.~1eQYc[$.hZST&]wq_&]+U$]aTjP#"),
(rowData% "e4_~)|T&VEuq$qy%x5}$~%f4s%y']7P'Q$y5|$P&p8],s1^7~&R$T:sX%Rb%q8`X&{W*h;Rh#XX%U:js%;{<Q1yb$i;rr#jf#`>lk#ot%|<js#xV&s?Yb(X*a>mk#nt%WAl`%_Dt?_V#`Q(kBvz$pa$XAm`%^D~Cvs#U^$lBuz%|5cER,p_$PDVw#_i#V<q,lq#i=mS$Pt#RJ^_$b$hD^%wDzEQb#hV#[Nae#q3Z5QS*T~%_GmW*~s&oOj&{E`GlW*Pt&d9T}%nh*rHiY&os%w:w;fa%VJZJcq#sHQe#To#d@{Z'Xx'|Lhz%kY#UQ#b`#rR)}Liz%jY#ZC|Oou$aNjz$Sl#bNZf#cY#QFtj#f5tOk&zEwHft$rc'ZJTe#~n#XQ#c`#sR)!!!Tq,[,Z]nt|X##!Tkc3q(y#RwVcD$njQ0XVvDR$}#Reer/%rUeA]qYV#]'u3Th~a}#&vpwR#k^g^#lO}i-RbtYr]#'z[[e#oxyo#h[$mW%axcjp5(~vnv#sd^R$tR$_L]zgQe-)ScRY$w~pd$W`%Y3unoZ~2*W}ek${jTv$lu&fl%cW]xb@+[ix|$PVhX%^Y$Q^'PQRoP?,`T]`%Tqzj%u5~T%Vajqz1-dooq%X]_|%}V$Sr$kdffk3.hZST&]wq_&XR$bFmnkqU-"),
(rowData% "e4sd'l]%VETe#cV$x5_j#~|#f4uh#iu$]7Zj%v&y5^j#P}#p8Tv#ZE^7l[#oS#T:ea#{l(q8`R%V0h;n=cZ&U:fp%y){<bi#Xi$i;p|$~^#`>do#ke%|<dU&SQ's?j]&]Ea>eo#je%WAYR$`Lt?]_#dT$kBn]#[Q$XA]e$~w#~CjOtd#lBcw'dR%cE{$YR#PDeQ#gD}7l^$vNa9][#`S#oHaR#XR$t:y:bv%W<Vw#z%SJ~a$_z%X<Zr#fw$k=wn'{g$TJQb)k1b@_}$X`#tAzR#]q#zLbz#dQ%uAy@TS#XCWj$s{#{L_y#v~$lDx#_A~E~g#WT#`Nyi#y4_5h|(T8VQ#i|(S8vHf_#x-z:Xu#b}$YJp7]Z%PMej%Ss$]CjP$}V%cNxi#x4xHV.^u#[Jcp(Z_#YQ#h|(T8]Jai%`t*RM`i%at*!!!wx(YV#e[Ta]E#!Tkc3TS%iHZyUss1$njQ0XVvD{~#Xx#mohb^/%rUeA]qYV#g;yw#P|tbc+&vpwR#a]mh#zp#R{(afUyrD'z[[e#ewPz#U^&]c&TT_[}?(~vnv#icd]$Sg&XZ#X`Tbo8)ScRY$m}vn$xt'hk#mzrrZ?*W}ek$qiZQ%Um$^p$wWaQ]4+[ix|$uTnc%|CtP%VycVW1,`T]`%yoQu%mW#[y%exx^s5-dooq%}ZeW&ww&Yg&RWajYB.hZST&muff&aT#r/P~{mm'"),
(rowData% "e4xP&VV%VEpT$bf#x5``${X#f4pu#r_$]7xw#c.y5|(n_$p8U_$y$^7{p#[k$T:|n#jU$q8V_$x$h;Q+xW#U:m_#X({<eX$vi$i;eU${a#`>e&[2|<i{*XU%s?uEb0a>d&]2WAiEU,t?f/i@kB]OV8XAhEV,~C}P#aT#lB`]#t%cEd^$}e&PDYS#WP#X5{P&pR$k6eQ#e`#]G`R']Cl6ye#p+~7}(y^$^Gvl#WT$u:a1c~#X<b{#Q+TJRl#`u#jD]$W&|Ei-w,^Nt/n(}EmV&bZ%]5ou#_[#qO[|'T~#WJac$sf#n=lp(vJUQ#]^&z<o=`d&g0kKk&v=VQ#u_&a/lKj&w=f@^8U2~Ly<p-PMx<q-]CT/`4cNu/o(fGc~%l0[Jb~%m0gGuo$ip#ZQ#Qm*k/wO]|'S~#!m}vn$ScRY$jU(so#{cwU}@#icd]$~vnv#QV&vU#qzQZz6$ewPz#z[[e#v~#[R$kbyU}/%a]mh#vpwR#Y>bh$Vwcll.&]qYV#rUeAX@dX$gRqsU-'XVvDnjQ0kU#pQ#m_wre)(Tkc3!y^&zW#o`fbT8)!!}P+{s$w}Tk`P#*!Tkc3aAy#qqRnU%+njQ0XVvDR8c6iTUiX%,rUeA]qYV#s+]Beh]bk%-vpwR#a]mh#b-kP#_SjzS'.z[[e#ewPz#na%ue%PXiih9")]
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := rimExcludeAll_kernel% (13) (21) (fs) (ts) (db)
end DiskCover.FaceProjection.Rim13Geo112
