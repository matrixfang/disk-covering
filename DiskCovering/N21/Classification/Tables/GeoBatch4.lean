import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
import DiskCovering.N21.Classification.PatternGuard
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo368
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "(5TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$y#Z$[$wZ`xT$k[`xT$|[`xT$Y[`xT$!#$d#f#%&d#'d#(d#)d#*+,g5e#g#-j#V-V-mC./0123}Gx#{#~#g#i#4l#{/")
private noncomputable def path1 := certify_kernel% (routeData% "/5aw^hx:^e}ns8aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$mX`xT$~X`xT$TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$f&v&!#$%&'()*+d#f#h#j#l#n#p#,s#-d#e<.x#w=/01]8e#g#2j#V-V-}KsKsK34")
private noncomputable def path2 := certify_kernel% (routeData% "#4mX`xT$#34~X`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6aY`xT$^e}ns8aw^hx:!#$%&'()*+,-./0d#f#h#j#l#n#p#r#t#1w#Z?Z?Z?Z?Z?Z?Z?Z?Z?2TT#3X$")
private noncomputable def path3 := certify_kernel% (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<012T4e#g#3j#V-V-kJaJaJaJ4")
private noncomputable def path4 := certify_kernel% (routeData% "&)TiSRY)kjSRY)k[`xT$|[`xT$_ydcc&^e}ns8g#!#$d#%d#&d#'d#(a1h#k#n#")
private noncomputable def path5 := certify_kernel% (routeData% "/0rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8mX`xT$~X`xT$aY`xT$TiSRY)f&v&!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-j#Z?Z?Z?Z?./")
private noncomputable def path6 := certify_kernel% (routeData% "/-aw^hx:^e}ns8TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$TiSRY)f&v&!#$%&'()d#f#h#j#l#*o#T4T4T4T4+,")
private noncomputable def path7 := certify_kernel% (routeData% "%,mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6U#!#$d#f#%&d#'d#(d#)d#*d#]8]8+}6j#m#p#s#")
private noncomputable def path8 := certify_kernel% (routeData% ".1TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$T&e&f&!#$%&'d#f#h#j#l#()d#*a*+f#,d#-d#u@m@m@m@./0")
private noncomputable def path9 := certify_kernel% (routeData% "-0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$S&!#$%&'d#f#h#j#l#()d#*d#+V-,f#-d#.d#kCcCcCcCcC/W>u#")
def fs : List Pattern := [[[0,1,14],[2,3,14],[6,7,16],[8,9,16],[10,11,17],[13,0,19],[16,17,19]],
[[0,1,14],[3,4,15],[5,6,16],[7,8,16],[14,3,15],[12,19,20],[15,16,20]],
[[0,1,14],[4,5,15],[8,9,18],[12,13,19],[14,3,15],[10,19,18],[15,17,18]],
[[0,1,14],[5,6,15],[9,10,18],[10,11,18],[12,13,19],[14,3,15],[19,15,18]],
[[0,1,14],[5,6,15],[8,9,17],[11,12,19],[12,13,19],[14,3,15],[15,17,19]],
[[2,3,14],[5,6,16],[6,7,16],[10,11,18],[12,13,0],[0,14,20],[16,18,20]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,16],[7,8,16],[10,11,18],[15,16,18]],
[[0,1,14],[2,3,14],[4,5,16],[6,7,16],[8,9,18],[10,11,12],[12,13,19],[10,19,18]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,16],[7,8,16],[9,10,17],[11,12,18],[15,17,18]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,16],[7,8,16],[10,11,18],[11,12,18],[19,15,18]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,16],[8,9,18],[10,11,18],[13,0,20],[15,16,20]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[11,12,13],[13,0,18],[8,17,19],[11,18,19]],
[[0,1,14],[4,5,15],[5,6,16],[7,8,17],[9,10,17],[14,3,15],[12,19,20],[15,16,20]],
[[0,1,14],[2,3,14],[3,4,15],[4,5,15],[6,7,16],[10,11,19],[19,13,20],[15,16,20]],
[[0,1,14],[2,3,14],[4,5,15],[7,8,17],[13,0,20],[10,12,18],[9,18,17],[14,15,20]],
[[0,1,14],[4,5,15],[6,7,16],[8,9,10],[13,0,20],[14,3,15],[5,16,15],[14,15,20]]]
private noncomputable def ts : List Trace := [path0,
path1,
DiskCover.Shared.path47,
DiskCover.Shared.path48,
DiskCover.Shared.path48,
path2,
path3,
path4,
path5,
DiskCover.Shared.path49,
path6,
path7,
path8,
DiskCover.Shared.path32,
DiskCover.Shared.path50,
path9]
private noncomputable def db : List (List Row) := [(rowData% "w5~'1{Gx*d*[71,x5W-S1o8/!]7./S:%#p8,%g;1/T:N/h;20_>}IS.r?c#1`>NP#VAs$(s?(}#jBR#<WA1X#}CZ){&kBn(e4bE}#T&~Cl&BuFX${(cEt*Q%YHn+{(vFW$z(l6B9~7&&SJE6c9&&u:I2TJF5~>zJT-b@h#l#zLeLf+uAb$^#XCm'~4{LY%_6lDl$l'~Ew(Q#`NY&o(uHi4i#q6g2}1VQ#~Df3~LYIv,bNZ&n(WQ#PEg3!sd^R$pZbo#x0t*{lSbx##ewPz#lo}]#h-x0TSmuz#$a]mh#hTkK#/VVpd#%]qYV#diW:('wtP@&XVvDU|y2>=eRj[&'Tkc3!20R[`D(!!}IS.wPi[f&)!Tkc3a$@PxtR.*`}s(XVvDy$T$VaVi2+diW:]qYV#Bs#Tm]o*,hTkKk^g^#<a9{rfeh$-lo}]#oxyo#n$u&gzPR=.pZbo#sd^R$l(y%yhzwG/tutQ$w~pd$v-!wS[g]#"),
(rowData% "w5T,6{G#,[7$!x5#!o8(!]7%&S:&Dp8'!g;(},T:|+s(z<S8T9h;|,n%_>f#e#{<b#Mr?[&a#`>S$x%VAr#/s?%S$jB^+FWA6WA}CQ*S&kB_+EbEn&h)~CR*T&uFe-z-cEo&i)YH$+vF}AV+l6Q,5~7$%SJP,:u:!5X<w,^)gKv,s)l=g9U8~>k%e$zLQ=q5c@a&DuA_#gA{Ln'YBWJ~+9x:y+Q)jK(k)cGbMu$iR#cMt$lKq,^1~LqBi.jR#bMu$!muff&hZST&R,@T^YWP#$X]_|%`T]`%$&yp]6%Tqzj%[ix|$#DTwl`%&PVhX%|{ku$v+q3ohwSX$'{jTv$xaXd$QCe5}n`jU&(m}vn$tutQ$x$8sfYi/)icd]$pZbo#`(h$c|]zA*ewPz#lo}]#v#b${rx~/+a]mh#^SqU#x*b@TUxjc%,]qYV#Yh^D]#x&yflw:-XVvDU|y2c%d%wemx9.Tkc3!T2b&ZZ]nu#/!!PB{*}Sebk%"),
(rowData% "w5c$[#{Gc$]#[7&!x5$&o8&#]7#&S:08p8%$g;V#o#T:Og$z<(P#h;G,_>6e#{<Y$3r?5e#`>5d#VAW$2s?6d#jBG+WA(M}CQ#f$kBT#n#bE%#~C27uF#'cE&$YH$%vF&$l6d$X#~7#%SJg$S#X</x#k=T$=gKt#g$tAR$>WC-y#pOt#f$aG#&sHd$W#TQ#g$T#WJf$T#x:B|$jKu#y#mDB}$VQ#f$S#sOu#x#lK!`&tO!a&!!!u&!_yTk:#!Tkc3(&atv@$`}s(XVvD$$XiW.%diW:]qYV#,:aRPn$&hTkKk^g^#(V&RVic6'lo}]#oxyo#AZ#]muz((pZbo#sd^R$t#R#wpiY,)tutQ$w~pd$I!w`v^&*xaXd${jTv$r#S#PP{R,+|{ku$PVhX%AW#}rup(,Qh~W%Tqzj%$U&}Yi`6-`T]`%X]_|%.9ZWon$.dooq%]wq_&$%Ti]0/hZST&muff&(#atv@"),
(rowData% "w5p4i,{Gr.b1[7p%Nx5f#Y'o8Y&8]7k$Q'S:Q#|2p8Z&7g;v#`#T:e*S0z<>W%h;w#a#_>m#f#{<a$6r?&/`>oHT+VA.-s?%0jBR)s&WA-.}Cy%a&kB[#s#bEk$g'~Cj%X$uFz#Z3cEd-#YHx&s)vF~(Q%l6X6^'~7V#T&SJ^7Z#k=|$s$}>[Jl)gKZMy&WCt'f(jDo#^$pOV&u*kD|#Y&}Ey*d'qOz(o+bG{*W0tHm3o)UQ#h<i(XJ_7Y#y:b)RAkKz/v?WQ#i<h(lK^?}:tOu$d4!w~pd$~vnv#dAx&wYWiZ%#sd^R$z[[e#W'[&{{V^A$oxyo#vpwR#n#j&ye]n8%k^g^#rUeAX%d3]]_tu#&]qYV#diW:m(d1kcrbq#'XVvD`}s(e$v#XhnW0(Tkc3!}%Q#]YrZ6)!!sHu*Xhx~_&*!Tkc3*$]rmJ+`}s(XVvDu(P'{dkaI,diW:]qYV#m$T(sZ}z@-hTkKa]mh#Oo)}zuQF.lo}]#ewPz#`/X3Tu}kY$/pZbo#icd]$x-q&ctam^#"),
(rowData% "w5`S&wb${GWP%jg%[7dG_,x5l1vW#o8fLc']7i;hU#S:`.xf%p8gLb'g;[4b/T:_w#[S%z<u'~@h;]4c/_>i1r0{<k8c&r?]$`*`>ud*mQ$VAu_#m$s?[$a*jBm;X(WA[#s-}CwW#i&kBbAyQ#bEXEsZ%~CvW#h&uFQ;ai$cEvf#R%YHpZ#g}#vFz|#`Bl6}c&~Y#~7{-ZKSJxo&u0k=`>m<}>^t*xq#gKob+]V#tAh^#`0WCu'QX#^NsW#cg#}EoBt^%aGVc#x$TQ#tT$oa%bGwT#Ut#tHyZ&Ti#UQ#p`'R-XJyo&t0y:|j#Vj(kKzT%`Z(lKr](TT'bNrW#bg#WQ#ge)pl%!w~pd$~vnv#hS)rT#iRx{eC#sd^R$z[[e#QW#hMmbli}($oxyo#vpwR#|2UP#RZhi~&%k^g^#rUeAV@[l%qhzoR3&]qYV#diW:Re#na%c[ddS3'XVvD`}s(R:l3k_aPQ%(Tkc3!TH`,ckuj[&)!!Rg*]x#TQ^ljM*!Tkc3i]#},]Xml[(+`}s(XVvDa:{3wwUVS%,diW:]qYV#e8cV#keVSu'-hTkKa]mh#n4ZV%XlYYt0.lo}]#ewPz#xP$cl$w]Vka1/pZbo#icd]$lX%V]#{WirP2"),
(rowData% "w5C/{G)/[7mt'xX7x5w{y0]yv#o8isDzX/]7lt'yX7S:sWT#i`1p8tz*}R7g;oQe%kV>T:Wqa$T}o$z<T_T#wz[-h;nQe%jV>_>rx]#]w`'{<rXw%gX)r?zza$]c~%`>tdx&lZw#VAUte$V_~&s?l|e'SY|(jB~]n&Z|w$WAVte$U_~&}CQml(r~c&kBP^n&Y|w$bErpf#nVp$~Cckx$zhb$uF~mR#UXT&cEoXu*WSd%YH/)vF7?b9rw;Qy)t:ei]#l^P%SJppBoWX%k=oyr$^Td-}>ZxV&~q)yLxry(_vk-~>_e~#ny`%b@ixv)wu|$zLv^v+wS4kDoQs%ohu(}Ezg_)wYT(qO]fk%fry.bGgnR#uXT&tH88p6|nR#[YT&q6U]w/_`]$XJqpBnWX%iR#ekU/awK~LqQq2Uz}-tO[fk%gry.jR#dkU/`wK!Tkc3!K=xm^n'#!!eqP1cpa#Z~WTRVp#$!Tkc3{}>}~)q[j}wZ%%^rf.XVvD}[KgcFgd`k_u'&b^y?]qYV#g`S#oT^%mqmP`r2'fx]Q#a]mh#jr`$]tn,P[p[YtV#(jdpc#ewPz#fRU'sPh'sgitj`F)n~Su#icd]$p`Z)oWW$VVQkpgF*rjgW$m}vn$rqz)|y|#s^iyadI+vUzi$qiZQ%xhX$zaV$]jgRqu0,zp^{$uTnc%Q`}#|{[)]YogbcF-~[q^%yoQu%oyb#joR'q[n|vb;.SwTp%}ZeW&ojr)^[h)RbypsVV#/dooq%muff&EGhxyw'"),
(rowData% "w5m#j#{GNg%[70+x5&0o8B']7-4S:s(X0p8=0g;c%g-T:z$s'z<v$]7h;h-m&_>+T#{<O%r?b#s#`>l#[#VAW#6s?5S#jBr)a&WAz'W3}CQ.d,kBs)`&bE^$t&~Cq&t&uFf%b%cEq<~5YHMf%vFg%c%l6p#]#~7#)SJs#S#c9%)u:w#KTJr#T#v:n'~4Y<V*S2hKf$TEm=w%W7P?w#*{Ln'P7d@w#?vAT)s2|Lz*S2mDa)Z1PFb:u:sOR3~IlKg$SE~Lk0z&tOQ3PJ!!!k${#ouVX/#!Tkc34&VpT}#$`}s(XVvD6.o|r[$%diW:]qYV#V(g0R}xal#&hTkKk^g^#8Z3{a}Ux#'lo}]#oxyo#`0y;Zv`^X%(z[[e#sd^R$Y#P#Xlfa))~vnv#w~pd$~$8ZbyW0*ScRY${jTv$l#?ZjpS*+W}ek$ZWb}$n/v.oxsmP$,[ix|$_rt`%^&t0PYvUo#-`T]`%c^Xr%c$j+atxqR#.dooq%gxkT&Z9b9gVk{i%/hZST&muff&i$%}}yb-"),
(rowData% "w5Y$r#{G{$Y%g;Z$r#T:Z$s#VA{$Z%s?Y$s#jB@k#WAt#1}C^#k$kBh#r#YH`$4vF8d$l6Z$s#SJY$r#u:Y$r#TJZ$s#Y<Y$s#zLZ$r#c@Z$r#{LY$s#vAU#x$YCJ*rO.q$mD8d$cG7e$vH;w$WQ#<v$oDH'XQ#;w$uO-p$!k^g^#[wc[#B|&TR|u9&!!e&!]W{t8*[wc[#k^g^#B}&TR|u9+`cvm#oxyo#U#Z#{bai*,d}YP$sd^R$v$Hch[U1/|{ku$]cow$x#Q$at|Y0"),
(rowData% "S:'_#g;=k#T:50z<?e#h;t#!jBb#S#WA@d#}C1AkB>3bE!j#~Cq#'uF,7cEB,vFg#Nv:<l#Y<c$j#hK|$X%m=@d#{L?e#vA?e#|L@d#ZCFg#mD`#HaN<^$QFAa#dGp#7tOc$ImK}$W%cN;_$uOb$J%Tqzj%[ix|$'_#wXuQ(&PVhX%|{ku$Q#y#supk,'{jTv$xaXd$d$e#ZZw}/+a]mh#^SqU#Ch$Rll~.,]qYV#Yh^D.S#kpah'-XVvDU|y2q#p#ynrw-.Tkc3!L-qbsp&/!!g#NcR_l)"),
(rowData% "w5n#C{GDIS:!#g;FGT:a$!z<61h;u$HjB8.WA52}C5}#kB7-bE=N~C?+uFC>cEG=YHCJvFOz#l6o#DSJn#Cu:n#CTJo#Dv:AFY<j%!hK]&Em=52{L61vA61|L52mDT#r#PFD,sOv#i#QFB;dGs#_#tOd$CmK[&FuO]&E!oxyo#lo}]#Kl#ezlU+%XVvD`}s(!#y~T$&Tkc3!V%GkveP2'!!Z%8mn[i2+hTkKk^g^#$>aez}$,lo}]#oxyo#Kq#a]ig+-pZbo#sd^R$[#D_e^Z).tutQ$w~pd$j#!qvRs)/xaXd${jTv$r#Q#__^P,"),
(rowData% "w5}##{GDFg;.i#T:d#>z<+Bh;?)_>W#T#{<W#S#r?9(`>1?VA=%s?7|#uF#)cE>&YHR%KvF$*l6d#>SJe#=u:e#=TJd#>Y<4`#l=c#4hKt#NP?i#5c@P#w#{Lh$b#vA>&rO=%PF=%sO>&vHt%(r69;jR#_&6mKu#MPMi$c#kR#^&5!muff&hZST&q$DRk}w/&PVhX%|{ku$W#V$gozP.'{jTv$xaXd$I:VoVP'(w~pd$tutQ$`$!kZTm-)sd^R$pZbo#I9VoVP'*oxyo#lo}]#S#Q$q~wb-.Tkc3!<%klhr$/!!T%CZydx1"),
(rowData% "w5b)b,{Gc,~)[7^,p,x5kBh0o8z$f.]7]-],S:y3v+p8s%P.r?]1e*`>l2{/VAx)oLs?[1d*jB@q&WAv(r#}Cz#g&kB?p&bEz9W-~C{#f&l6R%X%~7M6SJS$l%c9G8u:[#S&TJT$m%v:l2{/hKm2z/P?m2z/iKl2{/~Ec,~)tHb,P*q6Y>s7sOZ>r7xAq0zJWQ#p0{JRFi/X5uOY>s7XQ#q0zJ!]qYV#W]PJP%b4sYSRR$#XVvDSql8]8Y;cg]so%$Tkc3~UY'a*Y$VUmrL%!!m7X$uUQPd$)fx]Q#k^g^#`#a8eRU~e$*jdpc#oxyo#U9ZDqVuei&+n~Su#sd^R$W(}$gcziD,rjgW$w~pd$j$+u_e~.-vUzi${jTv$~7n1Zru[}$"),
(rowData% "w5V$F{G9HS:!$g;5]#T:`$2z<I>h;=;_>E0{<W#f#r?A%`>-n#bE#+~CB&uFV%McE$,YH:GvFZ#_#l6U$ESJV$FX<R#Ak=]#X#gK^$7l=F/~>R#a#zLv#Q#c@B&_NA%lDA%`NB&XJU$Ey:a$3kK+X#dG`&1jR#a&2mKi$APMw#R#kR#`&1!gxkT&dooq%m#m#inuZ-%PVhX%W}ek$!$ehs&&{jTv$xaXd$t$m#s~gx1'w~pd$tutQ$f#$kQh[)(sd^R$pZbo#|#W#w}v[-)oxyo#lo}]#Mr#qlRv+-Tkc3!@'mxdZ%.!!X%CgR~^2/!Tkc3s#8Xl|{*"),
(rowData% "w5cJb?{G}b+sS#g;{Hux#T:pEwIz<a&iT#h;zDm&_>fe#_}${<rX$vGr?YV#RL`>jT#QLVAS_#Rl#s?tR$[k%jBdw#X?WAT_#Ql#}CYs#^|$kBew#W?l6bJc?SJcJb?u:cJb?TJbJc?v:p&d,Y<g%x%hKZ#_0Z<f)hy#m=cT$p.iKz{#ZW$Q?Rj$[R$d@PY%Zo$|LQs'|=mDZs#_|$VQ#Ys#^|$WQ#Zs#_|$vH|b+rS#jR#sn)jx#mKqz#hf$PMRs'}=kR#rn)kx#!!!a],a6PhbbsV#&hTkKk^g^#Z%mr$cVSah/'lo}]#oxyo#j@VY#kn}qt((pZbo#sd^R$Yn%gV$siRpx6)tutQ$w~pd$tZ$!]ha^R-*xaXd${jTv$xa%Y~#Pb{v_5+|{ku$PVhX%`:xMV|tTc',Qh~W%Tqzj%Z&fk%mySnp3"),
(rowData% "w5c#{#{GOm#g;f#R#T:p#f#z<Q#$h;'M_>x#8{<:z%r?l#S#`>y#7VA39s?H#jB$EWAB:}CBAkB4@YHe%s#vF?}#l6b#z#SJc#{#u:q#g#TJp#f#Y<m#%l=:y%hKU$t%c@FV#uA/!_N7U#tHd$`%hR#e$a%mDABcG@|#sO$]#[C5(tO#[#bN8V#ZJ05mKV$u%kR#d$`%!Tqzj%~[q^%4i%eUby3&icd]$d}YP$W%5VzpW2'ewPz#`cvm#W#KTdzg)(a]mh#[wc[#`#d%P`_m4)]qYV#W]PJ.j#]jVP**XVvDSql86;eg^k%+Tkc3~UY'D-_rt|%,!!T##Zswk'/diW:i}aFu$q%VsUa9"),
(rowData% "w5k4u;{Gj-a3S:$#g;z-w,T:`<W0z<U/4h;Of,_>v1i${<$zGr?^+|&`>i,^'VAp+n1s?}8|#bEy%U0~Cq+o1uFX.v-cEx%V0YH}F}3vFW.w-l6j4t;SJk4u;X<{.1k=P$e7gKz0S7~>_'u$b@n/{(zLa*p+uAq+o1kDp+n1tHb;^EhR#c;_EXJj4t;y:_<Z0kKr)k-p=T-T2~L`*q+lKr$t;mKc;_EkR#b;^E!eifl%`T]`%P)VMaohju&%}ubp$ScRY$$#t`i0&yZ~^$tutQ$[H`%VqrxY&'uok{#pZbo#U0S,clwmz#(qTXj#lo}]#t1bEwrPl[&)mitW#hTkKZ#[,VS{TV#*i}aFdiW:]/l3VYW]d$-!!k/i#oPcph#.~UY'Tkc3_*_$XgXtL/Sql8XVvDu:u?ehni[&")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo368
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo384
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% ".,TiSRY)TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8e&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+g1")
private noncomputable def path1 := certify_kernel% (routeData% ".,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8e&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+g1")
private noncomputable def path2 := certify_kernel% (routeData% "(0TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6Z$!#$d#f#%&d#'d#(d#)d#*d#+,-]8e#g#.n#V-V-V-XF/]-v#y#|#")
private noncomputable def path3 := certify_kernel% (routeData% "*,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8}$!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+Z4l#o#")
private noncomputable def path4 := certify_kernel% (routeData% "/3TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$dlSRY)Y[`xT$k[`xT$v&!#$%&'()d#f#h#j#l#n#p#*+k',f#-d#.d#kCcCcCcC/0e#1d#fJaJaJ2")
private noncomputable def path5 := certify_kernel% (routeData% "*0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$}$!#$%&d#f#h#j#'(d#)d#*d#+{/,f#-d#.d#kCcCcCcC/i?t#w#")
private noncomputable def path6 := certify_kernel% (routeData% "--~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2")
private noncomputable def path7 := certify_kernel% (routeData% "!-!~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$|wxTf6mX`xT$!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;")
private noncomputable def path8 := certify_kernel% (routeData% "(0TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8Z$[$wZ`xT$k[`xT$|[`xT$Y[`xT$!#$d#f#%&d#'d#(d#)d#g5*+,-.d8m#p#s#g#i#/l#{/")
private noncomputable def path9 := certify_kernel% (routeData% "(4TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$Z$[$wZ`xT$k[`xT$|[`xT$Y[`xT$!#$d#f#%&d#'d#(d#)d#*q2+f#,d#-d#u@./012rCu#x#{#g#i#3l#{/")
private noncomputable def path10 := certify_kernel% (routeData% "$0mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6D!#d#$%d#&d#'d#(d#)d#*d#+d#,d#-d#.h#/eCl#o#r#u#x#{#~#")
private noncomputable def path11 := certify_kernel% (routeData% "-/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&|wxTf6_]`xT$r%S&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,-.")
private noncomputable def path12 := certify_kernel% (routeData% ",-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$|wxTf6q%!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2")
private noncomputable def path13 := certify_kernel% (routeData% "'0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6x#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#.h#PBPBPB/`?o#r#u#x#")
def fs : List Pattern := [[[0,1,14],[2,3,14],[4,5,15],[10,11,18],[13,0,20],[6,8,17],[17,9,18],[14,15,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,17],[13,0,20],[9,11,18],[8,18,17],[14,15,20]],
[[0,14,20],[14,3,15],[5,16,15],[16,8,17],[9,18,17],[18,11,19],[19,13,20],[15,17,20]],
[[0,1,14],[2,3,14],[7,8,9],[10,11,19],[12,13,0],[0,14,20],[12,20,19],[10,19,18]],
[[0,1,14],[4,5,15],[6,7,16],[10,11,12],[13,0,20],[14,3,15],[15,5,16],[14,15,20]],
[[0,1,14],[2,3,14],[4,5,15],[7,8,9],[9,10,17],[11,12,17],[13,0,19],[14,15,19]],
[[0,1,14],[4,5,15],[6,7,16],[9,10,11],[13,0,19],[14,3,15],[5,16,15],[14,15,19]],
[[3,4,15],[5,6,17],[11,12,20],[12,13,0],[8,10,18],[0,14,20],[7,18,17],[14,2,15]],
[[0,1,14],[3,4,15],[5,6,17],[6,7,8],[11,13,19],[8,18,17],[10,19,18],[14,2,15]],
[[0,1,14],[3,4,14],[5,16,15],[16,7,17],[17,9,18],[18,11,19],[19,13,20],[14,15,20]],
[[6,7,16],[10,11,17],[13,0,19],[0,14,19],[14,3,15],[15,6,20],[16,9,17],[17,19,20]],
[[0,1,14],[6,7,16],[8,9,16],[10,11,17],[12,13,18],[14,3,15],[15,6,20],[17,18,20]],
[[0,1,14],[3,4,5],[10,11,17],[12,13,0],[14,3,19],[5,15,19],[15,7,16],[16,9,17]],
[[0,1,14],[5,6,16],[7,8,18],[8,9,10],[11,13,19],[10,19,18],[14,2,15],[15,4,16]],
[[1,2,14],[2,3,15],[5,6,7],[8,9,17],[11,13,19],[7,17,16],[4,16,15],[0,14,19]],
[[3,4,15],[9,10,18],[11,12,20],[12,13,0],[5,7,17],[0,14,20],[14,2,15],[17,8,18]]]
private noncomputable def ts : List Trace := [path0,
path1,
DiskCover.Shared.path49,
path2,
path3,
path4,
path5,
path6,
path7,
DiskCover.Shared.path14,
path8,
path9,
path10,
path11,
path12,
path13]
private noncomputable def db : List (List Row) := [(rowData% "w5X$J{G!s#g;Cs#T:W$1z<K@h;?E_>f$H{<h#p%jBG9WAR#K}C5AkBP#!bE&;~C84uF2[#cEV#g#YHw%)vF1]#l6W$ISJX$Ju:X$2TJW$1Y<c#Ml=e$R%hKv%S$kD#0}EY#KqO]#>tHv%j#hR#w%k#R?g$GwAQ#LaNd#%bNe#&[C):tO[#=ZJ!9mKw%T$kR#v%j#!iTy}%dooq%X$m$T{YV3&}ubp$xaXd$z$c#qnf^2'yZ~^$tutQ$j#'Xbc{)(uok{#pZbo#~%x$wbew:+]qYV#W]PJ,d#eT]_),XVvDSql8<Acmph&-Tkc3~UY'<)ZY||$.!!g#,cR_l)/~UY'Tkc3g%T#cfjZ4"),
(rowData% "w5X$J{G!s#g;Cs#T:W$1z<K@h;?E_>Q$V#{<h#p%r?E&`>6KVAK7s?N5jB-KWAP##uF2^#cEm#k#YHw%)vF1_#l6W$ISJX$Ju:X$2TJW$1Y<c#Ml=e$R%hKv%S$P?m#+c@)2_Nd#'tHv%j#hR#w%k#ZC.LPFl#j#sOa#@xA%:tO`#?bNe#(ZJ!9mKw%T$kR#v%j#!iTy}%dooq%X$m$T{YV3&}ubp$xaXd$z$c#qnf^2'yZ~^$tutQ$j#'Xbc{)(uok{#pZbo#j%j$}nPW8)qTXj#lo}]#1G{`]h&*mitW#hTkK$KihWj&+i}aFdiW:DMag~S(.!!}#.wi_R,/~UY'Tkc3g%V#Z]t`4"),
(rowData% "w5U%h${G*r$S:$!T:X&U#z<Z&CjBg#]$WA^#c%}CT#R#kBW$LbE's#~CS#Q#uF5e#cEMd#YHb$.vF6d#l6V%i$SJ[%S#dR#(d#TJ]%T#u:Y&V#gKNY$l=Y&DzLV$[$hKT$i#{LU$]$uA_#b%_NHV#YCBW%rOD>`Nd#k$sOC=PFT#/VQ#1LWQ#2KvHZ$g$jR#j$j#mKQ%BcN>p%kR#e$P%!oxyo#lo}]#|$['wxmu?%XVvD`}s($!mZ~&&Tkc3!X&U#}|cd7'!!Z&CmYjo7+hTkKk^g^#*o'Xyj{=,lo}]#oxyo#S#}#wdRS--pZbo#sd^R$Y#BV[tz(.tutQ$w~pd$b#!s|gy(/xaXd${jTv$|#W#w}v[-"),
(rowData% "w5!#[7U|#mg#x5`S&pd'o8fm$~$]7ap#^w#S:Si#ng#p8Pq#lHg;|f&ra&T:wW+b^$z<b`#Yz&h;}f&sa&_>e^#Ys&{<c`#Zz&r?ow'fS%`>d^#Zs&}CkP(Xl%kBnw'gS%bEc^$T`%~CSy%Q8uFz}$ui)cESx%zh%l6gE^=~7u-q1SJ[Q#m-c9gLmKu:rn)Ru%TJ]r(np&b@nw'gS%WCow'fS%kDfV$UU%}Eqj#w*TQ#u<_{$bGPo#SZ)p6~n#TZ)q6y|&QY#XJ~p'Re&iR#VD~Z%dG{_#p0jR#UDP[%WQ#t<^{$!sd^R$n~Su#!#qpm$#ewPz#^Wis#fP(S|%}a]brF$a]mh#YlUb#UM^z#qZ~rv,%]qYV#UQrO{)[`$cpms|-&XVvDQf_>yp&Uo(o}oQlK'Tkc3|yz,kV%f:{knq^1(!!wm$P)eQlog/)|yz,Tkc3Zj&so#{wzTg:,fx]Q#mitW#{)oo(TP_~SD-jdpc#qTXj#pk#Rx$aYx~n2.n~Su#uok{#~v(yP&amjigJ"),
(rowData% "w5v0X>{Gx6n$g;|0v'T:P#|?z<S(f-h;y*h'_>Y+v.{<}C~2r?.b,`>a+{(VAP%Q-s?{-e5jBw+j+WA~$R-}Ci4LkBv+k+YH>VKvFh4Kl6w0Y>SJv0Z>X<T(a-k=d4g-gKa.v8~>'{'b@W.Q+zL_.V%kDh4KaGi4LtH]6fHp6!$hR#[6eHXJw0W>y:O}?kKv/t#lKs7x/p=d+P3~L^.U%ZJ!#mK[6gHkR#]6dH!{jTv$vUzi$pEi;yriev&&a]mh#[wc[#|/tEyZVxY&']qYV#W]PJu$~2XZs{y#(XVvDSql8s:v?gfmk[&)Tkc3~UY'm+f%gZ}jU#*!!{0c*q^ylo#+~UY'Tkc3w(g#sdVSD,Sql8XVvDq*g,PYerg#/lo}]#qTXj#z3ZJkUfZw&"),
(rowData% "w5e$/{GJi#S:$$g;.P$T:W$Fz<;X#h;O5_>Aa${<Q%p$r?v$J`>B`$jB$!}C;-kBJv#bE/7~C@&uF&7cE2.YHX%S$vFq#w#l6d$0SJe$/u:V$GTJU$HY<Dj#l=m%i#hK`&$c@w$IXCv$JYC{#NlD%*`Nv#U#PF#,cGt#`#aNw#V#vHQ&<WQ#R&;ZJ/9mKa&#XQ#Q&<!mo]a&hZST&_%Z#ymgs3%V|Xe%[ix|$$$kq]%&RbuR%|{ku$z#u$gitP3'}ubp$xaXd$j#DoXnr*(yZ~^$tutQ$r%1azQ|4)uok{#pZbo#U$f#s`kR/+k^g^#hTkK$!Wl],,]qYV#W]PJ0S$gWWm,-XVvDSql823{^rm$.Tkc3~UY'6+eakb$/!!y&-kRoP;"),
(rowData% "w5x0T>{Gv6n$S:$$g;z0x'T:P#z?z<S(d-h;y*h'_>W+v.{<}C~2r?.`,`>_+{(VAT%[-s?y-c5jBu0t)WAS%]-uFa2q'cEt0u)YH<VKvF`2p'l6y0U>SJx0V>X<R(c-k=b4e-gKa.v8~>'{'b@U.Q+zL].V%XCt0u)}Eu0t)tH]6fHp6!$UQ#[6eHXJw0U>y:Q#y?kKt/r#p=f+P3~L[.U%lKs7x/ZJ$!mK^6eHXQ#]6dH!{jTv$vUzi$pEe;X}]Zv&%ewPz#jdpc#$$t`i0&a]mh#[wc[#z/tEuejtY&']qYV#W]PJu$|2]ufqy#(XVvDSql8u:v?}tmr[&)Tkc3~UY'k+d%a~e^U#*!!}0V*wyVwo#+~UY'Tkc3q-g%PTfw_#.hTkKmitW#k#g/gkSfg#/lo}]#qTXj#t1eEcRuu[&"),
(rowData% "[7}#:x5x#m$o8Lc$]7|#9S:0]$p8d$Og;Ok#T:Aj#z<l%}#h;)W&_>d#*{<Bh#r?n#K`>q#EVA=z#s?y#%bEi$Y%~CR%T%uFV$KcE0R$t:4AW<X#m$fKj#z#k={$5}>->]Nn$)|Ev$X#fR#w$W#aGU$Lo6V$KvA>{#lDQ%S%rOe$X#q6-p#XJT%:iR#v$X#f@+P#tOd$W#bNo$*ZJS%9i9i#b#mKk#{##V|Xe%~[q^%&V%kVYP2$RbuR%zp^{$Q#y#mk^|,%}ubp$vUzi$U$]#]V}n.&yZ~^$rjgW$p#!o[qo*'uok{#n~Su#t%Y$}{sc8(qTXj#jdpc#C`#{U]x))mitW#fx]Q#$p#cRwo**i}aFb^y?]#~#Z[oS.-!!k''ogQl>.|yz,Tkc3e$V#ojSr/"),
(rowData% "w5}#z${GR%T%[7P#Ex5&_#o8w##]7Ma#S:s#Bp8l#Jg;Fg#T:d#)z<3]&h;b%t#_>b#{#{<d#t#jBv#8WA0^%}Ct#f#kBw#7bEAW$~Ca$9l6Q$m#~7#;SJT$Q#u:/9X<m$0gK^$,l=w#f$^Nv#g$P?c#z#uAb#{#~EBX$tHQ%S%UQ#a$LwAT#c#sOz$T#aNw#f$nD;P$WQ#`$KtO{$S#ZJS$R#i9+GmK_$+!!!P'*}vfp;#|yz,Tkc3T#:idRW($Qf_>XVvDJ_#eQz~)%UQrO]qYV#(k#VS|P*&YlUb#a]mh#?_#}Sre)'^Wis#ewPz#t%g$_j^U9(br{U$icd]$v$(cmTf0+zp^{$RbuR%h#v$Zyqb2,~[q^%V|Xe%$|#{e~~+-SwTp%Zhlv%o#p$uXuV2"),
(rowData% "w5m$l#{GZ%u$z<}#u%h;W$X$_>e#P${<U%4r?`#_%`>d#~#VAM]$s?r#j$jB[%8WAN[$}Cd$4kB_#Q%bEQ$[$~Ce$3uFl#x#cEg%9YHV#z$vFm#y#l6l$m#SJm$l#X<X$W$TJW$X$l=X#W&zLk#g$hKr$q#{Lj#f$c@T%C_Nh#Z%`Ni#Y%YC}#k$rOf%@sOg%?PFd#u$VQ#Q$U$WQ#R$V$vH`&(jR#_$[$ZJ5;mKs$p#kR#^$]$!!!w'X#eQp{?'vpwR#k^g^#+}'ke~{?(z[[e#oxyo#p#c$alex0)~vnv#sd^R$t$_#chdi1*ScRY$w~pd$p$/q_ds/+W}ek${jTv$^$t#eQkr0,[ix|$PVhX%U#n$a`bl0-`T]`%Tqzj%4n$_xTk/.dooq%X]_|%y#b$ZQUb1/hZST&]wq_&s$Q#Zsww0"),
(rowData% "w5WAW({Gl'f1T:}3U4_>]Mf&r?u#f#`>s&Z%VAP$^#s?9a$jBm%c$WA~#_#}Cc)c+kBx({-bEX#{(~Cn'X#uF_%{-cEj3h%YHh.{-vF^%z-|>f,i*`@[#IxLs-n)iDr#j,{Ec2b%]Nn0}/rHV4k%n6$$SQ#W4l%o6VAV(VJt<P(TQ#`&U.WJu<~'x:|3V4jKv*U.kKw*V.R?hG[)iR#q>x&~Lr-o)[C]%^0bNg*o(cNX(l6XQ#i8s1kR#p>y&!sd^R$pZbo#tFn7RvTSl&&XVvDU|y2}3U4TXhXs$(!!]Mf&sw_Zw&)!Tkc3i(s#emecC*`}s(XVvDg#R#qcRb*+diW:]qYV#m#q%ccXt4,hTkKk^g^#:_7umTa^$-lo}]#oxyo#f&T*]sfqO.pZbo#sd^R$[0c*Tkqvt#/tutQ$w~pd$v1!TSX]q#"),
(rowData% "w5p6H{G^+h4S:!$T:g.l._>RL`$r?>C`>c'a$VAP#5s?1JjBJ.WA;<}CX(w*kBv's&bET#o'~Cd&6uFd(s0cEv,n&YHv'y&vFb'x&l6q6GSJp6H}>[&]'a@-'yLi&U'tA5'WC}&~&zLh&V'kDr#[+}Es+O_N~)],bGw-x+tHV1o/rO|<t%XJq6Gy:f.k.kKY*r-lKZ*s-S?WM['jR#}Df(cNP*[,uO}<u%kR#|Dg(!sd^R$pZbo#~?p3qumYs%%]qYV#diW:!$Wl],&XVvDU|y2g.l.ecZrz#(!!RL`$T`o}p&)!Tkc3P(m#oeks@*`}s(XVvD@6PYlk%+diW:]qYV#0HgpmP&,hTkKk^g^#2k/}ctTf#-lo}]#oxyo#`%T(RUq_D.pZbo#sd^R$[3T,wfltV$/tutQ$w~pd$Y-!{itfY#"),
(rowData% "w5!$[7#l#x5_%&o8.O]7Hm#S:w%#p8-P#_>g$B{<`$_%r?R#Z%`>f$AVA<R$s?f$KjBb#R$WA;Q$}Ct#a#kB-j$bEv##~CP#b#uFd%p$cEk%b$l6(k$~7E!SJ@j$u:Q%u#k=R%t#jDF$|Er#e$^NNf$aGe%q$o6d%p$WJ?k$x:Er#UQ#e#Go=Ah#kKV$BVQ#d#HlKU$Af@e#^$~LBP%PMA~$]Co#:cNMg$!XVvD^rf.!$Wl],#Tkc3|yz,]%h#ehub4$!!T#>Zswk'%|yz,Tkc3k%NVim]4(fx]Q#mitW#(P&Xqae6)jdpc#qTXj#d#i$TZdv0*n~Su#uok{#z#V#_cca-+rjgW$yZ~^$|#!ZwQP,,vUzi$}ubp$Q$Y#Rz~V.-zp^{$RbuR%Gd#i^me*.~[q^%V|Xe%(S'ZWgP<"),
(rowData% "w5X&8{G`#V&[7e#Bx5`#Lo8Je$]7S$-S:8w#p8U$Gg;f#u#T:7v#z<n#]#h;5h$_>p#%{<J^#r?`%~#`>g%j$VAKr#s?X$/}C$#bEq#p#~Cq#o#l6v$b#~7@5SJX$w#k=F$}>t#o$yLP#p$b@X#_$pOW#^$uALs#kDKr#~Ep#q#tHa#U&UQ#2e$mDG(VQ#1d$sOX#_$YJW$v#h9]#l#lKLe%mKKd%_<{#DPMOq$!Zhlv%SwTp%w$m&_zUm=#V|Xe%~[q^%&m#PXlY*$RbuR%zp^{$Y#X$Rxlr.%}ubp$vUzi$n#P#oohx+&yZ~^$rjgW$|##o~P~+'uok{#n~Su#S$[#mVne.(qTXj#jdpc#Gb#i`X[*)mitW#fx]Q#(j&mtj`9*i}aFb^y?]#Q$ak^].,Tkc3!$#Tl],-!!c%#VPad3"),
(rowData% "w5{#V#{Gx#g#[7e#}#x5`$-o8Gw$]7j#d#S:IT$p8v#S$g;z$X#T:4l$z<b$-h;Ld$VAW#v#s?Z%U#jB*j#WA]#L}CBf$kBa$a%bEV&^#~CAg$~7(9b9q#k#SJv#Q#c9N^$u:8:gKd#u#l=c$.b@b$-uA%LXCh$t#_Nm$J~EU&_#tHy#f#UQ#]$*e@Gc#aNl$I}Le%9^<P$]#~Ld%:lKe#t#s66IZJw#R#XQ#[$)!V|Xe%~[q^%$m$X}y_/#RbuR%zp^{$Kq#ViZw+$}ubp$vUzi$b$c#cmWV0%yZ~^$rjgW$p$!w^wt/&uok{#n~Su#h$d#w}Tv0'qTXj#jdpc#f#p$w[iq1*XVvDQf_>R$|$w]~a4+Tkc3|yz,e#?gm`R*,!!R%JT^Wn1-|yz,Tkc3e%X#ewU]4"),
(rowData% "w5$![7z#6x58^%o8r#h#]7{#5S:U#l#p8g$1g;&f#T:X#Jz<R%S%h;R$T%VAw#&s?={#jBo#HWAn#L}CBg#kBb#+bE9_&~Cj%z#uFh#{#cEb#z#t:#DW<U$l#fKX$JVC-=iDy$6oOl$*|E{#b$fR#z#c$aGi#z#o6h#{#n=Q%T%d@>z#`Ne$W#q6P#c#XJz$P#iR#{#b$YJ{$Oh9Cy#lKW$IcNd$X#yA)OuOm$)!ewPz#jdpc#$!Wl],#a]mh#YlUb#d#x$uX~b2$]qYV#UQrO*|#euTQ,%XVvDQf_>a#|#eugV.&Tkc3|yz,]#=cSmV)'!!T'!ZPQV<*b^y?i}aFZ#P$uqy|-+fx]Q#mitW#!s#sPsx*,jdpc#qTXj#A]#aQia)-n~Su#uok{#S&c$VSSY:.rjgW$yZ~^$z$!_m|y0")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo384
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo400
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "#-mX`xT$~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf63!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#")
private noncomputable def path1 := certify_kernel% (routeData% "--mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$|wxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,")
private noncomputable def path2 := certify_kernel% (routeData% "--mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$|wxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,")
private noncomputable def path3 := certify_kernel% (routeData% "%3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6U#V#!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-d#.d#/d#0h#12nGm#p#s#v#y#|#P$")
private noncomputable def path4 := certify_kernel% (routeData% "(-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf6Z$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#")
private noncomputable def path5 := certify_kernel% (routeData% "(0TiSRY)TZ`xT$fZ`xT$_kSRY)uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$Z$p]`xT$R^`xT$^e}ns8_]`xT$!#$d#f#%&d#'()V-e#g#*j#V-V-];R;+}9,-.Z?e#g#/z#V-V-")
private noncomputable def path7 := certify_kernel% (routeData% "'0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&|wxTf6x#_]`xT$k[`xT$|[`xT$!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#-}(.s#/d#")
private noncomputable def path8 := certify_kernel% (routeData% "&0TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8g#h#wZ`xT$Y[`xT$k[`xT$fZ`xT$!#$d#%d#&d#'d#(d#)d#*+,-.k<l#o#r#u#h#j#l#/}#T4T4")
private noncomputable def path9 := certify_kernel% (routeData% ")1~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$l$|[`xT$_]`xT$p]`xT$k[`xT$!#$d#f#%&d#'d#{/{/()*d#f#+i#s+s+,`;s#-./}(e#g#0|#V-V-")
private noncomputable def path10 := certify_kernel% (routeData% "*1~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$}$|[`xT$_]`xT$p]`xT$k[`xT$!#$%d#f#h#&'d#{/{/()*q2e#g#+j#V-V-R>,-./m?d#f#h#0V-V-")
def fs : List Pattern := [[[0,1,14],[4,5,6],[11,13,18],[4,20,15],[2,15,14],[6,16,20],[10,18,17],[8,17,16]],
[[1,2,14],[3,4,16],[6,7,8],[9,10,18],[11,13,20],[8,18,17],[5,17,16],[20,0,14]],
[[1,2,14],[3,4,16],[5,6,7],[9,10,18],[11,13,20],[5,17,16],[17,8,18],[20,0,14]],
[[4,5,15],[7,8,17],[12,13,0],[0,14,19],[14,3,15],[11,19,18],[9,18,17],[15,16,17]],
[[0,1,14],[3,4,15],[7,9,18],[11,13,19],[13,20,19],[10,19,18],[0,14,20],[14,2,15]],
[[3,4,15],[5,6,17],[10,11,12],[12,0,20],[12,20,19],[9,19,18],[7,18,17],[14,15,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,17],[8,9,17],[10,11,19],[19,13,20],[14,15,20]],
[[0,1,14],[4,5,15],[5,6,16],[7,8,17],[9,10,17],[10,11,18],[14,3,15],[15,16,18]],
[[0,1,14],[4,5,15],[7,8,16],[8,9,17],[12,13,18],[14,3,15],[15,6,16],[10,18,17]],
[[1,2,14],[5,6,17],[8,10,18],[11,13,19],[10,19,18],[19,13,20],[7,18,17],[0,14,20]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,18],[10,11,12],[12,13,19],[10,19,18],[14,15,16]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,10],[10,11,18],[8,18,17],[6,17,16],[14,15,16]],
[[0,1,14],[4,5,15],[5,6,16],[7,8,16],[8,9,17],[10,11,18],[14,3,15],[15,17,18]],
[[2,3,14],[3,4,15],[5,6,15],[8,9,17],[10,11,17],[11,12,18],[0,14,18],[0,18,12]],
[[2,3,14],[3,4,15],[5,6,15],[8,9,17],[10,11,17],[11,12,18],[12,13,0],[0,14,18]]]
private noncomputable def ts : List Trace := [path0,
path1,
path2,
path3,
path4,
DiskCover.Shared.path51,
path5,
DiskCover.Shared.path38,
DiskCover.Shared.path52,
path7,
DiskCover.Shared.path23,
DiskCover.Shared.path24,
path8,
path9,
path10]
private noncomputable def db : List (List Row) := [(rowData% "w5|-~o({GTT+]l$[7mS#lr$x5To#gV%o8kt%tY$]7`<up%S:}]&fV#p8|`$}{%g;Tv&T~'T:|]&gV#r?uV#T{&`>hk)|U#VAWb&R{&s?tV#S{&jBYt$Tt$WASHby&}Cll&S;kBZt$St$bElg%YZ%~Cwn%jx$l6Uc#ii%~7[9WNSJcz#`k$X<QR(`v%}>RR(av%|Emg%ZZ%rHST+[l$pOgl'|>Z<}Z#rW$gR#RT$k_#iK~_%XIf9ld#Wr#jKP`%WIWJbz#ak$R?gi#bp$}Lk;}~%iR#QT$j_#nDuMoc%tOfl'}>bNqn&lQ&yA]Y'n#cNpn&mQ&PMj;|~%!Tkc3|yz,Vw*rS&aTcPrS##!!qr$y4RT[pQ0$|yz,Tkc3ZY%Pg#TR|yP4%Qf_>XVvDP|#gu$XoRza3&UQrO]qYV#V:kU)kSezgF)n~Su#uok{#rd(Vu%Rpo[VH*rjgW$yZ~^$|h'#qzVTZ>+vUzi$}ubp$^l%^U$P^df_7,zp^{$RbuR%bw#W_%c]ee`5-~[q^%V|Xe%Z)tS(RqblTA"),
(rowData% "w5y#&{G={#[7s#Hx5p#Lo8Bk#]7d#+S:1_&p8l%~#g;Ci#T:Mh#z<j$Lh;.Y$_>W$-{<F^$jBS#r#WAX%[#}C*h#kBZ#JbER%S%~C]$Z%~7/=b9{$6SJl$*u:_#t$X<8ByLt#T$~>X$.tAW$-XC'JkDd$p#qOk$H~EQ%T%tH>z#hR#e$W#wAOi#sOj$GaNk%Ap=u#c#bNj%B~Lu#S$kR#d$X#s6)OZJm$)!Zhlv%SwTp%]#P$Z[oS.#V|Xe%~[q^%$s#w|Pz*$RbuR%zp^{$Ca#{U]x)%}ubp$vUzi$|%_$krRc9&yZ~^$rjgW$p#!o[qo*'uok{#n~Su#^$^#}reh/(qTXj#jdpc#b#j$kkgz0+XVvDQf_>T$~$kzTp4,Tkc3|yz,c#?qdTx)-!!_'(y|b[="),
(rowData% "w5w#&{G={#[7s#Hx5n#Lo8Bk#]7d#+S:5a&p8l%~#g;Cg#T:Oh#z<d%6h;,^$VAp#n#s?{#^#jBU#p#WAo$7}C*h#kBZ#LbER%S%~C]$_%~7/=b9{$6SJl$*u:e#v$X<:HyL|#P$l={#^#b@z#_#XC%FkDd$t#qOi$P#~EQ%T%tH>z#hR#e$W#o=i#JaNf%V#}L}#~#bNg%U#xAMV$tOh$OkR#d$X#s6)OZJm$)!Zhlv%SwTp%Z#P$uqy|-#V|Xe%~[q^%&s#]U`y*$RbuR%zp^{$Ca#{U]x)%}ubp$vUzi$Q&a${mqy9&yZ~^$rjgW$r##Xpzx*'uok{#n~Su#Y%x#oUeP5*]qYV#UQrO,|$gwQW1+XVvDQf_>i#W$Trmj/,Tkc3|yz,c#=Rl]s)-!!_',y|b[="),
(rowData% "w5$!x5]6x3S:Z@U-g;V1h)T:a.P1z<y*%h;=a)_>T2'{<^,y3r?u-e5`>S2(VALT,s?Q,-jBz/g5WAb2f,}C[(X0kBf8[7bES6B~C](W0uFW,Y%cEe&S4W<h0*j=e#t3fKT/m3a@r#W5sAg14]Nr/u4`GX,Z%n6W,Y%o6U,T7VJW.Q8TQ#_8NWJX.R8x:jLx%jKc@W4PFo1c3VQ#^8MsOo(d2[CcFu#tOn(e2bNr?Y4mKfM<cNgM;!]qYV#njQ0$!Wl],#XVvD^rf.]6x3_vqsw$%!!Z@U-mzYZb%&!Tkc3g=g)ZfnUS%'^rf.XVvD]*])efXYW#(b^y?]qYV#u's3ej]^}#)fx]Q#a]mh#^&k5RfZ}T$*jdpc#ewPz#U+w+u]c{c#+n~Su#icd]$^@P+ur`|_%,rjgW$m}vn$r>S)e]d[U%-vUzi$qiZQ%v/f/}xccQ$.zp^{$uTnc%r'^7aWos_$"),
(rowData% "w5z4Z<{Gp?h>[7W.T,x5W#v4o8~4C]7}-h/S:`1v(p8k2|+g;t'p-T:u.m#z<d(l9h;m@w0_>e(h9{<e(m9r?XLj,`>d(i9}C}0m-kB^0g/bEw'}6~Cf4y#l6g'h&~7,e%SJp'T#u:k$Z'X<v:U%gK]8S$b@WLk,WC_0f/pOy={$}Ev'|6sHq6o;TQ#x0p&tHP+y$hR#8w*UQ#f+p-mDi%f/VQ#a:c2sOx=z$r6m0x$YJU0q-jR#7v*ZJw5t.i9e$q,mK[8T$!icd]$br{U$lR#^$Pawrc'#ewPz#^Wis#`/r*kY[jt#$a]mh#YlUb#Q)[0yhw^t#%]qYV#UQrOZ#t2oaRPy#&XVvDQf_>P)S,{ensa#'Tkc3|yz,X:t*s|Yzv$(!!y.&kkPUe#)|yz,Tkc3sE}.XWi}W&,fx]Q#mitW#@T;oWl]u$-jdpc#qTXj#n.w8{]^cz$"),
(rowData% "[7c2g)x5W5R;o8s,g1]7b2f)S:l*T:p8r,f1g;r.{+T:z(S.z<^BX0h;W(QM_>b06{<}*f/r?b1^/`>P4v'VAU,x-s?P6=jBR)h4WAV,y-}CT.`-kBy4k2uFw6a4vF{+o+t:i1~-W<{4VCfKdDU7k=a9A}>l%c']Nr5p&jDS.a-`GT.`-aGQBa$o6X5Q;gR#y.q8bGt,~4hR#k7j#UQ#t,k6ZCz;}#VQ#u,j6sOV1m4f@l&{/tOU1l4bNs5q&mKeDV7kR#dDU7#uTnc%Qh~W%t$iBRntel%$qiZQ%|{ku$n'P*wYQnS#%m}vn$xaXd$`5m*Xlz^`$&icd]$tutQ$n5W$]shYX$'ewPz#pZbo#fHx>}RUw^'(a]mh#lo}]#d'Q/g{lmj#)]qYV#hTkKm$U5kvzwU$*XVvDdiW:y+f.uqons#+Tkc3`}s(X3n(ec`aQ$,!!}@Z'w{xPf%.^rf.XVvDw6a4iv__{$/njQ0i}aF{+o+uTP|e#"),
(rowData% "w5j$8{Gr$j$[7'!x5!)o8+']7()S:%)p8(#g;/x#T:X$Az<6Oh;N4_>R#G{<o$]$}CR#Z%kBQ#HbE&.~C+$uF$2cE1)YHO2vF#1l6k$/~7!*SJj$(c9&*u:S$JTJP$Q#Y<?g#l=S%[#hKs%+P?Q#H_NR#GYCR#G`NQ#HmDG[%PF.%VQ#<a%WQ#;`%vHs%Z$jR#W%V#ZJ<LmKr%,kR#X%U#!sd^R$fYhy#^'S$}|}R?#ewPz#bnTh#')aW`P#$a]mh#^SqU#%/Xxyj#%]qYV#Yh^D$+qunS#&XVvDzzP=y#j$RQaX2'Tkc3v`m+c#=Rl]s)(!!q%e#RV]~4,^SqU#k^g^#!R&aXXV6-lo}]#oxyo#'0}buk#.pZbo#sd^R$/*]_er#/tutQ$w~pd$Q#!uYbW'"),
(rowData% "w5sc%P_${Gf;u:[7LDx5/$o8{#g#]7U$DS:S(s-p8z#f#g;`r#qS%T:We&Z;z<pV$X^#h;f]#W^#_>YS$aO{<jy#`_%r?Ya%^b#`>VJ`T%bEsm#dw#~Coc&y*uFk'l6cERs(RZ$YHg;t:vFj'm6l6dc%Q_$~7Z#f#SJZb%i`$X<w~$hu#k=}n$ap$gKtn'vJl=_b#W@~>TY#PU$zLbk$ve#c@Za%_b#_NYa%^b#lDYa%^b#`NZa%_b#mDdR#eX#PFta*l3sOZd+vFYJYb%h`$z:]k&|FlKQY#gV%mKww(n[$PMck$we#uOYd+wF!gxkT&dooq%]x$uw$sT~iy5#X]_|%`T]`%>FRbW|%$Tqzj%[ix|$+Z$mzp[,%PVhX%W}ek$~)],Vqys_#&{jTv$xaXd$hW({m%VTT~aE'w~pd$tutQ$Wd%!wgg]z2(sd^R$pZbo#t|%~_$}vPTp8)oxyo#lo}]#Sg$nf&auWP^;-Tkc3!cQ(jn#mxcv}@.!!mx(et#u^rZ[E/!Tkc3{5W&itV]p#"),
(rowData% "w5Pl$kw*{Gr^$_`$[7o&X5x5|4m(o8k'k:]7h?f,S:`[%k:p8j'j:g;U?{?T:rR%fg#z<r8Z(h;q&[9_>WS#|K{<w=fAr?[}#US#`>ky%Uh(VAn3xp#s?Pu#}.jB^(z[#WAZp$P<}Cg~#ULkBV>ia#l6QX$W~*~7y:p*SJXn#yW+X<e:n(k=S'];gK`5l4b@]*XFtAUf$z3zLy]$[4uAk)uh#XCv7l&_N]0Wd#tHs^$^`$rOr^$_`$XJWn#xW+y:T_({MkKzo&}Y*lK]T'`v)S?bv$Td)~Lx]$]4oDf~#VLuOs^$^`$cN[0Xd#!Tqzj%Qh~W%]/yW-wliR]Y##PVhX%|{ku$^0u;_VVvW%${jTv$xaXd$|9T0_d}c~$%w~pd$tutQ$za%!]YXTo2&icd]$fYhy#xp%jHZ`sZr4'ewPz#bnTh#Q4Q3gjjoo$(a]mh#^SqU#`7dl#kQdSZ*)]qYV#Yh^D_{#[k)qrgpmH*XVvDU|y2ac#zc#cZo{v++Tkc3!{i$zAq||jR/,!!ml$c6uh{ca/"),
(rowData% "w5WY&kU&{GtU%^{*[7lS'mb#x5ko%Wa&o8fd&rb#]7_n&th#S:bq%Sm%p8cm'XP#g;~[#jm&T:cq%Tm%z<sV'vQ)h;P]#km&_>Pc$~r#{<g3{P%r?TX'oL`>dX$Tc%VATj%]z$s?`T%mZ%}C$#bE`S#gX'~Chb)f+~7_6X(b9zX#k3SJmDr9k=Yi'{P&}>j+So#]Nur'va$tASj%[z$jDXw&u~#pOS^#gK}EaS#fX'sHeh$wa*TQ#tk%`X%lD_j$[u#UQ#V~%Xg&rOdi(zp$VQ#`4v^#uHa>g;iR#~+aDf@rS$[W&tOiv)eu#bNtr'wa$s6m:m,ZJlDs9kR#P,`D!ewPz#^Wis#|_)ru&y]~QtN#a]mh#YlUb#Qd#j}$XkRQu2$]qYV#UQrOw+hz$aPz`y0%XVvDQf_>P{#zl$]pj{f2&Tkc3|yz,ce$fP#sPane/'!!sc([d$XYaQ{B(|yz,Tkc3gt${]#qPZwl1)Qf_>XVvDo~$s_&cvurx<*UQrO]qYV#s6yU(ssTpcA,jdpc#ewPz#$#t`i0-n~Su#uok{#xe*P~&_yptVT#"),
(rowData% "w5{HY3{Gq)],[7e#;x5JZ#o8w$!]7'a$S:g#Lp8C_#g;Z*a%T:Y+i.z<s#}.h;Y*`%_>f%_){<r(d$r?l%q1`>|<`4VAv/c*s?m%p1jB^(JWAk%|(}Cn(~'kBu)t%YHFW(vF}(c%l6tIP2~7^#t#SJTKY0c9S$^#u:s)d/TJn's0l=P'h,~>e@R-zLdE9uA],d#XCf#{$qOt*f#lD}(c%bG|(b%uHf*S&VQ#g*T&nD/m$WQ#f*S&tOu*g#ZJdE9PMeE:!!!mP#|(u[cdY'#!Tkc3_$@y[hw-$^rf.XVvDq$a$qRU]3%b^y?]qYV#DZ$eV^^-&fx]Q#k^g^#Oy1wTW[s#'jdpc#oxyo#f(m+cvgg]#(n~Su#sd^R$Y,y&RoPV[#)rjgW$w~pd$j@n$iymwa%*vUzi${jTv$Y,^)oqobb#+zp^{$PVhX%r$S(gUsoC,~[q^%Tqzj%V#t+{QrpS#/hZST&mo]a&s)t$a^ehK"),
(rowData% "w5qH^3{Ge$}*[7m#?x5P#a#o8Z%$]7'q$S:o#T#p8Gg#g;]+s%T:`,X0z<m$m/h;[+r%_>|'g,{<[*p%r?f$o-`>Q;S0VA`0X%s?g$n-bE|(d&~Cu*r(uF`)W)cE_0W#YHd$|*vFa)X)l6pI}1~7f#Q$SJXKz/c9b$h#u:q*[1TJ^(u2l=o'z+~>a0a(zL~5k%uAu*r(kDt*s(~E`)m'rOa)l'wAk'k%sO`)m'aNu#W+S?o2r$bNt#X+~Lx0d(ZJxDx$PMyDy$!!!VK`*a|z]l&#!Tkc3m$Bsnka/$^rf.XVvDT%s$Zx{|5%b^y?]qYV#Hk$cXVQ/&fx]Q#k^g^#S#{3PaWk}#'jdpc#oxyo#n(y+wwYS_#(n~Su#sd^R$Y0u(aUchr#)rjgW$w~pd$h=d$keYeQ%*vUzi${jTv$x-f*{cdml#-`T]`%eifl%w#W-cPaV[#.dooq%iTy}%}(`*X`^wX#/hZST&mo]a&{&t#Rh}a<"),
(rowData% "w5~*U0{Ge+j%g;a/^'T:i@i&z<{1$h;Z&c'_>:){<*Br?B(`>5:VA6Bs?9*jB{$}+WAt-R(}CY+s3kBQ-t'bEd(V'~Cn(U'uFn(k*cEn/h6YHd+k%vFo(j*l6P+V0SJ~*U0X<j3%k=Y&f'gKu7k'l=x-s&~>%1zL}-b&c@)/uAV.S&{L|-c&vAEn$YCV*W&`N`)w(mDy1l.PFT6c1sO|Et$YJP+V0z:h@h&lKi7l+mK^MR&cNa)v(uO}Eu$!k^g^#hTkK6p3]W`hz#&!!yMEkTWaz&'!Tkc3V6e'cxg][$(`}s(XVvDB:sdXR&)diW:]qYV#.@iZa[%*hTkKa]mh#%JiuXQ&+lo}]#oxyo#x*P2wU^f}#,pZbo#sd^R$[6}-sz^_i$-tutQ$w~pd$S/!TVSrc#.xaXd${jTv$^6|-RwZii$/|{ku$PVhX%t$~&TTX^>"),
(rowData% "[7Mk#x5~#f$o8z#<]7Nj#S:[$r$p8c#W#g;5-T:@Q#z<-7h;<&_>*5{<2.r?>^$`>X%}$VAy%As?=_$jB,#WA#0}C0(kB-*bE&@~C/!uF2P%cEn%Z#b9:>t:|#o#SJe#[$u:k%V$X<'*gKd%^$l=%,~>`%h$hKe%_$uAv%4XC$'_Nu%-lD!'~Eu%'`Nt%.PF+r#sO,s#r6o#9YJd#]$tO+r#s62P%eG1~$#sd^R$d}YP$|$K]~iy1$oxyo#`cvm#MOX`nT)%k^g^#[wc[#Iz%_ink6&]qYV#W]PJ,^#qUuo('XVvDSql803cUag$(Tkc3~UY':)m}St$)!!u%@__vd5*tT`1Tkc3]%m#]{wm4+Sql8XVvD*.c~|i#,W]PJ]qYV#$0gaUj#-[wc[#a]mh#+@_w{d%.`cvm#oxyo#^%Z&aYi`="),
(rowData% "[7#w#x5|$S#o8`#e#]7$v#S:`%Y#p8>r#g;9!T:$Y#z<7-h;:+_>%5{<6$r??f$`>]&LVA{$f$s?@g$jB*)WA&.}C2#kB'0bE2:~C-*uFw#c$cEd$w$b9D0t:Gc$SJ&p$u:V&$X<!,gKU&-l=$,~>W&7hKV&.uA~$Z$XC#'_NR%S$lD%'~EV%|#`NQ%T$PFQ#b#sOR#c#dGv#b$r6w#c$s6V#^#ZJ%q$uOQ#b##w~pd$himb$~$DmYqx1$sd^R$d}YP$^#3{tl~(%oxyo#`cvm#r$|$P_wp6&a]mh#[wc[#7Y#eZil(']qYV#W]PJ$7issb$(XVvDSql823{^rm$)Tkc3tT`1m%j#_}eR6*!!k%!oae_4+~UY'Tkc3.&_~ib#,Sql8XVvD,.cuvq#-W]PJ]qYV#&BPdjh%.[wc[#k^g^#=Z'Tccs<")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo400
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo416
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "&2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3rY`xT$V#g#h#p]`xT$R^`xT$^e}ns8pkSRY)!#$d#%d#&d#'d#(d#)d#*+,-W;k#n#q#t#./0XFe#g#1{#V-V-")
private noncomputable def path1 := certify_kernel% (routeData% "%4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6U#V#rY`xT$fZ`xT$wZ`xT$TZ`xT$!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-h#Z?./012|Dq#t#w#z#}#i#k#3n#q2")
private noncomputable def path2 := certify_kernel% (routeData% "!1!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?0Z?Z?Z?Z?Z?Z?Z?")
private noncomputable def path3 := certify_kernel% (routeData% "!3!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</01i.e#g#2s+s+WI}H}H}H}H")
private noncomputable def path4 := certify_kernel% (routeData% "(3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$WVZfo3y#Z$!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-./w=e#g#0p#V-V-V-12]-x#{#zNw#")
private noncomputable def path5 := certify_kernel% (routeData% "(1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6y#Z$[$!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#m@m@m@./0~=m#p#s#v#")
private noncomputable def path6 := certify_kernel% (routeData% ")4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$^e}ns8_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$l$|[`xT$_]`xT$p]`xT$k[`xT$!#$%d#f#h#&'d#(d#)d#*h#y6y6+,-d#f#.i#s+s+/^Bw#012}(e#g#3Q$V-V-zQ#")
private noncomputable def path7 := certify_kernel% (routeData% "!0!~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8mX`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)!#$%&'()*d#f#h#j#l#n#p#+]8]8,-.{/e#g#/s+s+~DuDuDuDuD")
private noncomputable def path8 := certify_kernel% (routeData% "#03aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$p]`xT$_xxTf6pkSRY)!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;-.d#/j#}(")
def fs : List Pattern := [[[0,1,14],[4,5,15],[5,6,16],[7,8,17],[12,13,19],[14,3,15],[7,17,16],[17,10,19]],
[[1,2,14],[3,4,15],[5,6,15],[8,9,17],[11,12,19],[12,13,0],[0,14,19],[15,16,17]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,9],[10,11,18],[9,18,17],[6,17,16],[14,15,16]],
[[0,1,14],[1,2,14],[5,6,15],[6,7,16],[7,8,16],[9,10,17],[14,3,15],[14,16,17]],
[[0,1,14],[1,2,14],[5,6,15],[8,9,17],[11,12,18],[14,3,15],[10,18,17],[18,14,17]],
[[1,2,14],[4,5,15],[9,10,18],[11,12,19],[0,14,19],[11,19,18],[14,3,15],[19,15,18]],
[[2,3,14],[3,4,15],[7,8,16],[9,10,18],[11,12,13],[0,14,19],[11,19,18],[15,6,16]],
[[0,1,14],[7,8,17],[10,11,12],[12,0,20],[14,3,15],[6,17,16],[4,16,15],[14,15,20]],
[[2,3,14],[5,6,16],[6,7,16],[9,10,18],[12,0,19],[0,14,19],[11,19,18],[16,17,18]],
[[0,1,14],[2,3,14],[7,8,17],[12,0,19],[11,19,18],[9,18,17],[5,16,20],[19,14,20]],
[[3,4,15],[5,6,15],[8,9,17],[10,11,17],[11,12,18],[12,13,0],[0,19,18],[14,3,19]],
[[2,3,14],[3,4,15],[9,11,17],[0,14,19],[15,6,16],[11,18,17],[8,17,16],[18,13,19]],
[[0,1,14],[4,5,15],[5,6,16],[9,10,17],[10,11,18],[12,0,18],[14,3,15],[7,17,16]],
[[1,2,14],[5,6,15],[12,13,19],[0,14,19],[14,3,15],[10,18,20],[8,17,20],[19,15,20]]]
private noncomputable def ts : List Trace := [path0,
path1,
path2,
path3,
DiskCover.Shared.path53,
path4,
DiskCover.Shared.path15,
DiskCover.Shared.path45,
DiskCover.Shared.path12,
path5,
path6,
path7,
path8,
DiskCover.Shared.path55]
private noncomputable def db : List (List Row) := [(rowData% "w5n,z,{G}-bJS:$!g;q$t'T:V+T&z<q,h$h;9_'_>m*h#{<~#X*r?o4eA`>d+w&VAs#o$s?^%q$jBo#T%WAd&7}C`/g(kBn#S%bE;g$~Cb1f$uF~$T#cE<f$YHz#AvF8|#l6o,{,SJn,z,X<W$8k=B^)gKg#w(l=b+o#~>H^%zLk*o#c@r)z-uAq$W$_NR'T0bGi$JtHQ,TKUQ#i)|KXJo,{,y:W+S&kKf#v(f@l)Y8bNX2y9~Lj*n#cNY7|GoDs>~%XQ#h)}K!k^g^#hTkK_#^U#aQjth'%Tkc3!$!mZx*&!!w-p#edes_#'!Tkc3X,u$gPR]V#(U|y2XVvDm(o(cxQaP#)Yh^D]qYV#Z+]Fcd_~P&*^SqU#a]mh#j#a'cn_j=+bnTh#ewPz#t$m$ud_x4,fYhy#icd]$~0c%oy^Ro#-tutQ$w~pd$|1!k}wzq#.xaXd${jTv$d$b#_giv//|{ku$PVhX%d#n$isyx0"),
(rowData% "w5$![7n%f'x5{+U$o8:d&]7{%y$S:{H[3p8e)],g;e#;T:JZ#z<w$$h;'a$_>g#L{<C_#r?Z*a%`>Y+i.VAs#P/s?Y*`%jBf%])WAr(d$}Cl%q1kB|<`4bE~/_*~Cm%p1uFl*9cEe&x*~7-m$b9|)v'SJZ*Z%u:tIR2X<^#t#gKTK[0l=S$`#~>s)d/hKn'u0uAP'j,XCe@T-_NdE9~Ek+<UQ#j+;cGm*:q6l*9r6`#o$YJY*Y%WQ#k+<mKdE9cNeE:!]qYV#diW:$!Wl],#XVvDSql8](l)Pq{pS#$Tkc3~UY'e&j#y`oq9%!!aP#~(PrsSX'&!Tkc3_$@y[hw-'^rf.XVvDq$c$s{hd3(b^y?]qYV#DZ$eV^^-)fx]Q#k^g^#Oy1wTW[s#*jdpc#oxyo#f(o+aoun]#+n~Su#sd^R$Y,w&{o|~Z#,rjgW$w~pd$j@n$iymwa%-vUzi${jTv$b,b)epXac#.zp^{$PVhX%W&b+Z|xxU#"),
(rowData% "w5mH`3{Ge$R+[7s#Ax5R#e#o8g%$]7'y$S:u#V#p8Kk#g;k+{%T:p,e0z<u$}/h;j+z%_>t(c-{<p*Q&r?S)m,`>f:`/}CQ+P#kBV%S2bEU'W%~CV(t$uFd)[)cE]0MYHd$Q+vFe)])l6nI{1~7l#W$SJ]Kr/c9j$l#u:{*j1TJ`(X3l={'z+~>m.y'zLh4R&c@T)l,XCS)m,lD{$u#~EU+V&rOZ(z'ZC}%g'sOY({'aN]$b-S?o4z%bN[$c-~Lb2f)ZJzDd%PM{De%!!!RK^*Ttawk&#!Tkc3u$DRbY[0$^rf.XVvDa%{$_Sod7%b^y?]qYV#Jq$c`vp/&fx]Q#k^g^#U#a4gi]uP$'jdpc#oxyo#t(R,RayW`#(n~Su#sd^R$f1a)TSUfy#)rjgW$w~pd$jAr$Vwozf%,[ix|$a}RZ%z'S1]~|st#-`T]`%eifl%P#|'k`|e@.dooq%iTy}%w(Y*mvb{W#/hZST&mo]a&P't#}`vt<"),
(rowData% "w5{})YZ$[7TY#h+x5ZB]Co8R@Y%]7}&T?S:{y#aW$p8[7oX#g;eU#o(T:U9]Z%z<_Bw]#h;dU#n(_>QD{w#{<[S#h2r?tP$mh$`>pn%~m#VAhj#kCs?zY#Qw#jBYk$U(WA`7Wt%}CQ6h,kB_.bS#~CgX#tt$l6Up*}g#~7v8j9SJ}W+bOP8YGP&c9t*dU#TJPP#eQ#l=}2^L~>s_%ZU#hKpp%z*P?PS#U`#c@mKm4{Ll}#iLd@T`$WT#vAyP$mQ%|L|`&d|#ZC{^$iY#mDdD_P%aNfj#vY&YJz^$qX'z:tb#lb'lKqp%{*ZJQy)rZ'PMk_({P#cNgj#wY&!!!{})YZ$q[pt}J#!Tkc3_z#s9oZw_s+$`}s(XVvDPEy;gVzZd&%diW:]qYV#od#Pa%wv}RP3&rUeAk^g^#_>{a%Tqno~1'vpwR#oxyo#U5XV#iwiln'(z[[e#sd^R$^v#cg#ucre|,)~vnv#w~pd$fo'mJVh|et<*ScRY${jTv$dt$fT#sbs^{/+W}ek$PVhX%jQ%^z%VXweS9,[ix|$Tqzj%r)z^#_d`VV(-`T]`%X]_|%gX#tt$PPP|T0"),
(rowData% "w5bV%R}%{Ghe#bV$[7~n#mKx5Yi#hc#o8|]#Z-]7SM|R$S:ju#rn#p8q1l_$T:x4[W%r?z&Q4`>a~$d3VAo~&r|#s?{&R4jB]Z#|-WAg=wD}Cun$e&kB]&i{#bEo^$_I~CjLqa$uFeKXY#cEnV#XAYHie#cV$vF[]%Z+l6mo&hj$~7kg#}a#SJWW(kX#P8iT#l+c9]McS$TJtQ$tx#~>`~$e3hKa~$d3uAUl'{X#XCh_#jo#_Noz(o7~E~V#fi#bGwa$bc#rOvY#y{$XJ{EdX'y:eY$Pv&kK`~$e3nDYr#Uf$tOyi#T:bNa*R|#uOQ1|e%ZJRd)ox'cN~S)pc$!{jTv$ScRY$zk&ov#mikxQ9#w~pd$~vnv#YX%z8{V`[Q1$sd^R$z[[e#QZ$rv#ZzPoc/%oxyo#vpwR#xe#`}%]yU`r5&a]mh#hTkKx4[W%Paz^y0)Tkc3!ey$fE]ulps0*!!kT'pj#o{j{X<+!Tkc3sv#y8X|UWa+,`}s(XVvDRs$}P$ibsmz1-diW:]qYV#Tb#PZ%uYSk`2.hTkKa]mh#Y-ay#Xjetw*/lo}]#ewPz#rv#m`$Rnv~w/"),
(rowData% "w5~l%[^#{Gu8W]#[7Wg#u'x5^_#xq%o8^Fd4]7s@t:S:n+bx$p8Th#~)g;c*^g$T:oh&UOz<PEbMh;gk#V0{<y|'o[$jBgj#in%}C}/kT#kBQ8y-bEv^$cU(~Cvi$s&uFr?q_#cEYR$j-YHt8X]#vFjl#Yl#~7eGP5b9tBe<SJn&dOX<xs#XX$k=xq([_#gKsf*zIWCdS#bz%jDyZ$^Y#pOdW#qT'}EPu#rn%aG_[$i.TQ#^Q&Zb%p6_{&VP'WJp^&k_#UQ#l>p_(PFRk$SZ$VQ#UY#ea$sOza#`(YJac&U1z:~^&iw%lK`&bh%XQ#Rx'R=mKbb*_b&uOai$`}&!sd^R$z[[e#YU%dj$u|aVv4#ewPz#lo}]#fu$Sl%X]V][7$a]mh#hTkKj'YMgUkfd&%]qYV#diW:e^#bQ%y`W{b1&XVvD`}s(Rq&df%eTj[]='Tkc3!g`$[?a{lPP.(!!y|'o[$kT~vk@+diW:]qYV#gj#in%wt`ug4,hTkKa]mh#S*ea#wbaSc(-lo}]#ewPz#nw&VZ(oR^rvF.pZbo#icd]$|p$VS#_ljzi//tutQ$m}vn$`T$Q1Pwyjz+"),
(rowData% "w5R%Z?{G[3w$[7o&q-x5S7!o8t(o.]7n&p-S:S>f#p8n$W/g;v,}%T:p1v:z<[,e#h;w([,_>U*h-{<],d#r?l(r-`>m7^(VA{#Q+s?})g'jBs4Q:WAX9a<}CP+Y(kBg#R,bEcA{0~C~)X/b9e+:t:y)cISJ^3zIu:{ES/X<P&_(gKzIu(b@`#](tAS;^3zLe<R-XCY6P0kDO|(qOZ7Q)~E[3w$tH]3v$q6R4Y?XJ_3{IVQ#`Ep,QFU0r3WQ#aEq,tOY7R)mK{It(T?f/w3PMd<Q-!PVhX%zp^{$Y0RBebdzw%#{jTv$vUzi$d2q-w[tuY$$w~pd$rjgW$d-NyTby[#%sd^R$n~Su#r@n0kxpyr%&ewPz#`cvm#h<x6mSZ`q%'a]mh#[wc[#d%v*uU~uQ#(]qYV#W]PJV$|.]jk[e#)XVvDSql8P1Q4{yodk$*Tkc3~UY'y+j%VnS}V#+!!{K_$qjw^p&,~UY'Tkc3g,w%}_x[Z#-Sql8XVvDc9T>TgueP&"),
(rowData% "w5TBud#{Gl9_+[7X|#Va#x5bg$TQ'o8sb#Xx#]7xb$^6S:pQ#R|$p8rb#Wx#g;px&ws%T:dY%[o&z<[l$]d$h;[j#Ui'_>Sx%f={<]l$[d$r?|v$z^#`>Xa%lh$VAQNz~#s?T`$Z.jBQV#YW&WA]c'Zh$}Civ'j|'kBRV#ZW&YHm9^+vFVn%yq'l6UW%nX$~7q6vKSJeq$gT%a@y8qQ#sAYe&^9]Na|%b:jDhv'k|'`Giv'j|'aGne+q,o6e|&Y]&gR#Zh&iQ&WJt{$^z$x:V[&Zr#jK`_#TX#R?{8TU%aN`|%c:}Lee%fn%^<}c(_t#~Lde%gn%lKh}$tc'ZJa,W+mKy]&qZ&kR#Yh&hQ&!Tqzj%~[q^%g*Tn#c[Zb^*#uTnc%Qh~W%Y;Zb(P~zqdB$qiZQ%|{ku$UP#yc#Z|xet*%m}vn$xaXd$dd$yS#TfPwe/&icd]$tutQ$US*dK]dw{VK'ewPz#pZbo#hV&xT%R]`U[<(a]mh#lo}]#v[#rP%_jzxj2)]qYV#hTkKZ:hv%akrUi5*XVvDdiW:Rb#pr#gytSY-+Tkc3`}s(Z]&~n#VR~lX9,!!k|(`u#o}mjpE/diW:i}aFsV&kh'oxtgvD"),
(rowData% "[7t$2x5p%x?o8|#W$]7u$1S:'b#p8w#'g;z#~(T:g@9z<w@`3h;{#P)_>e+|${<u%k(r?y*Q#`>1k*VAy.Ds?[+a,jBu*_5WAx.C}C&i+kBl*1bEW5e6~C^1W,uFt.s*cEv8h3b9(_$t:`@{#SJZ@Y&k=lDu,}>n%[(yL]Hh&~>d'@b@4^+zLR'o*XC)|4kDZ1@qOQ1_4bGu.r*p6t+k.UQ#~$v%q6g/_3XJY@Z&VQ#s2h7QFPLz$WQ#r/a;tO[>d8PM^MU&uO_MV&#a]mh#fx]Q#f(h?XWb]X%$]qYV#b^y?Hh${vnw.%XVvD^rf.q#h#{^r~,&Tkc3!k>h)]QXRX%'!!sB`,XUTXo%(!Tkc3Z/m%m^Yzf#)^rf.XVvDi*i)w`hPY#*b^y?]qYV#m%T-]hPdZ#+fx]Q#a]mh#S&k4ydXPP$,jdpc#ewPz#h*X+sftl_#-n~Su#icd]$fD],sY_Su%.rjgW$m}vn$lEt*wvqgx%"),
(rowData% "[7n)e#x5t,^7o8Y)~$]7V'b(S:^$|%p8]&|#g;v&x(T:k0r#z<w*j,h;w&y(_>Fx${<sC].r?u&z#`>Ey$VAT$-s??g#jB{%X%WAh$Z#}Cg%Z%kB`&DbEh0o8~Cf%Y%uF^2c/cE~,['l6q)d#~7i$}&SJY,h%c9}$}&u:[.q'TJ_+n,b@U&6tA6M^Nq%:aG_2b/o6T%s8TQ#b5`+~Ei;b3UQ#[8w7rO[%d&ZC6z%sO]%e&aNp%9p=jLp#jR#kLq#XQ#oKf.ZJLX0kR#jLp##ewPz#jdpc#d4x5qS_Wx$$a]mh#fx]Q#S$b+ci^iP#%]qYV#b^y?}#z'iTxT@&XVvD^rf.s+l*}nTza#'Tkc3!o/p%ifzRi#(!!iDc+i^_`x%)!Tkc3P&NZwVY6*^rf.XVvDe#Z#X]PR++b^y?]qYV#c#c&kl`Z8,fx]Q#a]mh#I}%_vzl5-jdpc#ewPz#~3e5okqVu$.n~Su#icd]$^=V*kfxx~$"),
(rowData% "w5$![7l~#]^%x5rv%SQ'o8la%av#]7m~#[^%S:z['tv(p8ma%`v#g;j;Y2T:wFYW#z<S0S>h;uCc&_>o+x:{<c5c0r?oa#j~&`>kn(_n'VA}^+QX#s?na#k~&jBT*GWAOg+}C_,g&kBn*V(bEk$s2~Cf+FuFsFX~'cEfP+_x$vF!#t:sV){i&W<Y*w-fKh}(ru&k=^'q/}>Yx(dT'gKi}(su&tA|]+kNWC<^'^Nc]+[IkDG['}EZ^+~C_Nb]+]I~E^1Qg$bG$#rO]1Tg$cGtFS~'q6uFT~'r6{P%~MWQ#np$Te%tO[1Sg${:np$Te%XQ#op$Se%!w~pd$tutQ$$!Wl],#sd^R$d}YP$`v'vr#qP]hVA$oxyo#`cvm#~a#zf#y_jl`,%k^g^#[wc[#^z#Un*PTXobO&]qYV#W]PJ]-dh#kqoRr)'XVvDSql8q5p9m^vhb%(Tkc3~UY'R?f,{nZwb%)!!ZP*s?m|yfUK*tT`1Tkc3_|)iv%}sogTO+Sql8XVvDT)o*iRhbZ#,W]PJ]qYV#o#m,q}zUX#-[wc[#a]mh#z(i3V[z~R$.`cvm#oxyo#rY*gw*V]}}{`#/pZbo#sd^R$!#Wl],"),
(rowData% "w5u3p3{G]0i4[7k'[(x5o$Z+o8P,K]7j'](S:o/}>p8Y*s&g;_)})T:l*{/z<X(T+h;h-U#_>x.V4{<W(S+r?~'m2`>x6|4VAU;}$s?P(l2jBS6x'WA]'^=uFU-r-cEVD|1YH]$j2vFV-s-b9t#v%t:a8z.SJj6s2u:b=|?X<Z&v(gKX9uFWCT6y'|Er;{$^No't*o6d6g*VJk6r2TQ#']*jKW9tFQ?sCH|Lj,}EPFb*R/sOb2Y,aNu:v$xAy5a:bNd@m-~Lk,|EuOc2Z,wHh2|#XQ#([*!!!RBHTpqlk%#~UY'Tkc3Z*}$aQpSN$Sql8XVvDe&a'of{RE%W]PJ]qYV#e'qCVQl[s%&fx]Q#k^g^#^#y7{sQjc$'jdpc#oxyo#`'})y|UbR#(n~Su#sd^R$Q5R+P|mb_$)rjgW$w~pd$x<`$kqfV}$*vUzi${jTv$U5n/u|rmk$+zp^{$PVhX%v0WCipSb~%.dooq%iTy}%P9p=g|Sr|%/hZST&mo]a&c/v&eZ{wj#"),
(rowData% "[7k'Q+x5mJm,o8g)l)]72m,S:V2a%p8f)m)g;{5Z)T:r2u1z<g)g=h;`4f#_>{%e3{<h9p$r?f2Z7`>z,Y4VAf(Z+s?b)b1jBx-o#WAg(Y+}Cl,b4kBc*l)bEQ+f'~C_.b9uFE^1cER-o#l6W1o:~7z'j#SJT7S9X<j#r'k=R8u#gKf6}%l=~'j<~>P)FzLOu;XCg%}'kD`>o;_Ny:lAlDo<V2~E~#w%rOn:|5cGF_1q6d;[EsOo:}5YJS7T9z:>U5lKg6|%g@y9v'cNx:mAPMP#t;#!!XP#k#gaoXW'$`}s(Tkc3w)P%qsYfL%diW:XVvDo*},q[zsi#&hTkK]qYV#X%P9Vdopj$'lo}]#a]mh#x,P<TQVwT%(pZbo#ewPz#l5s0a|r_q$)tutQ$icd]$b=P%wSxmQ%*xaXd$m}vn$x/W(wYp{o#+|{ku$qiZQ%b'j)k|jSQ#,Qh~W%uTnc%Y$~;PRV]y$-~[q^%Tqzj%]%x>]zUnX%.SwTp%X]_|%],n/VXyXy#"),
(rowData% "w5p/y3{Gv1W([7^&}'x5|.n*o8p%g#]7*`&S:[-d0p8y%x'g;Q$)T:'p2z<EW%h;R$*_>$9{<T#/`>eJQ-VAq.x&jBu#`$WAy$m%}Cy)V$kBt#a$bEq+*~CQ'q,uFm(T:cEp+)YH1}*vFl)_#~7V&l#b9)c&SJ|%t$k=/g%}>fJk-gKuJQ1`GP#b;rHX2t$SQ#W3X>o6o<Y+VJf-X3TQ#W1|)WJe1b0x:c-VAjKv<r2mDv$v.iR#w$w.xAj1]#jR#k1[#XQ#aBY6mK|/uAkR#b4j-!{jTv$ScRY$h?q-qul`Z%#w~pd$~vnv#[3p$kY[mt#$sd^R$z[[e#h%x$eTsX7%oxyo#vpwR#b)^6ac`wX$&a]mh#hTkKW$x2y}mdr#']qYV#diW:]#~$VVoW1(XVvD`}s(V#GyX]i()Tkc3!eJQ-]hiqh&*!!q.x&RZ{Yd#+!Tkc3o&]#Vzdy9,`}s(XVvDT(g&XfQ^E-diW:]qYV#o&y,ir[YY#.hTkKa]mh#S%{9]Zule$/lo}]#ewPz#|)],uqTm_#")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo416
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo432
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "&4TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$V#g#R^`xT$^e}ns8p]`xT$!#$d#%d#&d#'d#(d#)d#*d#+,-d#f#.i#s+/0dFq#t#w#z#}#Q$12qR#e#3{#")
private noncomputable def path1 := certify_kernel% (routeData% "!4!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</01i.e#g#2s+s+WI}H}H}H}H}H3")
private noncomputable def path2 := certify_kernel% (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)k[`xT$|[`xT$_]`xT$Y[`xT$aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<012o9e#g#3j#V-V-kJaJ4")
private noncomputable def path3 := certify_kernel% (routeData% "-5TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$k[`xT$|[`xT$_]`xT$Y[`xT$r%S&T&!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-j#V-V-mCcCcCcC./0d#f#1i#s+234qM")
private noncomputable def path4 := certify_kernel% (routeData% "-4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)r%S&T&!#$%&'()d#f#h#j#l#n#p#*+d#,d#w=w=w=-./]8e#g#0m#V-V-}KsKsK123ZE")
private noncomputable def path6 := certify_kernel% (routeData% "/5aw^hx:^e}ns8~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$mX`xT$TiSRY)|[`xT$_]`xT$p]`xT$k[`xT$f&v&!#$%&'()*+,d#f#h#j#l#n#p#r#-u#e<e<.y#w=w=w=w=/01m@e#g#2j#V-V-34")
private noncomputable def path7 := certify_kernel% (routeData% ".,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8e&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+g1")
private noncomputable def path8 := certify_kernel% (routeData% "'0TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8h#x#k[`xT$fZ`xT$wZ`xT$Y[`xT$!#d#$%d#&d#'d#(d#)d#*+,}6j#m#p#s#h#-.d#/d#")
def fs : List Pattern := [[[0,1,14],[2,3,14],[4,5,16],[7,8,17],[10,11,19],[11,13,20],[16,6,17],[20,14,19]],
[[0,1,14],[3,4,15],[5,6,15],[7,8,16],[12,13,19],[0,14,19],[14,3,15],[19,15,16]],
[[0,1,14],[1,2,14],[7,8,16],[14,3,15],[15,6,16],[12,19,20],[10,18,20],[14,16,20]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,17],[12,13,19],[0,14,19],[7,17,16],[14,15,16]],
[[0,1,14],[4,5,15],[7,8,16],[8,9,17],[14,3,15],[15,6,16],[18,13,20],[10,20,17]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[8,9,17],[12,13,18],[10,18,17],[15,16,17]],
[[5,6,15],[7,8,16],[8,9,17],[12,13,18],[0,14,20],[3,15,20],[15,6,16],[10,18,17]],
[[0,1,14],[4,5,15],[7,8,17],[9,10,17],[13,0,20],[14,3,15],[14,15,20],[15,16,17]],
[[0,1,14],[1,2,14],[5,6,15],[7,8,17],[8,9,17],[9,10,18],[14,3,15],[14,17,18]],
[[0,1,14],[3,4,15],[5,6,15],[7,8,16],[11,12,19],[12,13,19],[14,3,15],[15,16,19]],
[[0,1,14],[4,5,15],[6,7,16],[9,10,18],[12,13,19],[14,3,15],[10,19,18],[15,16,18]],
[[0,1,14],[4,5,15],[7,8,17],[8,9,18],[10,11,18],[13,0,20],[14,3,15],[15,17,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,17],[8,9,10],[10,11,18],[13,0,20],[8,18,17],[14,15,20]],
[[0,1,14],[9,10,17],[12,13,19],[14,3,20],[5,16,20],[16,8,17],[12,19,18],[10,18,17],[14,20,19]],
[[3,4,15],[7,8,16],[9,10,17],[0,14,19],[14,3,15],[5,16,15],[12,19,18],[10,18,17],[15,16,17]]]
private noncomputable def ts : List Trace := [path0,
DiskCover.Shared.path56,
path1,
path2,
DiskCover.Shared.path57,
DiskCover.Shared.path57,
DiskCover.Shared.path57,
path3,
path1,
path4,
DiskCover.Shared.path47,
path6,
path7,
path8,
DiskCover.Shared.path13]
private noncomputable def db : List (List Row) := [(rowData% "w5xy#Su${Ggl#l{#[7~(Y/x5Z0z*o87h:]7o>1S:y*|-p8k0m'g;ii#|U$T:Zg*]m%z<}C`<h;V&VJ_>Xf#~${<QBaOr?Tf#a<`>h[#oBVAiDR_#s?hY#Y(jB{JRU%WA^y$~i#}Cxb'c}%kBzJQU%bEWs$R@~Cl`#pa$cE!$l6ok#P~$~7n7k/SJ~T#j]%c9S0{4u:Sp*^a%TJX~*c|$Y<nm#w[#l=z#~4zLko#vHc@j-U6uAuU$},_NYy#X+lDgr(pl#~E}5XEUQ#dW)iHPFZ_$[d#uHfl#m{#iR#rB`9~Ljo#wHS?n+n?bNZy#W+kR#sBa9ZJWy)X1XQ#eW)hH!k^g^#fx]Q#b/pq&eVrxv9#]qYV#b^y?Z)U8yxyne$$XVvD^rf.X>x:}y_y|%%Tkc3!e9`(RYu]m$&!!sP,_g#XQ_seU#'~UY'Tkc3THu/Tevbe&(Sql8XVvDVEaLs]kqQ()W]PJ]qYV#k+P^#iYzpj(*[wc[#a]mh#~6wW#Zgyl`(+`cvm#ewPz#b~#Rk#mZdbt.,d}YP$icd]$t](aI}WgR~A-himb$m}vn$tS&nq#yjvj`8.xaXd$qiZQ%!$Wl],"),
(rowData% "w5q^&eI{GT-mg$[7ZW#{%x5p'i`$o8wR#w5]7vX#c<S:tY#]a%p8vR#v5g;f%yl#T:vU%}P#z<xm#}m#h;^Y#nX#_>Qb#a0{<z?WU#r?rs$d&`>|w#lv'VA~7^-s?m/lW#jB'#WAe`#pU%}C##kB($~C$$uFe}'fW$YHZl#^/vFsEPMl6SGr$~7m#^@SJgERCu:i#[BX<u]#Y5gK^_#gU#l=u]$t9~>PZ%]h'hKtg'f~&c@Vf$R]#uAdIPb%{Lpl#Qn&bGWs(gZ#tH^w#^Y$UQ#gk*wNq6za%YV%XJq_%X-VQ#Z$Rz$YJWT&YNz:T_&|o%lKz+Xn&XQ#pm*xx%mKPQ)WEPMql#Rn&!]wq_&dooq%ui&Ra%}TzRa<#X]_|%`T]`%iQ#ed${kg|^.$Tqzj%[ix|$~'ZP#Zm`rr&%PVhX%W}ek$l]$e{$}k^t^3&qiZQ%xaXd$^Y%wm$ktiPa5'm}vn$tutQ$Ww$_6R[meb/(icd]$pZbo#|P$vFVvqSW,)ewPz#lo}]#pl&Q{'yplaPE*a]mh#hTkKb*zc#eZZqn(+]qYV#diW:_`#rU%yddPy1,XVvD`}s(&!]f}+-Tkc3!$$sdn%.!!e}'fW$]tirn@/!Tkc3}a$q?_trpW."),
(rowData% "w5]U*Sf${GZ#e&[7T[#x,x5sBcEo8uCS&]7]&TBS:gg$wZ%p8v<qZ#g;T^#c*T:S;yx%z<PQ#_Kh;S^#b*_>dz#i^%{<~P#^Kr?dp$}Y%`>zS'UP$VAds#_?s?QY#~u#jB^{#qX#WAhr#by'}CS^$`m#kB_{#pX#bEU:`-~CV]#`g#uF(Y?cEV:a-YHY#d&vF{T%WDl6~v*qp#~7t9r;SJu`+|U#P8jGi&c9|(lV#TJiNTR#b@gy%|c#tA}f%T['zLda)Uw%VJx}$T^'w:b|#pT)iK]{&mv#jK[{&lv#Q?a~(b^#|LSS$PU%cGQU%cb#iR#RU%bb#nD}P#qT%jR#|P#pT%ZJd`)YY'PMid+VCkR#ST$Tg&!!!gV*na$cy^nvK#!Tkc3w|#i:ehedQ,$`}s(XVvDRHP>o|Xku&%diW:]qYV#oz#if&VwUup8&rUeAk^g^#PD]R&k]ShZ5'vpwR#oxyo#S.{B{]ftj%(z[[e#sd^R$d{$Zc$TPjPo3)~vnv#w~pd$`t)wY#akRmrF*ScRY${jTv$f|$pW#kY{uu0+W}ek$PVhX%vn%pp&{Xtqs=,[ix|$Tqzj%t2Qv$alZyY/-`T]`%X]_|%PDpr#T`gsu*.dooq%]wq_&]:x3PUXrR%/hZST&muff&qS%lHijlwv1"),
(rowData% "w5}~*Sz${GR/R<[7q.`&x5R+Z,o8m<V#]77X4S:e.R)p8l&a-g;PT${@T:f}#eP&z<{4yp%h;~S$z@_>r5kb#{<xf#~-r?dv(o|#`>ht$n|#VAEw#s?l-t(jB~#.WAFv#}C)&kB0IbEr^#h2~Cq{$[S(uFS=fS#cEs^#i2YH`#p5vFo:a/l6va&Rh#~7Y.v/SJRn&YY#c9~7f.u:Rq#fW&TJQZ#}d&l=}R#xd%~>]Y%T<zLY]&ux$XCq#>kDh{$XS(_Nwy$tS(bGe$VFtHp-`(UQ#]+t?q6Ww&wW#XJeQ'lv#VQ#[+u?f@RS)xu#bNvy$uS(~LYX&z]&ZJde*Ud#PMee*Vd#!!!P^+Q`$}`{dpQ##!Tkc3s7y'XcXid$$`}s(XVvDV<_5Zo]r^%%diW:]qYV#w)c4kat`Q$&hTkKk^g^#i'ap&apf]W9'lo}]#oxyo#Sp#}P%RsPwS3(pZbo#sd^R$lz#kU#}ZUq{,)tutQ$w~pd$|k+!mibocQ#*ScRY${jTv$b.|&{vu[a#+W}ek$PVhX%Y#j#_gS]+,[ix|$Tqzj%(EmzjR%-`T]`%c^Xr%}m#td(c[h}uB.dooq%gxkT&oB|Bc^fc~&/hZST&muff&_9`(ZhZql$"),
(rowData% "w5}W*W`&{Gs{$Pu#[7y/r(x5w)o.o8a4x*]7x$i:S:kZ#ZT%p8`4y*g;kHa9T:[D_[%z<_.q8h;f;J_>`Dsd#{<hJr7r?U@{b$`>zQ)Sc$VAdv#{Is?z'nP$jBtb#g7WA<j|$}Cj_#hs#kB{b#WQ#bE-'~CNOuF%#cE.(YH#!vF&$l6t`*iR&~7~,t3SJuk*ro%X<S/Y:k=Z>MgKU1X;b@RF[3tAo)ym$zLpMl[$uAZn#Y;XC'q;_NSn#7WJtk*so%x:^8h`(jKTS+uo$kK|r*|Y%R?]u)aN}LqMm[$vHp{$~t#jR#q{$Pu#oDm^#it#kR#p{$~t#cNTn#8!!!qT-Wj$RqtaQ[##!Tkc3q7{'c}ied$$U|y2XVvDg1o1X}twa$%Yh^D]qYV#ZHT^%Zp~ls2&hTkKk^g^#_&os%e]hyj4'lo}]#oxyo#W/k9Tkrbz$(pZbo#sd^R$xm#PNPYYa`+)tutQ$w~pd$Qq))ao}lRH*xaXd${jTv$`|#rV#]Tz{V-+|{ku$PVhX%Yb#Sg$RZb|P0,Qh~W%Tqzj%a%pt$gn}mr/-`T]`%X]_|%BU#eguq'.dooq%]wq_&*&ib}#/hZST&muff&$$sdn%"),
(rowData% "w5BG{Gy$g#[7,'x5$,o84#]7).S:V#y$p81*g;4DT:1>z<*T#h;I*_>-@{<9+r?3_#`>b#^#VA|#4s?4^#jBC)WA*I}COx$kBT#f#bE%#~C2;uF#'cE&$YH$%vF&$l6C>~7#'SJF7c9#'u:H1TJE8v:l#U%Y<8KhKV#R&m=2IP?o#@iK~#,vAu#8YC1o#`Nd#U$cG#&uHz$b#sO}$_#nD@e%tO|$^#bN_$U$mKJ[&cNI]&!!!k%@oae_4#!Tkc3.&sin`#$U|y2XVvD,,yhwh#%Yh^D]qYV#FR%{XWi1&hTkKk^g^#$a#}^Yo('lo}]#oxyo#A]#mabU)(pZbo#sd^R$E6oaWc&)tutQ$w~pd$t#!Xohv**xaXd${jTv$j#Kksr|*+|{ku$PVhX%;Q#ioXx',Qh~W%Tqzj%&`&kanf7-`T]`%X]_|%.=RQYT%.dooq%]wq_&$%Ti]0/hZST&muff&(#atv@"),
(rowData% "w5gwm4j~o*{GkfS(i~n%[7%!x5&$o8+!]7&!S:uzU$odc*p8,!g;VVg#aw4T:ti_#qy~'z<eW@i^z#h;UVg#`w4_>~ZO}dz#{<jSb#xm9r?~R^#{uV'`>tVQ2ruV'VAU|z%Rk}#s?~o+|Yc&jB[fq$qYJWA}w)xee'}CSfl$xsl%kBeWs$xgR$bEz%l#~Co,v,uF[#S$cE{%m#YH79vFNV#j=V{Bnob#|>oUi'sTS$fKtQ[(SeAa@Psg#|kDsAoW,oYm&yLnzq#pmx%tAi{h%v_V#WCWq#X^X#^N`Zg%`}#aG0NsHSfS(~}n%qOueS(R}n%p6jwm4i~o*hR#kwm4h~o*y:~aG`_c0kKkYe5w_r'iR#jwm4i~o*lKtWY/ryQ'S?V]g-R]X#~Lozq#qmx%oDeZl$q~l%uOteS(Q}n%cNaZg%a}#!!!R_q:QPQ'}ggVQzs$#!Tkc3!$Wl],$U|y2XVvD'!dtv@%Yh^D]qYV#P{U$odc*sp]TbxL&hTkKk^g^#al)Rrc(i}Zv|pA'lo}]#oxyo#p}GXfg#mWfnVd*(pZbo#sd^R$j_a$Tvb#eyo`oh/)tutQ$w~pd$tY_3*sWUThlx#*xaXd${jTv$UmU&znd$eQWoWo9+|{ku$PVhX%^mi$W[k&i~X^|w;,Qh~W%Tqzj%aq(r[o'XVm[f~=-`T]`%X]_|%s(d.cP^}a#.dooq%]wq_&o$7aUvs*/hZST&muff&8>T`c:"),
(rowData% "w5m/e:{Gx'w'[7&,x5'$o8*4]73#S:h#R#p8)3g;r0i+T:l>h+z<n)T#h;f$Q)_>[,m%{<@|6r?p+j3`>],l%VA;Y#s?e#GjB%Q$WA}$'}CLQ#kBc#6bET#~%~CoI_0uFy%t%cES#P&YHR-g%vFx%u%l6j/d:~70)SJ]/m:X<Z3f$k=P)y5gKY:b3b@]*c4tAb$a#^Nx'r5XC^#m#kDjJ[/_NyKo-tHW'^+p6&#hR#T'a+XJ^/j:y:V@g*kKv2T2YJ$#lKR'c+jR#S'`+mKPFS*cN~ET*!c^Xr%`T]`%s)]@ejPba%#Tqzj%[ix|$#.RmxY#$PVhX%W}ek$+2{]jv#%{jTv$ScRY$p#@gTle*&w~pd$tutQ$`M!k_{ao&'sd^R$pZbo#U,|'qrxT]#(oxyo#lo}]#l+`3uogRV$)k^g^#hTkK<W7}VXr]$*]qYV#diW:JQ$q{Sb,+XVvD`}s(y$W$gtRr2,Tkc3!_$=wdXu--!!sJ_,Xne]j&.!Tkc3u$,Ttny./U|y2XVvDX)])uu^fT#"),
(rowData% "w5ko)Y_${GLa%[7gc#Q-x5XHTIo8yBW%]7P'VAS:c]$Vt$p8j9Pa#g;iLy&T:~2P|$z<};wS#h;hLx&_>W0{U#{<xFQ,r?|r$Ra%`>W~%v^$VA`w#TBs?YV#[y#jBlv#d*WAl9dv$}Cr@U/kB_.fv$bEY'[#~CiIWr#uFz$x$cEZ']#YHK`%vF{$y$l6rg*Vf#~7U:h:SJyP+lLP8`Oe&c9^+v]#TJoX#cX#l={,tI~>a^&{W#hK[i&U0c@Xy%tf#uAqY#RP$_NxS'[:vA]V#_'YCa7oi$`Nll#|n$ZC}S#]7mDt*_P$sOWKjf$YJxm$Pc'z:bz#Uq'lK]i&V0ZJnk)tn'cNgp(ZX%uOXKkf$!!!gp)xZ$cPUtfI#!Tkc3oZ$R>{gX_f-$`}s(XVvDyG}=X{rxt&%diW:]qYV#ws#VU&Xtthy6&rUeAk^g^#i;yQ%XZ|We0'vpwR#oxyo#j2}NTtSpx&(z[[e#sd^R$QU#yKVtxcq()~vnv#w~pd$Ur(ZR#{[kitA*ScRY${jTv$j}$WX#kjl[{0+W}ek$PVhX%Y`$x~$Z^Vvr3,[ix|$Tqzj%d4lT%Vjill0-`T]`%X]_|%_Dds#}fZhy*.dooq%]wq_&_$l#{`i}./hZST&muff&P$7TdkT,"),
(rowData% "w5u4P,{GS(s5[7T%y$x5|%{%o8P%P&]7Y(*S:h/g,p8~$~%g;l&_(T:p1U%z<f,k$h;l$r)_>Y'j#{<5r'r?^)j%`>P%p?VAO`#s?q$l$jB55WA{(b&}C'7kB66bEy1p)~C(8uF{/W#cEP&R(YH]*DvF>w'l6v0z/~7V%Q%SJq-}2u:X$~$X<Z)e#gKb+k#l={,X%~>Z$]AhKU/dDc@m&X(uAz's'{L_#z-~Ex5o#bGb$l%UQ#]8}#cGU.Q#uHW$f6VQ#_0i7YJp-|2z:R=`&lK`1_7mKyGk-PM^#{-XQ#jFf9!X]_|%`T]`%q.s?ymlQ^%#Tqzj%[ix|$Iu(Vid{A$PVhX%W}ek$Y%X&{{Uk:%{jTv$ScRY$h2g(P[atu#&m}vn$tutQ$^6X%_jPPT$'icd]$pZbo#S/W'VyRrd#(ewPz#lo}]#n'^)iz]TM)a]mh#hTkK^&[CZn|nc%*]qYV#diW:q#|%Po]T6+XVvD`}s(g(v&Xh[oG,Tkc3!0#TdXf#-!!P2Y)}QrXu#.!Tkc3{3y&kpZ~~#/`}s(XVvDy*k(ZgmhU#"),
(rowData% "w5}<p/{G]6u,[74)x5.2o8<-]7'<S:u#s$p8;.g;{,i1T:t+u>z<m#R+h;v)]$_>,P2{<|7W%r?[&a)`>Y'`)VAx*e+s?j#l1jBS3^'WAy*d+}C~*Y<kBT,x0bEM5~Ck%r'uF-McEN6YH4=vF@0l6Y=a/~7-3SJg=|.X<S%t3k=a6x'gK[3o9~>P'n*b@w']*zLv,4XCP)X6kDp#g$qO^'n8bG3@tHn6W,UQ#R7i+XJf=}.y:P*hAkKg5k4nDV)g?WQ#Q7h+tO{/|5mKY$YLPMw,3uOl*mL!!!ZQ#z$mhZj]'#!Tkc3@*eon`%$`}s(XVvD60XZre$%diW:]qYV#Z#P%cuRP1&hTkKk^g^#V#_NiqSWt&'lo}]#oxyo#Y(_-]{xrb#(pZbo#sd^R$r7w.k|guq$)tutQ$w~pd$f+!]xVyP#*xaXd${jTv$d,W(igg{^#+|{ku$PVhX%Y*r0}aecv#,Qh~W%Tqzj%T#SKPZSZd&-`T]`%X]_|%m$W(}RX]A.dooq%]wq_&B9sdXR&/hZST&muff&R#/TWka'"),
(rowData% "w5X<K{GX*],[7V#-x50a#o8e#%]7Ie#S:T#e$p8d#&g;m$V0T:z3k/z<h$X)h;Q)h#_>~#P.{<h5~-r?Q2q%`>P$~-VAd)Y&s?Y%v0jBI!WA+h*}C91kBJ1bE%/~C6$uF5h#cEP'HYHg@n-vF6i#l6x7a'~7-W#SJV8W&X<e&l.k=R8w&gKf<u)b@]5V-tAw$y.^NS8~9uAw&'XC!2qOv&+lD&0~Ez&9rOw&,uHnHc#q6l&t'iR#]Mc&YJU8X&z:w2~1lK_'w-mKX7l5cNT8P:kR#[Mb&!muff&hZST&aDa+P`jcw%#]wq_&dooq%e#T#sbia*$X]_|%`T]`%<a#mSZv(%Tqzj%[ix|$1i$XURx-&PVhX%|{ku$^1q=yTPdc%'{jTv$xaXd$j+o'cw`{X#(w~pd$tutQ$h7!ktwd_$)sd^R$pZbo#Q0^*sjgns#*oxyo#lo}]#n,Q5]cru`$+a]mh#hTkKS#h*}_[TJ,]qYV#diW:2A}iYi%-XVvD`}s(2-yYTQ$.Tkc3!k&AXQ}P8/!!{@U,q`lue%"),
(rowData% "w5_7m*{G%P3g;U){2T:`7^%z<v*X(h;Y(h)_>v4c-{<Q2[Fr?h*X#`>w&f+VAQ+W*s?k,U'bER#b*~Cg+m&uFm%[/cEg,P0YHaHl#vFl%]/l6^7l*SJ_7m*u:a7_%TJ`7^%Y<a/b+l=y:T@hKYHp6P?P0z#c@Q$}%_N|-Q$vAg+m&lDf+l&PFh-l'sOi-m'vH[Hb1jR#]Hc1yA5k%uOh-l'cN}-R$[J$^'nKZHq6lR#[Hb1!iTy}%dooq%Z7m;}TYwn%&}ubp$xaXd$f>m/sw`^f%'yZ~^$tutQ$Q1`#]}mYo#(uok{#pZbo#xDx:y~pXq&)qTXj#lo}]#p%^*m^byO*mitW#hTkKi#^/iQxkf#-Tkc3~UY'i,t%af{dZ#.!!T0DZTpak#/~UY'Tkc3sDo-awhVP&"),
(rowData% "w5ppy(Wnr%{GkSLreQ)T:qTd+~Qk$z<yob6hzk$VA#!jBXb}%R{r#WA^cn%]]z,}Cc[c#cyv&kBvxo%Y]CbEat]#w}n'~Czhi(bmj$uF`Uq*y}n'cE`t]#v}n'YHjgy%oRb#vF~bt$WX^'l6qpy(Xnr%SJppy(Wnr%VC`h/vnP#iDavb#]k.]N~^T#kSD`GoRa(YX[$rHPd}$Tco'SQ#nf_+xYd%VJ{mj)snR$w:pTd+PRk$gR#ufx#rpm&n=xob6izk$|LiZZ+^os,hR#aeW-usW*}LhZZ+_os,wAacn%[]z,aNXwk'}l(dGqeU'iby#WQ#pbb&]Vj#tO~RDthd%oDXfs%[wi$uOPSDuhd%cNWig&hpJ[JY|@e~o#lR#U{P/QSj%YQ#axp/mSy#!oxyo#lo}]#Um}'zSt,T}Rusx_#&Tkc3!qTd+~Qk$inkotaR#'!!yob6hzk$gs{yoq]$*diW:]qYV##!Wl],+hTkKk^g^#y}0_Xn.qyvzRha#,lo}]#oxyo#dm]$XmT&orfkmX9-pZbo#sd^R$js['eaT%mu{{cW@.tutQ$w~pd$py}+$_Php_`S#/xaXd${jTv$jyn(hU{%cYixeWH"),
(rowData% "w5`*l:{GT+|$S:#!g;c%j$T:TM}'z<]7{$h;a#Z%jB]$a2WA`2R+}C`(_.kBW+U%bEp$o.~Cl6n.uFU0{'cEq$n.YHS+}$vFo%r.W<r&?fKs&@sAa2Q+yL`2R+WC{(Y/jDs0P'^Nn7Z*o6a*m:VJd6W9TQ#T.d#WJe6X9x:QM|'jKm8Y3o=[7z$}LP4Q'kK]%})dGg,w(WQ#S.e#tOm#[*oDZ.n&uOl#]*cNl,l%nKl@m*QMn#~%dN]Bl&!k^g^#hTkKDj=syQ`}$%Tkc3!#!Wl],&!!gP#c%cgksX''!Tkc3m8V(avhRi$+lo}]#oxyo#S0c;Vx_lU%,pZbo#sd^R$h1X+klpU|#-tutQ$w~pd$^9!sda[h$.xaXd${jTv$d-r(]lRnd#/|{ku$PVhX%d't+XW]`Y#")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo432
