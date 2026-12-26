import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo368
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "(5TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$y#Z$[$wZ`xT$k[`xT$|[`xT$Y[`xT$!#$d#f#%&d#'d#(d#)d#*+,g5e#g#-j#V-V-mC./0123}Gx#{#~#g#i#4l#{/") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "/5aw^hx:^e}ns8aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$mX`xT$~X`xT$TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$f&v&!#$%&'()*+d#f#h#j#l#n#p#,s#-d#e<.x#w=/01]8e#g#2j#V-V-}KsKsK34") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "#4mX`xT$#34~X`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6aY`xT$^e}ns8aw^hx:!#$%&'()*+,-./0d#f#h#j#l#n#p#r#t#1w#Z?Z?Z?Z?Z?Z?Z?Z?Z?2TT#3X$") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<012T4e#g#3j#V-V-kJaJaJaJ4") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "&)TiSRY)kjSRY)k[`xT$|[`xT$_ydcc&^e}ns8g#!#$d#%d#&d#'d#(a1h#k#n#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "/0rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8mX`xT$~X`xT$aY`xT$TiSRY)f&v&!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-j#Z?Z?Z?Z?./") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "/-aw^hx:^e}ns8TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$TiSRY)f&v&!#$%&'()d#f#h#j#l#*o#T4T4T4T4+,") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "%,mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6U#!#$d#f#%&d#'d#(d#)d#*d#]8]8+}6j#m#p#s#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ".1TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$T&e&f&!#$%&'d#f#h#j#l#()d#*a*+f#,d#-d#u@m@m@m@./0") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "-0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$S&!#$%&'d#f#h#j#l#()d#*d#+V-,f#-d#.d#kCcCcCcCcC/W>u#") (by decide +kernel)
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
def ts : List Trace := [path0,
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
def db : List (List Row) := [(rowData% "w5~'1{Gx*d*[71,x5W-S1o8/!]7./S:%#p8,%g;1/T:N/h;20_>}IS.r?c#1`>NP#VAs$(s?(}#jBR#<WA1X#}CZ){&kBn(e4bE}#T&~Cl&BuFX${(cEt*Q%YHn+{(vFW$z(l6B9~7&&SJE6c9&&u:I2TJF5~>zJT-b@h#l#zLeLf+uAb$^#XCm'~4{LY%_6lDl$l'~Ew(Q#`NY&o(uHi4i#q6g2}1VQ#~Df3~LYIv,bNZ&n(WQ#PEg3!sd^R$pZbo#x0t*{lSbx##ewPz#lo}]#h-x0TSmuz#$a]mh#hTkK#/VVpd#%]qYV#diW:('wtP@&XVvDU|y2>=eRj[&'Tkc3!20R[`D(!!}IS.wPi[f&)!Tkc3a$@PxtR.*`}s(XVvDy$T$VaVi2+diW:]qYV#Bs#Tm]o*,hTkKk^g^#<a9{rfeh$-lo}]#oxyo#n$u&gzPR=.pZbo#sd^R$l(y%yhzwG/tutQ$w~pd$v-!wS[g]#"),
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
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo368
