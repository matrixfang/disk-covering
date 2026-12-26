import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo48
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "*0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6}$~$!#$%&'()d#f#h#j#l#n#p#*+d#,d#-d#m@m@m@./Z4l#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "(0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6y#Z$!#$%&'d#f#h#j#l#()d#*d#+d#,d#-d#m@m@m@m@./Y;") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "'0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8h#x#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#m@m@m@./k<l#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "+2mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6TZ`xT$fZ`xT$wZ`xT$p]`xT$R^`xT$[WZfo3`%!#$%&'d#f#h#j#l#()d#*d#+,-T4e#g#.l#/d#0d#q2q2q2kG1w2l#o#z#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "),~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6l$!#$d#f#%&d#'d#(d#)d#*d#]8]8+}6j#m#p#s#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "/,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8v&!#$%&'()d#f#h#j#l#n#p#*]8]8]8]8]8]8]8+") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "',TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6x#!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% ")3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6[$l$!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-d#.d#/d#0h#kGkGkGkG12WB") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ",-TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%d#f#h#&'d#()*V-e#g#+j#V-V-R>w=w=,b;") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% ")2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$k[`xT$|[`xT$VVZfo3l$!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#.r#/d#0d#q2q2q2sKsK1[4m#p#mM|#P$") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "+-TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$`%!#$d#f#%&d#'d#()*{/e#g#+j#V-V-R>w=,s<t#") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "--TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$S&!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,") (by decide +kernel)
def path12 := DiskCover.AngleDag.certify (routeData% "&-TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&uUZfo3g#p]`xT$R^`xT$^e}ns8_]`xT$!#$d#%d#&d#'d#(a1h#k#n#)*+R;e#g#,q#V-V-") (by decide +kernel)
def fs : List Pattern := [[[8,9,18],[11,12,13],[13,0,20],[2,15,20],[19,20,18]],
[[0,1,14],[1,2,14],[4,5,15],[11,13,19],[14,15,19]],
[[0,1,14],[1,2,14],[3,4,15],[10,12,20],[14,15,20]],
[[2,3,15],[3,4,15],[4,5,16],[11,13,20],[20,15,16]],
[[7,8,17],[9,10,17],[12,0,19],[5,16,20],[14,20,19]],
[[3,4,15],[5,6,15],[11,12,13],[13,0,18],[14,3,18]],
[[3,4,15],[5,6,15],[7,8,17],[12,0,19],[17,18,19]],
[[2,3,14],[6,7,16],[8,9,10],[0,14,20],[15,16,20]],
[[0,1,14],[9,10,18],[11,12,13],[14,3,20],[18,19,20]],
[[0,1,14],[4,5,16],[5,6,16],[12,0,20],[14,16,20]],
[[2,3,14],[6,7,16],[8,9,16],[11,13,18],[0,14,18]],
[[0,1,14],[2,3,14],[8,9,10],[13,0,18],[10,17,18]],
[[2,3,14],[5,6,16],[7,8,16],[11,13,19],[0,14,19]],
[[2,3,14],[7,8,17],[9,10,17],[11,13,19],[0,14,19]],
[[0,1,14],[2,3,14],[12,13,18],[7,9,17],[10,18,17]]]
def ts : List Trace := [path0,
path1,
path2,
path1,
DiskCover.Shared.path33,
path3,
path4,
path5,
path6,
path7,
path8,
path9,
path10,
path11,
path12]
def db : List (List Row) := [(rowData% "w5f+yi#{GxY%Rv#[7P%yIx5Ur#S7o8~W#y8]7~$xIp8[v'n[(VAX`(tn$jBRp#^3WATFXR#}Cez#pX#kBu;ka%bEot$_g#~Cdz#qX#rA[U)ml#UCvZ$[~$nOTa+ob#{Ent$^g#qHot$_g#rHZ6`^%n6m{#tS#fR#va$Vb&e9]~(us'gR#[~(ts'hR#Ta+ob#rOSa+nb#!qiZQ%vUzi$`d%{`%T^faW9#m}vn$rjgW$Uo#u4}xog[*$icd]$n~Su#~Z#~2mwzy[(%ewPz#jdpc#[v'n[(]j_g_K*!!X`(tn$gwzqhB+!Tkc3Vf$y@anVVn.,^rf.XVvDZf$yW$TcWry1-b^y?]qYV#ZJPp$cww^m/"),
(rowData% "w5M<{GY#Y#[7=$x5&;o89-]729S:A5p8N1g;.[#T:B6z<25h;@({<T%Z#bEd$o$l6J!~7#2SJG1P80(c95>TJ(CY<KV#l=d%EhKa&1}Ee$n$sHZ#Z#TQ#n%e#WJBT#jK`&2UQ#o%d#!icd]$n~Su#W$?yRS~,#ewPz#jdpc#99TYQi%$a]mh#fx]Q#)EXfay%%]qYV#b^y?.Ess]~%&XVvD^rf.NG]]`T('Tkc3!P#/}j^V'(!!T%Z#Zydx1-jdpc#ewPz#d$o$cazb3"),
(rowData% "w5Q#&{G6A[79/x545o819]7<-S:*^#p8V#*g;05T:@*h;q$X#}Cn$y$YH5BvF`#Y#l6@2~7+.SJ5=P8*0c9E2TJ>?v:GV#Y<~$ChKw%3kDo$x$aGa#Z#gR#~%o#WJ)]#jKv%4hR#P&n#!ewPz#jdpc#==]cQU&#a]mh#fx]Q#'Ce[gk%$]qYV#b^y?,EVYux%%XVvD^rf._#U#XQT`*&Tkc3!N-w}P{&'!!q$X#Rk}w/,jdpc#ewPz#n$y${TYz4/ScRY$}ubp$t#9gkt}*"),
(rowData% "w5W&w({Gb0b.[7Y)k%x5X&v(o8W+Y']7Z)j%S:z$t'p8g'~#g;o#p+T:q*<z<R&Q(h;R-{#{<q7i,bEU<V>b9q%Z)t:Y'{#fKi#U+u:;_%X<U)7gKq)v$Y<j']*l=r;f&zL_At%}EV<U>sHc0c.gR#hJs1hR#iJr1jKY+}-|L^Au%!icd]$n~Su#j4j'eu_tQ$#ewPz#jdpc#Q%[%kt_k7$a]mh#fx]Q#|#t*urdhM%]qYV#b^y?k$t)g^tmI&XVvD^rf.a,U+]ague#'Tkc3!T1U&Zo}gp#(!!q7i,R_ked$-jdpc#ewPz#U<V>sS[wQ&"),
(rowData% "[75X#x5b$j#o8MF]76W#S:Y#*p8NEg;U#7T:Z#)z<,U$h;V#8_>)={<g%)r?NC`>*>bEJ:~CMDuF^#y%cEI9`@MD[NNCiDNC]NMD`G_#x%n6c$k#SQ#p%_$m=p%_$gR#q%^$hR#p%_$UQ#q%^$#icd]$d}YP$v$3eiVc0$ewPz#`cvm#93Pjq]%%a]mh#[wc[#-=qhq_%&]qYV#W]PJ&?PSz^%'XVvDSql8a#n#ka[s,(Tkc3~UY'_%EX|no2)!!V#'a`Uv'-fx]Q#k^g^#%]#}ZRb(.jdpc#oxyo#W$a%VlkS6"),
(rowData% "{GCo#g;=8T:x$S%z<A&h;8=_>51{<:+r?MM`>}#/VA/W#s?NNjB4h#WA0X#}Ca#^#kB3i#bER%H~C`#_#YH?i#t:Z#KW<((fK`#Fk=*(}>h#@gKa#E|EQ%GrHR%HsHn#~%qOo#P&x:o#P&rOn#~%!PVhX%zp^{$Co#y[VV+&ewPz#pZbo#f%l$yutQ8'a]mh#lo}]#+9iSux$(]qYV#hTkK&;P^~y$)XVvDdiW:P#[#ZZWW**Tkc3`}s(@+]fxe%+!!B1Rebk%,`}s(Tkc3N,iSwu&-diW:XVvDq#V$Vbku//lo}]#a]mh#?i#Pycb*"),
(rowData% "[77Hx5[%z$o8?4]78GS:?9p8@3r?y$z#`>@:VAN/s?8HjBV#;WA!{#}C]#(kBU#<bEP#D~C[#'uFQ#c$cEOCt:@:fK?9}>?9gK@:b@`%T#tAMl#^N_&:aGR#b$o6]%{$TQ#^&9`N^&9UQ#_&:#sd^R$n~Su#r%S$aVX_7$oxyo#jdpc#)5]d{Y$%k^g^#fx]Q#!Ks^Vj&)!!i%b#itWT4*~UY'Tkc3e#:ui]q)+Sql8XVvDV#a#ZfSy*,W]PJ]qYV#(Bucij%-[wc[#a]mh#->qhq_%.`cvm#ewPz#Q$o#R]oZ/"),
(rowData% "w5X&a#{G#(g;<DT:j#Bz<&P#h;;C_>n#H{<%Or?A$`>+AVAK$s?#Y$bE75~CL#uF';cE86YH$'vF(<t:k#ASJj#B}>y#'a@DX$yLl$Q$tAL#jDK$o6W&`#VJk#AgR#m$R$|Lm$R$hR#l$Q$!mo]a&hZST&V&g#}U]V8&RbuR%|{ku$Oe#wxyu*'}ubp$xaXd$7.a[Pr$(yZ~^$tutQ$r#)cWxu*)uok{#pZbo#K?]rgo'*qTXj#lo}]#MW$X^~}--XVvDSql867]_oZ%.Tkc3~UY'2'{fQy#/!!*6gaTK"),
(rowData% "w5l#C{G4Q#g;#%T:V&`#z<(9h;$&_>85{<':r?B)`>76VAF,s?A*jB&V$WAE+}C+DkBA!bE3R#~Cp#El6m#DSJl#CVC>U$iD{#$oOh$T$|E4Q#rH3R#VJm#Dw:U&a#gR#i$S$rOi$S$hR#h$T$!oxyo#jdpc#Y#t#yZqy,&Tkc3~UY'T&d#iTYw7'!!*5gaTK(~UY'Tkc32&ie[t#)Sql8XVvD,.cuvq#*W]PJ]qYV#&4_jz~#+[wc[#a]mh#A{#auhZ,,`cvm#ewPz#KDghR{'-d}YP$icd]$S$.TV`l,"),
(rowData% "w5!#[7|'k'x5Y0j-o8~(i%]7e$d*S:|)Ep8P)h%g;[&~-T:})Fz<_#S)h;k($_>y%['{<T+u#`>a;},uFW:R<l6X#S#~7i%y$SJp&t#X<^$}-k=f(#yLu*z-l=z%a'~>Y?p'zLVC2aGX:Q<o6R/q.gR#YGa/WJq&u#|LzKk-hR#ZG`/!m}vn$~vnv#!#Wl],#icd]$n~Su#W6~'eXqwY$$ewPz#jdpc#j&z&cVYfB%a]mh#fx]Q#M^&ki}_7&]qYV#b^y?q%Y-PP[U[#'XVvD^rf.y)Q){zc~T#(Tkc3!}.f%otXde#)!!a;},PxjYw$.jdpc#ewPz#W:R<mu^}r%"),
(rowData% "w5Ny#{GU#]#[70,x5;6o8!4]7/+S:-0p8++g;Ii#T:t$`%z<^#Dh;Jh#_>d#S#{<_#C}C6f#kBe#T#bEP&A~C5g#b9,)t:R%R%SJ[%x$}>e#T#yLd#S#WCd#S#zLe#T#}E~%BsHV#[#qOy$<p63^$WJ]%y$rOx$;!_rt`%~[q^%)V%esST2#PVhX%zp^{$-@uVuh%${jTv$vUzi$/*]_er#%w~pd$rjgW$7&wYdc$&sd^R$d}YP$n%v#kWki6'oxyo#`cvm#5EiUqd&(k^g^#[wc[#'v#yxw[+,!!y#3katl+-tT`1Tkc3k%Fw_tv3"),
(rowData% "w5!#[7z$Z)x5bJQ.o8r'Z&]7R#r)S:f'?p8a%f&g;U/Y%T:e1p.z<v*j*h;V/Z%_>|$v,{<w*k*r?i&j2`>}$w,VAa@[*s?h&k2}Cq$s5~Co#s0l6q'U0~7y#:SJj)m/c9c$.u:|+a/TJk)l/tA`@]*jDa@[*o6qDZ<qOpDY<lDpDY<rOqDZ<!w~pd$rjgW$!#Wl],#icd]$tutQ$^Mv&kwixu&$ewPz#pZbo#p&h%Tnls?%a]mh#lo}]#U$U'Xr}V>&]qYV#hTkK_$z1w^zct#'XVvDdiW:_&`'VdcsD(Tkc3`}s(y'[$ZtYyA)!!g)r'ceSdH*`}s(Tkc3w;_*uz]}|$,hTkK]qYV#q$s5}Xc}X$-hTkKmitW#o#s0Xbuwm#"),
(rowData% "w5'X${Gl#8[7(2x5A$o8)2]7'1S:1(p8%/g;`#FT:C^&z<d#U#h;a#EjB4b#WAe#V#}C]#Y#kB3c#bEu%e#~C[#Z#b9.#t:T#X&SJ`#U&k=e#V#yLd#U#tAd#U#zLe#V#}Et%d#sHm#7TQ#X${#p6HY$WJa#V&UQ#W$z#!ZWb}$zp^{$r#o$gRy]2#{jTv$vUzi$;4}fXf%$w~pd$rjgW$/!etZh#%sd^R$n~Su#5)ghX`$&oxyo#`cvm#S$h%VP`c6'k^g^#[wc[#%z#w~Zn++!!w#-etgb+,tT`1Tkc3J*gvz^&-xorBXVvDi$o$wQSY4"),
(rowData% "w5w#T#{G1o#[74$x5/@o8,4]73#S:%2p8/%g;$s#T:S&d#z<Gc#h;#r#_>^#D{<Hb#r?`#Q#`>_#CbET%l$~Ca#R#b9&/t:X&T#SJ[&Ea@a#R#]N`#Q#jD`#Q#^Na#R#}ES%m$sH2n#TQ#s$Mp6h#r#WJ]&FUQ#r$N!c^Xr%SwTp%g#s$eTP~1#Tqzj%~[q^%&B]ldi%$PVhX%zp^{$)2aie|#%{jTv$vUzi$3.mqga$&w~pd$himb$Q&0wz]d6'sd^R$d}YP$I1aznt&(oxyo#`cvm#7?RSQU&)k^g^#[wc[##t#kkw{*-!!e&j#]W{t8"),
(rowData% "w5`#Q#{Gk#S&g;2`#T:a#R#z<Z#W#h;1a#_>w#5{<Y#X#r?k$X%`>v#6}CW#u#kBn#3bE#2~C?/uF3,cE$1YH1%vF&/l6a#R#SJ`#Q#u:`#Q#TJa#R#`G0&rHY#X&pOL[&c@j$W%XCo#4_NLu$lDw#f#rOK]&`NKt$!k^g^#[wc[#,U'mfi];&!!q#/RPpq*'tT`1Tkc3J*gvz^&(xorBXVvD>DRygw&)|ZVT#]qYV#Dm%u~{d4,fYhy#uok{#v$c#_ZtW2-tutQ$yZ~^$A$P`Qh%.xaXd$}ubp$1'Vmiw#/|{ku$RbuR%-3XjSb$")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo48
