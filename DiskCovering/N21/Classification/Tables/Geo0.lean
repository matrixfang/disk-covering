import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo0
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "$0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6DVVZfo3k[`xT$|[`xT$!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#-}H.u#/d#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ")/TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3#~X`xT$aY`xT$rY`xT$l$!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#i*a*a*cCcC.S,u#x#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "'.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6x#!#$%d#f#h#&'d#(d#)d#*d#+d#,d#w=w=w=-W;k#n#q#t#w#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "$,~X`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "!0!TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8TiSRY)_ydcc&k[`xT$|[`xT$p]`xT$R^`xT$kxdcc&!#$%&'(d#f#h#j#l#)q2q2q2q2*q2+f#,d#-.e<e#/n#oC") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "!0!TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3TiSRY)|wxTf6|[`xT$_]`xT$R^`xT$^e}ns8|xdcc&!#$%&'(d#f#h#j#l#)q2q2q2q2q2*+e#,d#-.d#/l#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ")*TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3l$!#$%d#f#h#&'d#(d#q2q2q2)Q0k#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "./eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8fiSRY)_xxTf6e&!#$%&'()d#f#h#j#l#n#p#*+d#,a*-^?Z?Z?Z?Z?Z?Z?.") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "-/aw^hx:[WZfo3TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6p]`xT$R^`xT$S&!#$%&'()*d#f#h#j#l#n#p#r#+,-d#w=w=w=w=w=w=w=.") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "*0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6m$}$!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-d#m@m@m@m@m@./w9") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "',TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8x#!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#") (by decide +kernel)
def fs : List Pattern := [[[8,9,10],[10,11,12],[12,13,0]],
[[0,1,14],[6,7,15],[14,4,15]],
[[6,7,15],[0,14,19],[4,15,19]],
[[10,11,18],[18,0,19],[14,3,19]],
[[0,1,14],[2,3,14],[13,0,11]],
[[0,1,14],[2,3,14],[11,12,0]],
[[10,12,18],[0,19,18],[14,3,19]],
[[7,8,16],[12,0,19],[5,16,20],[14,20,19]],
[[0,1,14],[2,3,14],[8,9,10],[10,11,12]],
[[0,1,14],[2,3,14],[9,10,11],[11,12,13]],
[[0,1,14],[2,3,14],[10,11,12],[10,19,8]],
[[9,10,18],[18,13,19],[14,3,20],[0,20,19]],
[[0,1,14],[5,6,15],[12,13,0],[14,4,15]],
[[4,5,15],[11,12,13],[14,3,15],[13,20,14]],
[[2,3,15],[6,7,17],[12,0,20],[15,17,20]],
[[0,1,14],[9,11,18],[14,3,20],[18,19,20]]]
def ts : List Trace := [path0,
DiskCover.Shared.path0,
DiskCover.Shared.path0,
path1,
DiskCover.Shared.path1,
path2,
DiskCover.Shared.path2,
path3,
path4,
path5,
path4,
path6,
path7,
path8,
path9,
path10]
def db : List (List Row) := [(rowData% "[79x#x5X&]#o86h#]7:y#S:Z#W#p85i#g;u#5T:Y#X#z<y#<h;t#6_>e#k#{<x#;r?:a$`>d#j#VAU%R%s?9`$}C$#bE=(~C9U$uF;U$cE>'rAV%Q%hDU%R%iDm%I_Gl%J`GX&]#n6W&[##Tkc3|yz,o%=skms3$!!N2w}P{&%|yz,Tkc3F2kjRb&&Qf_>XVvD<Dcnhr&'UQrO]qYV#&P#XmpU'(YlUb#a]mh#5P#uZxi')^Wis#ewPz#KF}PvP(*br{U$icd]$n%B}ebj4,|{ku$qiZQ%$#ia%-zp^{$RbuR%U#~#wrrr-.~[q^%V|Xe%$[$ws`j-"),
(rowData% "w5Q&k#{G)Iz<1)h;Dr$_>%7{<2*r?.1`>0(VA(5s?w$y#jB21WA'6}C<'kB12bE>*~C;(uF:<cE=)YH*JvF9;l6R&j#SJQ&k#}>+2a@S%h#gK_%X#UJR&j#Y<Cs$hK^%W#!w~pd$ScRY$Y&Bo}se7']qYV#hTkK4z$ku|y0(XVvDdiW:./k^uP$)Tkc3`}s(<+RPWS%*!!}$e#wTmX1+`}s(Tkc3,&_ngX#,diW:XVvD,,yhwh#-hTkK]qYV#$0exmj#.lo}]#a]mh#%4qp_|#/pZbo#ewPz#10}yU_$"),
(rowData% "w5Q&k#{G)Gz<1)h;Dr$_>%7{<2*r?.1`>0(VA(5s?w$y#jB21WA'6}C<'kB12bE>*~C;(uF::cE=)YH*HvF99|>+2`@S%h#fK_%X#m6R&j#RQ#Q&k#Y<Cs$hK^%W#SQ#R&j#!w~pd$ScRY$Y&DTnZe7']qYV#hTkK4z$ku|y0(XVvDdiW:./k^uP$)Tkc3`}s(<+RPWS%*!!}$e#wTmX1+`}s(Tkc3,&_ngX#,diW:XVvD,,yhwh#-hTkK]qYV#$0exmj#.lo}]#a]mh#%2etls#/pZbo#ewPz#10}yU_$"),
(rowData% "w5#![7%,x5~$;o8)(]7&+S:1-p8*'g;K+T:q#W%z<;;h;L,_>)A{<<<r?(9`>*BVA65s?':jBD)WA56}Cq#P&kBC*hDp#~%nOq#P&oOp#~%m6R%<RQ#`#e%v:`#e%SQ#a#d%!w~pd$tutQ$#!g}y+#icd]$tutQ$S%1qnZs1$ewPz#pZbo#%%mTr=%a]mh#lo}]#)3qceW$&]qYV#hTkKFb%Zo__3'XVvDdiW:21cQsd$(Tkc3`}s(4'}f_S$)!!0*yU{j#*`}s(Tkc30&{Yck#+diW:XVvD0.q[u{#,hTkK]qYV#NX&{sU_7"),
(rowData% "[7VW$VLx5jV$mt'o8ec#o|#]7tc$h,S:n1gU$p8Qj#US#g;^]#ox'T:lU(nk(z<Yu%]T&h;_]#nx'_>dR'wh#{<Zu%[T&r?dw&hX#`>eR'vh#VAbd%b`%s?ew&iX#jBdY#hd&WAcd%c`%}CZb#YP'kBeY#id&bETP+jy$~CYb#ZP'l6hx(Qz$~7o-lASJyl(ok%c9m(hJu:]f(Xf&TJxl(nk%n6TP+jy$|ESP+ky$#uTnc%~[q^%<sp(eje_]D$qiZQ%zp^{$`P#Vr#czQrY,%m}vn$vUzi$py#aR#}ukeR-&icd]$rjgW$zb)~BgnjQrG'ewPz#n~Su#zh$bt#_ch]p1(a]mh#jdpc#Y]#dk$cdoeo0)]qYV#fx]Q#P,`q$uiVZx/*XVvDb^y?Rd#xV$XnQYX/+Tkc3^rf.}Y$UT#ocv|n.,!!ok$p<{izg[/-^rf.Tkc3ym)oU$X`|m^I"),
(rowData% "[7d`$i*x5bESU(o8jV$pS#]7V[$zKS:WAlQ$p8qx#q,g;ja#||&T:kf*TP%z<eX#t`&h;ka#}|&_>ia%l]%{<dX#u`&r?it&tW#`>ha%m]%VA_~&{g#s?ht&uW#jB]u%aT&WA^~&zg#}CV]#}w'kB[u%`T&bEvn(Pr(~CU]#|w'l6Zd)z=~7_&cCSJhh)f'c9y.PIu:bu)fNTJih)g'|Ewn(~q(n6vn(Pr(#a]mh#jdpc#vT%j{'RmZY]D$]qYV#fx]Q#k&l~#VVqvY,%XVvDb^y?iX#zu#gPc^R-&Tkc3^rf.PU)x|#sclpjF'!!Pj$X>}UhPS/(^rf.Tkc3TX$XS#obYYd.)b^y?XVvDPd#wT$qluz}.*fx]Q#]qYV#u+qo$s|Xto/+jdpc#a]mh#QY#el$_XRXk0,n~Su#ewPz#Ui$ms#}cjco1-rjgW$icd]$|z)RJ{ZohaJ"),
(rowData% "w5^#/{G$/[7-,x5U#[#o81$]7.+S:-9p82#g;CAT:g%~#z<+Gh;DB_>*A{<,Hr?<;`>)BVAJ+s?;<jBP#0WAI,}C+a&kBO/YH#0vF;-hD,`&^G<.nOET&m6e$k#RQ#Y%i$oOFS&v:Y%i$SQ#Z%h$!sd^R$n~Su#[#=V_uR)#ewPz#pZbo#b#Q#}hhv*$a]mh#lo}]#%)X]rN%]qYV#hTkK&;P^~y$&XVvDdiW:s$p$kf}{4'Tkc3`}s(:'uWyn$(!!4(V_fP$)`}s(Tkc34(}f_S$*diW:XVvD02sus_$+hTkK]qYV#(:Tpeo$,lo}]#a]mh#Y#R&_`x{6/tutQ$yZ~^$=$Rc[S%"),
(rowData% "[7Cn$x5Z9d#]7Do$z<}({LjBp&o-WAd6x/}CY,q)kBq&n-bEQ/c#~CZ,p)uFr+l=cER/b#rAe6y/xLd6x/_Gs+m=m6Y9e#RQ#g/Q?l=|(zLzLe6y/fR#f/R?gR#g/Q?TQ#f/R?#Tkc3~UY'g8S&og|Vc$$!!Do$XQou%'W]PJ]qYV#}({LXTzdt&+rjgW$w~pd$U;Y$_XQ`t$,vUzi${jTv$h'|%all]D-zp^{$PVhX%v$^(P]fxD.~[q^%Tqzj%_%~>wQq_Y%"),
(rowData% "w5s$U${GBk$g;i$e#T:r$V$z<i#m$h;h$d#_>#R%{<h#l$r?j#o$`>$Q%VA`&#s?k#n$}C$;~C&9YHAj$vFZ&V#l6r$V$SJs$U$u:s$U$TJr$V$tAa&$jD`&#kDZ&V#aGY&U#!!!e%6]lmn3&lo}]#k^g^#+k%kd[Q4'pZbo#oxyo#OX#oSbz)(tutQ$sd^R$j#6a~v`*)xaXd$w~pd$h#3mhXS**|{ku${jTv$t$p$}pwy5,~[q^%Tqzj%$;R`nw$-`T]`%eifl%&9Txqo$/hZST&gxkT&i%d#mTU`5"),
(rowData% "w5q$S${GR%T%g;i$e#T:p$T$z<g#m$h;h$d#_>#P%{<f#l$r?j#m$`>$~$VAp$g#s?k#l$jBr%[$WAq$f#bE25cE23l6p$T$SJq$S$u:q$S$TJp$T$WCs%]$|Er%[$}ER%T%sHQ%S%!!!s'P#XxUg?&lo}]#k^g^#)i%cZts3'pZbo#oxyo#Q#X#TklR*(tutQ$sd^R$h#4mhXS*)xaXd$w~pd$h#3mhXS**|{ku${jTv$U#U#]XpY*+Qh~W%PVhX%Q#r%_gk{5-SwTp%X]_|%25cbhu$.dooq%iTy}%23{^rm$"),
(rowData% "w5u$W${GBk$g;i$e#T:t$X$z<i#m$h;h$d#_>#R%{<h#l$r?j#o$`>$Q%VA`&#s?k#n$}C$9~C&;YHAj$vFZ&V#l6t$X$SJu$W$u:u$W$TJt$X$jDZ&V#`GY&U#kD`&#uAa&$!!!g%4cXzx3&lo}]#k^g^#-m%smr^4'pZbo#oxyo#OX#oSbz)(tutQ$sd^R$j#6a~v`*)xaXd$w~pd$h#3mhXS**|{ku${jTv$t$p$}pwy5,~[q^%Tqzj%$9Pvvm$-`T]`%eifl%&;}aky$/hZST&gxkT&i%d#mTU`5"),
(rowData% "w5l$m${Gl%Kg;`$;T:a$n%z<r#p#h;a$<_>=^${<s#q#r?>Y$`>>_$VAq#n#s?=Z$jBy%}#WAp#o#UCx%|#nOy%}#oOx%|#qHm%LRQ#.R#v:`$o%fR#a$n%o6m$l$gR#`$o%TQ#-Q#!w~pd$xaXd$Y(q#e`sTC&]qYV#^SqU#!Y&}~Yo7'XVvDYh^D>U#sx[l((Tkc3U|y2V#=cYWl()!!Z#&mho[(*U|y2Tkc3T#<}WT^(+Yh^DXVvDX$m%]Xxm7"),
(rowData% "w5_#k#x5N_#z<!Lh;Q%8_>38{</;r?IN`>9U$VAS#0s?JMjBO-WAT#/}C??kBP#.bE+G~C@@uFP$Q$cE,Hl6[&GSJ]&Hk=01}>Lo#gKY#^#`G~#R$n6P$Q$VJ[&GZ<R%7iKZ#_#!X]_|%dooq%_#k#es{],#X]_|%SwTp%N_#gynV*'m}vn$xaXd$Q%c#ic]|2(icd]$tutQ$A%crTj%)ewPz#pZbo#b#W#aRtU+*a]mh#lo}]#+?_w{d%+]qYV#hTkK&;P^~y$,XVvDdiW:23{^rm$-Tkc3`}s(6)o]~a$.!!Z$Y#mS}b-"),
(rowData% "{GJT#g;!LT:Q%8z<38h;/;_>IN{<9U$r?S#0`>JMVAM-s?T#/jB??WAN.}C+EkB@@bEP$Q$~C,FYHc#u#W<01j=Lo#fKY#^#{E~#R$qHP$Q$UJ[&Gv:R%7hKZ#_#sH[&GVJ]&H!X]_|%SwTp%JT#ge]~(&m}vn$xaXd$Q%c#ic]|2'icd]$tutQ$A%crTj%(ewPz#pZbo#b#W#aRtU+)a]mh#lo}]#+?_w{d%*]qYV#hTkK(;PUry$+XVvDdiW:03ezdh$,Tkc3`}s(6'kqW]$-!!Z$[#mS}b-/diW:XVvDc#u#saqe-"),
(rowData% "[7As,x5x6b'o8~0e(]7Br,S:b)7p8(`)g;v,)T:o)^0z<|*x'h;w,*_>y%W3{<}*y'r?w%z&`>c*k#s?Z<k,uFv(RAb9y0Lt:-u0fKl0p1}>[.m1a@Q@n']N_L|+`Gw(QAn6y6c'fR#p=o;iKm0q1_N^L}+gR#q=n;#m}vn$rjgW$j7a'uYdh`$$icd]$n~Su#^0^&o[X[k#%ewPz#jdpc#[)v)}g`oU#&a]mh#fx]Q#W%f0c^brj#']qYV#b^y?y#p'w]QP?(XVvD^rf.w.^-oT}ru#)Tkc3!Z.`%mrzsa#*!!Z<k,mnQp{$.fx]Q#a]mh#v(RAs~{w`%"),
(rowData% "w5h#A{G<Cg;!#T:V&b#z<(7h;!$_>43{<'8r?>'`>34VA@,s?=(jB/w$WA?+uF%NcE^$CYH;DvF&Ml6i#BSJh#AVC0v${E_$DoOl$T$UJi#Bv:U&c#fR#m$S$qOm$S$gR#l$T$!oxyo#jdpc#Md#Pp|p*&Tkc3~UY'V&d#V`RQ8'!!(5atv@(~UY'Tkc3.&_~ib#)Sql8XVvD,.cuvq#*W]PJ]qYV#$2gqts#+[wc[#a]mh#Mm$msl}/.tutQ$yZ~^$b$,Z]XU./xaXd$}ubp$7+q|in$")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo0
