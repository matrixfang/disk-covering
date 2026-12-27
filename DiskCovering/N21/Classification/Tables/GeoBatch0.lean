import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
import DiskCovering.N21.Classification.PatternGuard
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo0
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "$0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6DVVZfo3k[`xT$|[`xT$!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#-}H.u#/d#")
private noncomputable def path1 := certify_kernel% (routeData% ")/TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3#~X`xT$aY`xT$rY`xT$l$!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#i*a*a*cCcC.S,u#x#")
private noncomputable def path2 := certify_kernel% (routeData% "'.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6x#!#$%d#f#h#&'d#(d#)d#*d#+d#,d#w=w=w=-W;k#n#q#t#w#")
private noncomputable def path3 := certify_kernel% (routeData% "$,~X`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#")
private noncomputable def path4 := certify_kernel% (routeData% "!0!TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8TiSRY)_ydcc&k[`xT$|[`xT$p]`xT$R^`xT$kxdcc&!#$%&'(d#f#h#j#l#)q2q2q2q2*q2+f#,d#-.e<e#/n#oC")
private noncomputable def path5 := certify_kernel% (routeData% "!0!TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3TiSRY)|wxTf6|[`xT$_]`xT$R^`xT$^e}ns8|xdcc&!#$%&'(d#f#h#j#l#)q2q2q2q2q2*+e#,d#-.d#/l#")
private noncomputable def path6 := certify_kernel% (routeData% ")*TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3l$!#$%d#f#h#&'d#(d#q2q2q2)Q0k#")
private noncomputable def path7 := certify_kernel% (routeData% "./eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8fiSRY)_xxTf6e&!#$%&'()d#f#h#j#l#n#p#*+d#,a*-^?Z?Z?Z?Z?Z?Z?.")
private noncomputable def path8 := certify_kernel% (routeData% "-/aw^hx:[WZfo3TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6p]`xT$R^`xT$S&!#$%&'()*d#f#h#j#l#n#p#r#+,-d#w=w=w=w=w=w=w=.")
private noncomputable def path9 := certify_kernel% (routeData% "*0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6m$}$!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-d#m@m@m@m@m@./w9")
private noncomputable def path10 := certify_kernel% (routeData% "',TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8x#!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#")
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
private noncomputable def ts : List Trace := [path0,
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
private noncomputable def db : List (List Row) := [(rowData% "[79x#x5X&]#o86h#]7:y#S:Z#W#p85i#g;u#5T:Y#X#z<y#<h;t#6_>e#k#{<x#;r?:a$`>d#j#VAU%R%s?9`$}C$#bE=(~C9U$uF;U$cE>'rAV%Q%hDU%R%iDm%I_Gl%J`GX&]#n6W&[##Tkc3|yz,o%=skms3$!!N2w}P{&%|yz,Tkc3F2kjRb&&Qf_>XVvD<Dcnhr&'UQrO]qYV#&P#XmpU'(YlUb#a]mh#5P#uZxi')^Wis#ewPz#KF}PvP(*br{U$icd]$n%B}ebj4,|{ku$qiZQ%$#ia%-zp^{$RbuR%U#~#wrrr-.~[q^%V|Xe%$[$ws`j-"),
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
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo0
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo16
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "--eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8S&!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#")
private noncomputable def path1 := certify_kernel% (routeData% "*0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6m$}$!#$%&'()d#f#h#j#l#n#p#*+d#,d#-d#m@m@m@m@m@m@./f8")
private noncomputable def path2 := certify_kernel% (routeData% "(.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#(d#)*+q2e#g#,j#V-V-w@m@-i?t#w#")
private noncomputable def path3 := certify_kernel% (routeData% "--~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2")
private noncomputable def path4 := certify_kernel% (routeData% "'.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$x#!#d#$%d#&d#'d#(d#)*+g5e#g#,j#V-V-w@-z@s#v#y#")
private noncomputable def path5 := certify_kernel% (routeData% "%-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$|wxTf6U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#")
private noncomputable def path6 := certify_kernel% (routeData% ")3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3l$|wxTf6|[`xT$_]`xT$R^`xT$^e}ns8|xdcc&!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#-]8.q#/d#01PBe#2y#")
private noncomputable def path7 := certify_kernel% (routeData% "+0mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)`%!#$%&'d#f#h#j#l#()d#*d#]8]8]8+,-]8e#g#.m#V-V-cFXF/~@w#")
private noncomputable def path8 := certify_kernel% (routeData% "#0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$|wxTf63Y[`xT$k[`xT$|[`xT$YjSRY)!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#t#w#,-.i.e#g#/~#V-V-")
private noncomputable def path9 := certify_kernel% (routeData% ".0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6yVZfo3e&!#$%&'()*+,d#f#h#j#l#n#p#r#t#v#-m@.m@m@m@m@m@m@m@m@/")
private noncomputable def path10 := certify_kernel% (routeData% ")1mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8l$m$Y[`xT$|xdcc&k[`xT$!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,-./h8q#e#0h#")
def fs : List Pattern := [[[0,1,14],[3,4,14],[6,7,16],[14,15,16]],
[[0,1,14],[3,4,14],[8,9,17],[14,15,17]],
[[0,1,14],[3,4,14],[10,11,18],[14,15,18]],
[[2,3,15],[6,7,17],[11,13,20],[20,15,17]],
[[2,3,14],[9,11,19],[0,14,20],[19,13,20]],
[[0,1,14],[12,13,0],[4,6,15],[14,3,15]],
[[2,3,14],[8,9,18],[18,12,20],[0,14,20]],
[[5,7,17],[11,13,19],[10,19,18],[8,18,17]],
[[3,4,15],[9,10,11],[11,13,19],[14,15,19]],
[[5,6,15],[11,12,13],[0,14,19],[3,15,19]],
[[0,1,14],[9,10,11],[14,3,20],[15,6,20]],
[[0,1,14],[5,6,15],[14,3,15],[11,18,13]],
[[0,1,14],[5,6,15],[14,3,15],[9,17,11]],
[[3,4,15],[8,9,16],[11,12,13],[15,6,16]],
[[1,2,14],[4,5,16],[12,0,14],[14,15,16]],
[[7,8,18],[13,0,20],[9,11,18],[18,19,20]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path14,
path0,
DiskCover.Shared.path0,
path1,
path2,
path3,
path4,
path5,
path6,
DiskCover.Shared.path15,
DiskCover.Shared.path16,
DiskCover.Shared.path17,
path7,
path8,
path9,
path10]
private noncomputable def db : List (List Row) := [(rowData% "w5R&j#{G*Bz<D0h;Km#_>(V#{<C/r?->`>;+VA-Z#s?d$j#jBEHWA.Y#}CM0kBFGbEI+~CN/uF;;cEJ,YH)AvF<<l6Q&k#SJR&j#X<Ll#TJKm#~>6Kb@q$NzLU%#VJU%#{LV%$!!!Z&ImYjo7'vpwR#k^g^#){#R|hr+(z[[e#oxyo#=H_SjX')~vnv#sd^R$G4so`m&*ScRY$w~pd$p$1V~yr/+W}ek${jTv$93ZSS_%,[ix|$PVhX%)9wx`s$-`T]`%Tqzj%&9Txqo$.dooq%X]_|%01sus_$/hZST&]wq_&4'}f_S$"),
(rowData% "w5N]&{G)$z<5P#h;`%d#_>K>{<6Or?U#$`>L=VAKx#s?V##jB!IWAL-}C'7kBc$*bE!%~C(8uF&%cE!&YH*#vF%&l6M[&SJN]&X<a%e#TJ`%d#tA!V$WCb$B^Nc$v$VJc$v$_Nb$w$!Tqzj%`T]`%F_&is~~7'icd]$tutQ$t%5Vb`^5(ewPz#pZbo#73cQ}T%)a]mh#lo}]#+;u~gR%*]qYV#hTkK,z#RoRr++XVvDdiW:LU#a|Za),Tkc3`}s(]$/elwu,-!!(4atv@.`}s(Tkc3&!Zfq3/diW:XVvD&$ur|4"),
(rowData% "w5^$V#{G1Ez</%h;V#Y&_>)){<0&r?#+`>**VA(;s?$,jB:9WA'<}C_$V#kB9:bE<:~C3@uFD:cE^#FYH2FvFC9l6_$U#SJ^$V#X<U#Z&TJV#Y&jDz#t#|ED^#pOX#T%VJX#T%qOW#S%!w~pd$ScRY$n$2yPnh/']qYV#hTkKH^&kkr~7(XVvDdiW:(%P[{B)Tkc3`}s((#ogtA*!!*1gaTK+`}s(Tkc34$_yyw#,diW:XVvDu#o#owqx--hTkK]qYV#*X#{~ZP(.lo}]#a]mh#;_#grpX)/pZbo#ewPz#3.mqga$"),
(rowData% "w5>X#{Gj$D[7'c#x5=W#o8d$B]7(b#S:Q#)p8#Q#g;b#$T:L^$z<W#Ah;c##_>2~#{<X#Br?49`>N*s?c$T#bET#a%b9g$2t:(g$fKl$v$}>^#w#a@t$;]NT&[#|ES#`%rHk$CfR#f#T&gR#g#S&iKm$w$_NS&]#!qiZQ%vUzi$|#{#_]Y[/#m}vn$rjgW$C,m]qo%$icd]$n~Su#^$AXm_n-%ewPz#jdpc#S#Y#P^sw)&a]mh#fx]Q#7[$PTRW-']qYV#b^y?,CcRop%(XVvD^rf.i#^#i]|n+)Tkc3!a#1gjVy(*!!c$T#VeR^.-b^y?]qYV#T#a%cTYQ3"),
(rowData% "w5`%N{Gn$l$[7#$x5#%o8%!]7$#S:##p8$#g;p#n#T:u%v#z<=Y$h;q#o#_>@^${<>Z$r?s#p#`>?_$VAc$;s?r#q#jBa$o%WAb$<b9$$t:r%y#SJq%z#VC`$n%RQ#a$o%n6c%IUJp%{#fR#0Q#TQ#`$n%sHo$m$gR#/R#!sd^R$tutQ$~'n#_Rf}A#ewPz#pZbo#%#Pbn7$a]mh#lo}]###ssa.%]qYV#hTkK!%TRn5&XVvDYh^DT$f%az{v6'Tkc3U|y2T#;}WT^((!!]#%sT|f()U|y2Tkc3T#>u}^c(*Yh^DXVvD@V#ej`q(+^SqU#]qYV##Z&{Wgo7"),
(rowData% "[7Pb$oj#x5bW$ak(o8}u#]u#]7x{$_-S:|P#ue%p8|u#[u#g;[x$i}$T:zk%f}$r?Wv%mX#`>Rn#[_+VAv_%`Gs?Xv%lX#jBnW$UU$WAw_%aG}CWDvr$kBoW$VU$bEgNhd%~CXDwr$uFaj*xh$cEfNid%l6|b(fR&~7y;|u#SJTw'ex'_G`j*yh$m6aj*xh$Y<]x$h}$~>Qn#]_+hKYZ#r`(VJSw'dx'w:yl&^8iKZZ#s`(#V|Xe%~[q^%m+PV*T]i`kK$RbuR%zp^{$zU#kQ${~Y|y-%}ubp$vUzi$zv$io#aQdps2&yZ~^$rjgW$We($iYuyzB)a]mh#YlUb#UX$nU*aR{m_K*]qYV#UQrOa8|~#avm[Y,+XVvDQf_>XW#t^#clvQr*,Tkc3|yz,gd#p>Zr~m{)-!!oq#pA{{TQu*.|yz,Tkc3yk)oKsj^v{E"),
(rowData% "w5d$G{G6C[77&x5&Oo833]78%S:!7p84!g;3^#T:m%6z<0S#h;4_#_>HE{</T#r?X#-`>GFVAw#}%s?W#.YH5DvFS%p#b9!4t:l%$SJm%5sAv#|%oOw#}%pOv#|%`GT%q#fR#[#]$o6a$w#VJl%6gR#]#[$!oxyo#pZbo#~#j#oyR{.#a]mh#lo}]#3Ku_[Q'$]qYV#hTkK&7Vdee$%XVvDdiW:47mSpU%&Tkc3U|y2Z%ImSbh2'!!B,Rebk%(U|y2Tkc3:0_~qT%)Yh^DXVvD2:iUpY%*^SqU#]qYV#@Z&kc[k7/xaXd$w~pd$h%M_S^s4"),
(rowData% "w5b$;{G}$Y%[7n#l#x5c$<o89~#]7o#m#S:<Q$p8:P$g;u#r#T:;R$z<X&]#h;t#s#VA<R$s?~#8jB4g#WAx#=}C`#i#kB3f#bE|#>~C9S$j=W&[#`@P$7[NX$s#{E}#=qH|$Z%RQ#P#l$jDy#<SQ#Om$pOIW%uA_#d#qOJX%_NW$r#!]qYV#UQrO<t%_dSa5#XVvDQf_>DQ#qf`i($Tkc3|yz,V#3]YTQ(%!!T##Zswk'&|yz,Tkc3Z#0wRbX('Qf_>XVvDc$P%Ti~d5*jdpc#qTXj#d#i$TZdv0+n~Su#uok{#f#JwY[t*,rjgW$yZ~^$r#$Xpzx*-vUzi$}ubp$f$f#RbUs0"),
(rowData% "w5,c#{G`%$[7;_#x5+b#o8W#H]7<^#S:z#Kp8X#Gg;=IT:HAz<Q#Oh;c%h#_>/S#{<R#P#r?,I`>0T#VAJGs?+JjBe$FWAIHbE9X$cE-P#t:T#m#W<t$c$fKq#~%VCd$E{Ee$F|En#|%rHa%#SQ#p#P&iKp#P&TQ#q#~%!m}vn$xaXd$U%e#w{sd3#icd]$tutQ$E%VUl~%$ewPz#pZbo#=7wWuz%%a]mh#lo}]#Cr#iPVk+&]qYV#hTkK,j#ZrcP*'XVvDdiW:a$h$o^XX3(Tkc3`}s(D%Pi{g%)!!:,iS^p$*`}s(Tkc3@$}[PP%+diW:XVvDk#m#ycvU--fx]Q#a]mh#9X${t^s,.vpwR#qTXj#-P#g^a~&"),
(rowData% "w5/]&{G[#%[7&.x59!o8#0]7%-S:d#1p8$/g;1.T:KY#z<9)h;2-_>)3{<0+r?IG`>k%z#VA-Is?JHjB,CWA.J}C>=kB+DbE]#&~C=>j=,4|>b%_$fKX%p${E[#%qH]#&n6H[&SQ#G]&w:a$k#iKW%q$TQ#H[&!PVhX%zp^{$j#X&{~bY8#{jTv$vUzi$5.gylh$$w~pd$rjgW$'$o|n?%sd^R$n~Su#b#?Pc`s)&ewPz#`cvm#[#MqqV})'a]mh#[wc[#)5oqia$(]qYV#W]PJ(=}i~T%)XVvDSql8q$r$gh}P5*Tkc3~UY'>#aQWv$+!!8(cgPf$,~UY'Tkc34(}f_S$-Sql8XVvD@BXwgs&"),
(rowData% "w5m%{#{GIH[7.,x5+4o82.]77*S:MZ#p81-g;$0T:b#2z<%.h;#/_>7!{<&-r?U#4`>1[&VAQ#+s?V#3jB;IWAR#,uF,IcE<JYHJGvF+Jl6b%^$~7,3SJX%q$VC<J{E;IUJW%p$v:a$j#fR#H]&P?H]&gR#G[&!iTy}%dooq%s$s$Vs|U5#eifl%`T]`%$>kurP%$a}RZ%[ix|$'6mvf[$%]cow$W}ek$^#NmZzT*&}ubp$xaXd$`#@cw]j)'yZ~^$tutQ$'#o|n?(uok{#pZbo#3-mqga$)qTXj#lo}]#f#x%_[ko6*mitW#hTkK&=e}{S%+i}aFdiW:8?Z|_S&.!!F!_m{P&/~UY'Tkc3@$}[PP%"),
(rowData% "w5i%`${G8D[72)x5.4o84)]7%<S:B_#p83*g;6(T:9c#z<(:h;5'_>+6{<1'r?+]#`>t%|#VACJs?,[#jBM2WADI}CI)kBN1bE7C~CJ*l6t%}#~7-3SJR&j#k=,3}>P&i#gKY&U#UJQ&k#v:)p$hKZ&V#}E8DsH7C!!!P&l#}[Xj6#~UY'Tkc3>,oZP]%$Sql8XVvD04cUag$%W]PJ]qYV#0g#eh`j)&fx]Q#k^g^#%i#gPmp)'jdpc#oxyo#/4Xmbf$(n~Su#sd^R$;0mtgY%)rjgW$w~pd$~%AXtZT6*vUzi${jTv$93}Zq]%+zp^{$PVhX%+9eilw$,~[q^%Tqzj%&9m`en$-SwTp%X]_|%4;Vq^e%"),
(rowData% "w5'Z&{GY#5[7%4x55!o8%6]733S:d#-p8&5g;1.T:GW#z<9)h;2-_>+3{<0+r?IG`>s%~#VA+Is?JHjB<KWA,JuFT#+cE;LYHZ#6vFS#,l6<Y&~78!SJQ#Z&k=,4}>h%c$gK_%t$UJR#Y&v:]$e#hK^%u$XC;L}E<K!PVhX%zp^{$`#u%PQV{5#{jTv$vUzi$94}Zq]%$w~pd$rjgW$7$eRed$%sd^R$n~Su#`#ATizl)&ewPz#`cvm#W#KTdzg)'a]mh#[wc[#)5oqia$(]qYV#W]PJ&=}qZT%)XVvDSql8y$v$V~xw5*Tkc3~UY'@#}[PP%+!!F#_m{P&.diW:i}aF:Bujwb&/hTkKmitW#(@Xkd^%"),
(rowData% "w5+E{GT#<[7.Ix5,Fo8JG]7-JS:s%P$p8IHg;0,T:+4z<2.h;9*_>GZ#{<1-r?&6`>d#,VA54s?%5jB5$WA#3}CY#6kB'[&bES#;~CZ#5t:h%b$W<,3fK_%u$sA8!VC<Z&yLQ#Y&|ET#<rHS#;iK^%t$P?]$d#{LR#Z&!Tkc3~UY'J+_mUd&#!!8%cgPf$$~UY'Tkc3>$aQWv$%Sql8XVvDy$w$V~xw5&W]PJ]qYV#&>}qZT%'[wc[#a]mh#)6oqia$(`cvm#ewPz#W#Nw^fm))n~Su#sd^R$`#@cw]j)*rjgW$w~pd$9#Rffn$+vUzi${jTv$71c~R~$,zp^{$PVhX%`#v%wikT6-~[q^%Tqzj%(OiScS'"),
(rowData% "[7Z#(x50c#o8>8]7/<S:k)V%p8Q+a0g;g#q-T:j)U%z<z$V(h;Q(U$_>t$u.{<j;W2r?U*u*`>u$t.VAf,V%s?V*t*jBp+b$WAg,U%}Cf(^(kBq+c$bEQ$l)~Cg(_(uF]Jd2cER$m)~7KAb9e*v0SJh)i1X<k&j+k=g>R,yLQC7`G[Je2n6/b#UJkJQ1VJQC7{LRC8#}ZeW&SwTp%i#i#yXla,$yoQu%~[q^%0R#ZjmZ'%uTnc%Qh~W%f#g3uR^z{#&qiZQ%|{ku$S(k*gdR]W#'m}vn$xaXd$|*P&o~xqS#(icd]$tutQ$`>b%q^^iV%)ewPz#pZbo#`'~%_nywC*a]mh#lo}]#`$n'qusPA+]qYV#hTkKFh'Xyj[>,XVvDdiW:Z%z%in`l;-Tkc3`}s(e&^#{ibQ9.!!_Lv*yx^_r&"),
(rowData% "w5/@{G=+[7/_#x5l$n#o8GL]70^#S:S#0p8HKg;O-T:T#/z<??h;P#._>+E{<@@r?}%p#`>,FVA&#s?$&jB,&WA!(uFF0cEKg#YH(X#vFE/`@~%m#rA%%nOT&h#qH8Mm6{$P#eR#b%#WC+%|ELf#pOAk#qOb%#gR#c%$!m}vn$xaXd$K6RYwT'#icd]$tutQ$z$1kuXx0$ewPz#pZbo#93ZSS_%%a]mh#lo}]#-=XjWa%&]qYV#hTkK&;P^~y$'XVvDdiW:23{^rm$(Tkc3`}s(6'kqW]$)!!X&Kgm]e7*!Tkc3($atv@+^rf.XVvD,,_pue#.vpwR#k^g^#'u#wsyQ+/z[[e#oxyo#?J][^g'")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo16
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo32
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "!0!#mX`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<")
private noncomputable def path1 := certify_kernel% (routeData% "&,TiSRY)TZ`xT$fZ`xT$okSRY)p]`xT$R^`xT$^e}ns8g#_ydcc&r%!#$d#%d#&d#'d#(d#)V4h#k#n#q#*a*+r#")
private noncomputable def path2 := certify_kernel% (routeData% "+,TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6p]`xT$R^`xT$[WZfo3`%!#$d#f#%&d#'d#(f#)d#*d#y6+|6i#l#q#")
private noncomputable def path3 := certify_kernel% (routeData% "),TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)|wxTf6p]`xT$R^`xT$[WZfo3l$!#$%d#f#h#&'d#(f#)d#*d#y6y6+k5j#m#")
private noncomputable def path4 := certify_kernel% (routeData% "&,TiSRY)TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8g#|wxTf6T&!#$d#%d#&d#'d#(d#)V4h#k#n#q#*e<+p#")
private noncomputable def path5 := certify_kernel% (routeData% "!,!TZ`xT$^kSRY)_]`xT$p]`xT$R^`xT$^e}ns8TiSRY)|xdcc&a%!#$%&'(d#f#h#j#l#)q2*V-i5+d#_8]8]8")
private noncomputable def path6 := certify_kernel% (routeData% "-*eiSRY)fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8S&!#$%d#f#h#&'d#(d#q2q2q2)Q0k#")
private noncomputable def path7 := certify_kernel% (routeData% ".*eiSRY)fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8e&!#$%&d#f#h#j#'(d#q2q2q2q2)o.")
private noncomputable def path8 := certify_kernel% (routeData% ",*eiSRY)fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8q%!#$d#f#%&d#'d#(d#q2q2)c1j#m#")
private noncomputable def path9 := certify_kernel% (routeData% "**eiSRY)fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8}$!#$%d#f#h#&'d#(d#q2q2q2)Q0k#")
private noncomputable def path10 := certify_kernel% (routeData% ",*eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3q%!#$%&'d#f#h#j#l#(q2q2q2q2q2)")
private noncomputable def path11 := certify_kernel% (routeData% ".*TiSRY)TZ`xT$^kSRY)_]`xT$p]`xT$R^`xT$^e}ns8e&!#$%&d#f#h#j#'(d#q2q2q2q2)o.")
private noncomputable def path12 := certify_kernel% (routeData% ")*TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$[WZfo3l$!#$d#f#%&d#'d#(d#q2q2)c1j#m#")
private noncomputable def path13 := certify_kernel% (routeData% "(*TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8Z$!#$d#f#%&d#'d#(d#q2q2)c1j#m#")
def fs : List Pattern := [[[1,2,14],[6,7,17],[12,0,20],[14,17,20]],
[[3,4,15],[8,9,18],[12,0,20],[18,20,15]],
[[0,1,14],[2,3,14],[5,16,20],[16,8,20],[14,15,20]],
[[0,1,14],[2,3,14],[6,7,16],[10,11,12],[17,10,16]],
[[5,6,16],[7,8,16],[11,12,13],[13,0,19],[14,3,19]],
[[7,8,17],[9,10,17],[11,12,13],[13,0,19],[14,3,19]],
[[0,1,14],[2,3,14],[7,8,17],[11,12,13],[11,19,17]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,11],[9,18,16]],
[[3,4,14],[7,8,16],[9,10,16],[12,13,18],[0,14,18]],
[[0,1,14],[3,4,14],[4,5,15],[8,9,16],[6,16,15]],
[[3,4,14],[6,7,16],[8,9,16],[12,13,19],[0,14,19]],
[[3,4,14],[8,9,17],[10,11,17],[12,13,19],[0,14,19]],
[[0,1,14],[5,6,15],[10,11,18],[12,13,18],[14,4,15]],
[[0,1,14],[4,5,15],[8,9,16],[5,7,16],[14,3,15]],
[[4,5,15],[7,8,17],[9,10,17],[14,3,15],[13,20,14]],
[[2,3,14],[11,12,19],[12,13,20],[0,14,20],[8,18,19]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path5,
DiskCover.Shared.path12,
path0,
path1,
path2,
path3,
path4,
path5,
path6,
path7,
path8,
path9,
path10,
path11,
path12,
path13]
private noncomputable def db : List (List Row) := [(rowData% "[7WV$Pp$x5hn%`[#o8vb#V@]7vEx^#S:vy#gT#p8t.pd%g;tV$t%T:wy#fT#z<lt#^Z#h;uV$u%_>_R#xq%{<mt#_Z#r?XHhP#`>qt#w/VAV#W&s?Ph'mS$jBk%f%WAU#X&}Cy'd#kBj%g%bEP)T$~Cx'e#uFQMs~&cE~(S$~7P{$Ub#b9mo#kt$SJlk&dc#}>~v$Rd%a@W`(SS#]NXW+|`$`GRMr~&n6in%a[#fR#jk&cs%VJmk&ec#_NWW+}`$gR#kk&bs%#m}vn$rjgW$pt'od#Zwxpu>$icd]$n~Su#nW$r?kZWa|,%ewPz#jdpc#lW$Y`$_kRac1&a]mh#fx]Q#|-[X#cVVzw'']qYV#b^y?X3hV#mp}dv'(XVvD^rf.{v$jg$q`c`Z4)Tkc3!yl$pBkRksb/*!!Vi'e~#a`rdb>+!Tkc3e$B]Q`h.,^rf.XVvD_$R$ZPUz0-b^y?]qYV#V#i%VcPy3.fx]Q#a]mh#QT#o|&ujqWi:"),
(rowData% "[7t/*x5_(QDo8d-Q)]7u/)S:a%Q6p8e-R)g;}%j'T:k+y#z<,Eh;u:Z-_>@?{<+Fr?T#-`>?@VA{+o<s?S#.jBq#V*WA~%g$}Cs(m-kBU7y%bE;u/~Cr(l-uFdDe'cE<t/t:z.X4W<r>n'fKoKh.sAz'U?VCe5~-oOh/VK`GeDd'n6^(RDfR#U>l>qOi/UKgR#V>m>iKnKi.#a]mh#fx]Q#f)xCq_awn%$]qYV#b^y?a$Y)wuTrF%XVvD^rf.u0~.eVlZS$&Tkc3!i/p%idUfh#'!!P;e,}Ubdu$(!Tkc36(]zrZ$)^rf.XVvD64Vftv$*b^y?]qYV#w*{<uykQ~$+fx]Q#a]mh#^$m,k_zgV#,jdpc#ewPz#b0g1q}R^Z$-n~Su#icd]$^)X$mTcyF.rjgW$m}vn$xC`*{nXvo%"),
(rowData% "w5k%S#[7*#x5&(o80!]7!,S:&$p8#(g;<(T:9i#z<7T$h;;'WAW%~$l6n%N~7))SJw%Ec9-'u:6j#TJ)q#l=8S$fR#7T$uAX%P%gR#W%~$WJn%KhR#o%L!!!k%S#oae_4#!Tkc3.&sin`#$`}s(XVvD0,X~ur#%diW:]qYV#$*}e]E&hTkKk^g^#$o#ZS{W*'lo}]#oxyo#Q#}#avP{,+W}ek$ZWb}$W%~$_Utk7"),
(rowData% "w5I?{GX#Ag;,ET:J@z<DAh;+F_>k%Z${<CB}Cp#FbE!2~Cr#HuFA8cE!1YHW#BvF<^&l6J@SJI?u:I?TJJ@~>j%Y$zLk%Z$kD'v%aG(w%lDk%Z$|Lj%Y$!k^g^#lo}]#0`#ZtR`(&!!T#'Zswk''U|y2Tkc3:&}aoi$(Yh^DXVvDw${$i^xU6,d}YP$sd^R$p#Fw[me+-tutQ$sd^R$r#X#cbWX,.xaXd$w~pd$A(c{z[%/|{ku${jTv$=l%kUXb1"),
(rowData% "{G^#e#g;G8T:S#Q&z<G?h;H7jB.KWAH@}CR#MkB-LbE_&@~CQ#NuF2&cE?<YH[#c#vF1%j=H@xLG?sAG?yLH@|En%Y#rHo%Z#sHS#Q&TQ#T#R&x:T#R&UQ#S#Q&!ZWb}$zp^{$^#e#Rxet+&oxyo#pZbo#z#j%azq{5'k^g^#lo}]#!U#{w{m'+!!T#-Zswk',U|y2Tkc3F#VaVa%-Yh^DXVvD]%m#XeWa1.^SqU#]qYV#/@]sva%/bnTh#a]mh#l#_#wmWP,"),
(rowData% "{G|#(g;Q#+T:P$r%z<A?h;R#,_>+E{<B@r?J?`>,FbEm$g%~CI@uF*.cEE#YHx#*vF)-`@I@[NJ?iDJ?]NI@|Ev#d%rHw#e%sHP$r%TQ#~#s%x:~#s%UQ#P$r%!w~pd$himb$|#(mSdx+&]qYV#^SqU#N|%_ltX6'XVvDYh^D25ekqv$(Tkc3U|y28'X|Pf$)!!T#(Zswk'-lo}]#k^g^#s#V&cvVb4.pZbo#oxyo#=,qin}$/tutQ$sd^R$Q$%us^~+"),
(rowData% "w5I?{Gm$f%g;,ET:J@z<B?h;+F_>R#+{<A@r?P$s%`>Q#,bEx#'uF)0cE|#)YHE$vF*/l6J@SJI?u:I?TJJ@b@~#r%^NP$s%}Ew#d%sHv#e%~EP$s%`N~#r%!k^g^#lo}]#s#U&cvVb4&!!T#'Zswk''U|y2Tkc38(X|Pf$(Yh^DXVvD26ekqv$)^SqU#]qYV#N}%_ltX6-himb$w~pd$x#'mVnd+.xaXd$w~pd$U$(mw^a,/|{ku${jTv$=-PkRV%"),
(rowData% "w5H?{G.Lg;H8T:G@z<S#R&h;G7jB[#b#}C1&kB^#d#bE?;~C2%uFQ#McE_&?YH-KvFR#Nl6G@SJH?u:H?TJG@l=T#Q&zLS#R&XCo%Y#}En%Z#YCS#R&|LT#Q&!!!T#.Zswk'&lo}]#k^g^#!V#{w{m''pZbo#oxyo#z#k%azq{5+zp^{$ZWb}$[#b#oWaf+,[ix|$ZWb}$n#`#X_]_,-`T]`%_rt`%/?]sva%.dooq%c^Xr%]%l#XeWa1/hZST&gxkT&F$VaVa%"),
(rowData% "w5BZ${G~#Nz<?X#h;W%|$_>S#>{<@W#r?`#Q#`>T#=bE8l#~Ca#R#uFq%r#cE7m#YHk#%vFEm#W<X%}$SJW%|$a@a#R#yL`#Q#jD`#Q#zLa#R#aGz$(sH6IqOg$Dp6AY$WJX%}$rOf$C!_rt`%`T]`%^#X%kwQb2'sd^R$tutQ$v%t#RWp`7(oxyo#pZbo#5;qyXn%)k^g^#lo}]#-n#Tqkj*-!!w#;etgb+.U|y2Tkc3Z%'kofz//Yh^DXVvDFi#iZzt*"),
(rowData% "w5iHy3{Gl3X3z<j#T6h;YI|*_>YEu,{<n#v6}C[4t3kBVI|4bEn(f:~C]4u3uF_(U9cEo(g:YHm3W3vF^(V9l6hHx3SJiHy3X<iHy3TJhHx3Y<Bz*l=Z%DhKz%X*XCUI}4{LVI|4Q?ZEt,|LUI}4jK{%W*!c^Xr%dooq%{6REmxYij&'w~pd$xaXd$tJV-TrwVr&(sd^R$tutQ$xFQ,mw[^]&,XVvDYh^Dy6rFi[mQr&-Tkc3U|y2m-p(Pyhwg#.!!}.a#wsjje#/U|y2Tkc3_-}'on{jd#"),
(rowData% "w59]${GY$)z<S#@h;[#W&_>`#Q#{<T#?}C4b#kBa#R#bEa#^#~C3c#uFT&2cE`#_#YHc#DvFf#P#W<]#X&SJ[#W&}>a#R#yL`#Q#WC`#Q#zLa#R#aGl$`#sHH;TQ#u#{#p6:[$WJ]#X&UQ#t#z#!ZWb}$[ix|$r$T$}|ce2'oxyo#pZbo#`$h%o{p`7(k^g^#lo}]#-p#Vvit*,!!s#1Xl|{*-U|y2Tkc3N&RpXf&.Yh^DXVvDs$o#{{`[0/^SqU#]qYV#%s#aVV|*"),
(rowData% "w5|#]#{Gf#l#z<`#/h;}#x%_>KK{<a#0r?1Y#`>LLVAc#S#s?2Z#uFo$P%cEb#T#YH:g#vFp#-W<|#y%SJ}#x%sAb#T#]Nc#S#|Ec#S#^Nb#T#aGMr$sHN(TQ#!m$p6}#[#WJ|#y%UQ#!l$!w~pd$xaXd$d%1mlUh2']qYV#^SqU#>W&mV[a7(XVvDYh^D6=yUmv%)Tkc3U|y2</qlk^%*!!s#(Xl|{*.lo}]#k^g^#]#T&sp|s4/pZbo#oxyo#W#Z#_ykp*"),
(rowData% "w5V[$cX+{Gzj$}}#z<nQ&iw$h;le%Qm%_>r{%^,{<cx#~}$r?SU&dN`>g_)jY'VAnj$bg$s?TU&eNjB^EYv$WAoj$cg$}C{j$|}#kB_EZv$l6U[$bX+SJV[$cX+k=]X$g(}>rb%yd'gKgY#`k'jDzj$}}#pO{j$|}#sH{j$|}#qOzj$}}#WJU[$bX+[<me%Rm%jKfY#ak'!PVhX%Qh~W%t0aW-aVvw}Y#'ewPz#fYhy#[g)hEcSXzpE(a]mh#bnTh#`S$^Y%VXXzk5)]qYV#^SqU#cY%~W(kkby]A*XVvDYh^Dej#|h#cjT[q,+Tkc3U|y2au#v0ov{Vt*,!!Z`%]HmdgRU3"),
(rowData% "w5{%{#{Gv#u#g;'R$T:h%S#z<|%Lh;)~#}Ct#r#kBy%t#bE?`$~Cu#s#uF@d$cE@a$YHw#t#vF?e$l6z%z#SJ{%{#X<0#k=&JgK3GWCx%u#zLy%t#m=y%t#{Lx%u#WJz%z#x:i%T#jK4H!c^Xr%dooq%T$q%wTxu7&w~pd$xaXd$n%Nu}|b5'sd^R$tutQ$U&S#oWT|7,XVvDYh^DT$h%yW{P7-Tkc3U|y2V#=cYWl(.!!_#%ypYq(/U|y2Tkc3X#@wZZz("),
(rowData% "g;~#MT:BY$z<El#h;k#&_>7n#{<q%s#r?a#S#`>8o#bET#>~C`#T#uF@X#cES#=YHW%}$vF?W#W<6Jj=z$'fKg$Ca@`#T#]Na#S#jDa#S#^N`#T#VJX%|$w:AZ$iKf$DtHX%|$WJW%}$&]qYV#^SqU#^#W%kwQb2'XVvDYh^DFh#iZzt*(Tkc3U|y2Z%&cfpP0)!!w#<etgb+-lo}]#k^g^#-q#Vvit*.pZbo#oxyo#5<qyXn%/tutQ$sd^R$v%u#RWp`7"),
(rowData% "w5YEu,{Gn#v6g;[4t3T:VI|4z<p(f:h;]4u3_>Z(x8{<q(g:r?g3Q3`>Y(y8VAkHy3s?f3R3YHj#T6vF[I|*t:UI}4SJVI|4_GkHy3RQ#jHx3`GBz*rHZ%DfR#z%X*o6ZEt,VJUI}4gR#{%W*vAjHx3UQ#kHy3!sd^R$tutQ$xFQ,mw[^]&&XVvDYh^Dy6rFi[mQr&'Tkc3U|y2k-p(qknng#(!!{.m#qW^`e#)U|y2Tkc3]-w'kPeQd#*Yh^DXVvDT7{Dm}Xbj&/tutQ$sd^R$vJV-antar&")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo32
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo48
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "*0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6}$~$!#$%&'()d#f#h#j#l#n#p#*+d#,d#-d#m@m@m@./Z4l#")
private noncomputable def path1 := certify_kernel% (routeData% "(0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6y#Z$!#$%&'d#f#h#j#l#()d#*d#+d#,d#-d#m@m@m@m@./Y;")
private noncomputable def path2 := certify_kernel% (routeData% "'0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8h#x#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#m@m@m@./k<l#")
private noncomputable def path3 := certify_kernel% (routeData% "+2mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6TZ`xT$fZ`xT$wZ`xT$p]`xT$R^`xT$[WZfo3`%!#$%&'d#f#h#j#l#()d#*d#+,-T4e#g#.l#/d#0d#q2q2q2kG1w2l#o#z#")
private noncomputable def path4 := certify_kernel% (routeData% "),~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6l$!#$d#f#%&d#'d#(d#)d#*d#]8]8+}6j#m#p#s#")
private noncomputable def path5 := certify_kernel% (routeData% "/,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8v&!#$%&'()d#f#h#j#l#n#p#*]8]8]8]8]8]8]8+")
private noncomputable def path6 := certify_kernel% (routeData% "',TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6x#!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#")
private noncomputable def path7 := certify_kernel% (routeData% ")3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6[$l$!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-d#.d#/d#0h#kGkGkGkG12WB")
private noncomputable def path8 := certify_kernel% (routeData% ",-TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%d#f#h#&'d#()*V-e#g#+j#V-V-R>w=w=,b;")
private noncomputable def path9 := certify_kernel% (routeData% ")2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$k[`xT$|[`xT$VVZfo3l$!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#.r#/d#0d#q2q2q2sKsK1[4m#p#mM|#P$")
private noncomputable def path10 := certify_kernel% (routeData% "+-TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$`%!#$d#f#%&d#'d#()*{/e#g#+j#V-V-R>w=,s<t#")
private noncomputable def path11 := certify_kernel% (routeData% "--TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$S&!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,")
private noncomputable def path12 := certify_kernel% (routeData% "&-TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&uUZfo3g#p]`xT$R^`xT$^e}ns8_]`xT$!#$d#%d#&d#'d#(a1h#k#n#)*+R;e#g#,q#V-V-")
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
private noncomputable def ts : List Trace := [path0,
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
private noncomputable def db : List (List Row) := [(rowData% "w5f+yi#{GxY%Rv#[7P%yIx5Ur#S7o8~W#y8]7~$xIp8[v'n[(VAX`(tn$jBRp#^3WATFXR#}Cez#pX#kBu;ka%bEot$_g#~Cdz#qX#rA[U)ml#UCvZ$[~$nOTa+ob#{Ent$^g#qHot$_g#rHZ6`^%n6m{#tS#fR#va$Vb&e9]~(us'gR#[~(ts'hR#Ta+ob#rOSa+nb#!qiZQ%vUzi$`d%{`%T^faW9#m}vn$rjgW$Uo#u4}xog[*$icd]$n~Su#~Z#~2mwzy[(%ewPz#jdpc#[v'n[(]j_g_K*!!X`(tn$gwzqhB+!Tkc3Vf$y@anVVn.,^rf.XVvDZf$yW$TcWry1-b^y?]qYV#ZJPp$cww^m/"),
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
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo48
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo64
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path1 := certify_kernel% (routeData% "%-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#")
private noncomputable def path2 := certify_kernel% (routeData% "$-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8D!#d#$%d#&d#'d#(d#)d#*d#+d#R;,U;i#l#o#r#u#x#")
private noncomputable def path3 := certify_kernel% (routeData% ",-eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8q%!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#")
private noncomputable def path4 := certify_kernel% (routeData% "!.!fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8eiSRY)|[`xT$_]`xT$p]`xT$k[`xT$!#$%&'(d#f#h#j#l#)q2q2q2*+,q2e#g#-j#V-V-w@m@")
private noncomputable def path5 := certify_kernel% (routeData% "'.eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3x#p]`xT$R^`xT$^e}ns8_]`xT$!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,Z?e#g#-r#V-V-")
private noncomputable def path6 := certify_kernel% (routeData% "#.3aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$TZ`xT$fZ`xT$wZ`xT$rY`xT$!#$%&'(d#f#h#j#l#)q2*+,V-e#g#-j#V-V-w@m@m@m@")
private noncomputable def path7 := certify_kernel% (routeData% "(.TiSRY)TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#(d#)*+q2e#g#,j#V-V-w@m@-i?t#w#")
private noncomputable def path8 := certify_kernel% (routeData% "*.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<")
def fs : List Pattern := [[[4,5,15],[8,9,18],[10,11,18],[12,0,20],[14,15,20]],
[[0,1,14],[5,6,16],[9,10,19],[11,13,19],[14,15,16]],
[[7,8,18],[9,10,19],[13,0,20],[11,13,19],[18,19,20]],
[[6,7,17],[7,8,18],[12,13,19],[9,11,18],[18,19,17]],
[[0,1,14],[3,4,14],[5,6,15],[13,0,20],[14,15,20]],
[[0,1,14],[3,4,14],[6,7,16],[10,11,17],[8,17,16]],
[[0,1,14],[3,4,14],[8,9,17],[12,13,18],[10,18,17]],
[[3,4,15],[7,8,16],[10,11,18],[12,0,18],[15,6,16]],
[[0,1,14],[4,5,15],[9,10,18],[11,13,18],[14,3,15]],
[[0,1,14],[4,5,15],[12,13,18],[9,11,18],[14,3,15]],
[[2,3,14],[7,8,17],[12,13,19],[9,11,17],[0,14,19]],
[[0,1,14],[4,5,15],[9,10,11],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[8,9,18],[11,12,18],[14,3,15]],
[[2,3,14],[7,8,17],[10,11,17],[12,13,19],[0,14,19]],
[[0,1,14],[4,5,15],[11,12,18],[8,10,18],[14,3,15]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path34,
DiskCover.Shared.path36,
path1,
path2,
path3,
path4,
path5,
path6,
DiskCover.Shared.path60,
DiskCover.Shared.path60,
path7,
DiskCover.Shared.path20,
path8,
DiskCover.Shared.path61,
path8]
private noncomputable def db : List (List Row) := [(rowData% "w5!#[7*]#x5l$+o89V#]7)[#S:Q#Dp8:U#g;n#KT:R#Cz<9Gh;DA_>CA{<T%j#r?)=`>DBVA@7s?*>uFN]&cE?8W<Lm#j=j$c$fKo#~%sA?8oO@7|E@7pO?8aGM[&o6m$.gR#n#P&jKn#P&hR#o#~%!qiZQ%xaXd$!#Wl],#m}vn$himb$d$R#qqVa/$icd]$d}YP$A'ybki%%ewPz#`cvm#93Pjq]%&a]mh#[wc[#=n#ex`x*']qYV#W]PJ,h#gukr)(XVvDSql8a$[$go]P2)Tkc3~UY'<&]co]$*!!H(eYY[&.fx]Q#k^g^#0s&R_xY9"),
(rowData% "w5a#_%{GA:[7&V#x5S#.o8.e#]7|#?S:9a#p8-d#g;W#JT::`#z<z#Ih;X#I_>=K{<JEr?CA`>]%f#VA)=s?DBjBB9WA*>l6-j%~7y#7SJl#R&k=R#o#}>n$c$yLm#Q&WCA:SQ#B9sHB9TQ#A:WJm#Q&|Ll#R&!uTnc%Qh~W%@w%]^iZ4#qiZQ%|{ku$Oc#csVp*$m}vn$xaXd$p#Fw[me+%icd]$tutQ$E%VUl~%&ewPz#pZbo#?7_yZT&'a]mh#lo}]#Cr#iPVk+(]qYV#hTkK.p#Px|o*)XVvDdiW:i$W$PR[R2*Tkc3`}s(<&]co]$+!!J&kuff&"),
(rowData% "w5Mj#{Gc#t#[7U#S#x5e%r#o81^#]7V#T#S:2[#p82_#g;R#OT:1]#z<k#3h;Q#P#_>q#:{<j#4r?0}%`>p#9VA)Ls?M%jBn#a#WAb#Q#`@@x%rAk#(nOY$s%VCo#`#RQ#n#a#n6f$_%fR#g$^%sHb#u#TQ#c#t#rOZ$r%UQ#.6hR#f$_%!]qYV#hTkK6`%gjVT3#XVvDdiW:_$v$q}Se4$Tkc3`}s(F+TWdQ&%!!B$Rebk%&`}s(Tkc3B.qg{s%'diW:XVvD:>XlkQ&(hTkK]qYV#(Lakyo&)lo}]#a]mh#b#e%c_ls4*pZbo#ewPz#U#H]~tS)+tutQ$icd]$Q%0iouf1"),
(rowData% "w5W#W#{Gk%p#[73b#x5X#X#o80U#]74c#S:NKp8/V#g;e#1T:MLz<i#8h;d#2_>(y%{<h#7r?KV$`>t#%uFl#CcE4U$YH9EvFD;|>o#t%[Nn#u%a@LU$oOKV$`GJ_#rHQ%g$SQ#X$t%}E3V$qO4U$rO:!UQ#W$u%`No#t%!XVvDdiW:c$x$iqQx4#Tkc3`}s(F+TWdQ&$!!B.Rebk%%`}s(Tkc3@,]fxe%&diW:XVvD8<PTmr%'hTkK]qYV#&Hq~jX&(lo}]#a]mh#b#c%Vcyj4)pZbo#ewPz#p$R$ueRV3.[ix|$PVhX%Y#x$wfTu1/`T]`%Tqzj%,`#mjRz("),
(rowData% "w50_${Gl#Hz<p#*h;CQ$_>I3{<0Ir?l#3`>Z$[%VAS#Q#s?m#4jB1^#WAT#R#}C0U#kB2_#bEP#O~C/V#uFi#3cEOP#YHT$]%vFh#4l6/^$SJ0_$X<DR$TJCQ$l=c#B~>`#o%hK#`&sH7S&gR#8T&WJ6-jK$a&hR#7S&!PVhX%[ix|$^#V%ZfqX3'ewPz#pZbo#d$x#yWci1(a]mh#lo}]#;[#Xxp}()]qYV#hTkK>n%m|~o4*XVvDdiW::?qxjZ&+Tkc3`}s(D-_rt|%,!!@*{wTa%-`}s(Tkc3B(ZT^d%.diW:XVvD:>XlkQ&/hTkK]qYV#<o%kU]p4"),
(rowData% "w5Z#M{G0X#z<e#Hh;Y#N_>D]&{<d#Gr?/g#`>b#S#VAp#8s?5Q$jB/.WA-A}C7'kB0-bE+1~C0)uFQ#OcEs%r#YH/W#vFR#P#l6Y#NSJZ#MX<Z#MTJY#N~>@W%b@D<zLb#m$kD*0}Eh%T$_Na%b$vA}#,`N`%c$|Lc#l$!!!i#,inkv)'lo}]#k^g^#,u#wQql*(pZbo#oxyo#Ae%kqdR1)tutQ$sd^R$p#4kbs{**xaXd$w~pd$U$j#_xWn.+W}ek${jTv$;5im{l%,[ix|$PVhX%)3qceW$-`T]`%Tqzj%&9Txqo$.dooq%c^Xr%q$r$gh}P5/hZST&gxkT&D)oUar%"),
(rowData% "w5S#G{Gi#v%z<0W#h;T#H_>R#Q#{</X#r?u#3`>Q#R#VAg%m$s?t#4jBF_#WAt#(}CIi#kBr#Y#bE#4~C?/uF3.cE$3YH5'vF&1l6T#HSJS#GX<S#GTJT#HtAp#r$WCN%^NDw$aG0&sHS#}%qOFQ&lDi#Y#rOER&`NCv$!k^g^#lo}]#6n&mvam8'!!c#1VysV)(U|y2Tkc3D(w_Vm%)Yh^DXVvDD@{Pgt&*^SqU#]qYV#q#P%uU`X1+bnTh#a]mh#Oe#{o`}*,fYhy#ewPz#l$0av]i.-tutQ$icd]$A&crTj%.xaXd$m}vn$1'TTkx#/|{ku$qiZQ%17u}m~$"),
(rowData% "[70W#x5Z#No8R#O]7/X#S:s%q#p8Q#P#g;0*T:+4z<0.h;7(_>-D{</-r?5R$`>p#9VAb#V#s?/f#jBd#HWAD^&}CY#MkBe#Gt:h%S$W<*/fKa%c$a@D;sA@X%yLb#l$jDZ#NpOY#Mo6Y#MqOZ#NjK`%b$Q?}#+|Lc#m$#!!i#+inkv)$U|y2Tkc3D*oUar%%Yh^DXVvDq$q$}Z~v4&hTkK]qYV#&<P^~y$'lo}]#a]mh#)4qceW$(pZbo#ewPz#;8PVpq%)tutQ$sd^R$U$i#mWjk.*xaXd$w~pd$p#1ei}x*+|{ku${jTv$Af%kjrY1,Qh~W%PVhX%,t#wQql*"),
(rowData% "w5i#w%{GS#J[7(2x55(o8$4]75-S:?0p8#3g;r#Z#T:Ih#z<t#'h;F^#_>t#3{<g%l$r?Q#Q#`>u#4VA/W#s?R#R#jBT#IWA0X#l6S#|%~70%SJFR&X<N&k=p#s$gKDv$WCS#JpOT#IsHT#IqOS#JWJEQ&x:i#Z#jKCw$!PVhX%Qh~W%6q&m{_w8#qiZQ%|{ku$/8irzw$$m}vn$xaXd$3(sdVR$%icd]$tutQ$A%crTj%&ewPz#fYhy#l$/av]i.'a]mh#bnTh#Od#{o`}*(]qYV#^SqU#q#~$uU`X1)XVvDYh^DD?{Pgt&*Tkc3U|y2D'w_Vm%+!!c#0VysV)"),
(rowData% "w5i#w%{GU#J[7(2x55(o8$4]75-S:?0p8#3g;r#Z#T:Ih#z<t#'h;F^#_>t#3{<g%l$r?Q#Q#`>u#4VA/W#s?R#R#jBV#IWA0X#l6S#|%~70%SJFR&X<N&k=p#s$gKDv$rHV#IpOU#JXCU#JqOV#IWJEQ&x:i#Z#jKCw$!PVhX%Qh~W%4q&sPxy8#qiZQ%|{ku$/8irzw$$m}vn$xaXd$3(sdVR$%icd]$tutQ$A%crTj%&ewPz#fYhy#l$/av]i.'a]mh#bnTh#Od#{o`}*(]qYV#^SqU#q#~$uU`X1)XVvDYh^DD?{Pgt&*Tkc3U|y2D'w_Vm%+!!e#0]fQb)"),
(rowData% "w5r#:{G5S$[71.x5-Ao87']72-S:+3p80)g;S#Q#T:u%r#z<1^#h;T#R#_>.M{<2_#r?o#+`>-NuFD_&cEn#,YH/g#vFb#S#b9*0t:j%V$SJc%d$a@n#,]No#+`G@Y%rHD>SQ#b#m$}Eo#+_Nn#,p6P$*WJb%e$UQ#c#l$!sd^R$tutQ$W$j#mtTx.#ewPz#pZbo#=5Vpqt%$a]mh#lo}]#'3azsR$%]qYV#hTkK&;P^~y$&XVvDYh^Dq$t$Pu|Y5'Tkc3U|y2D-_rt|%(!!>2u[wU%)U|y2Tkc3c#Di~zS*.pZbo#oxyo#Ki&q_Tv5/tutQ$sd^R$p#4kbs{*"),
(rowData% "[7h#m/x5~Bi&o8|%u-]7U)^.S:v2c%p8}%t-g;v2NT:Z(f8z<W,Q*h;X-h'_>h0|/{<iHQ(r?z%^0`>i0}/VAo%^/s?{%_0jBT4`+WAn%_/uFk?{AcES4a+l6e%dF~7o*^#SJS.sGX<o'k&k=`>T0gKq8n4WCS4a+|ET4`+aGj?zAo6k?{AWJT.rGx:m,T5jKp8o4#m}vn$f^`h$hDV4}Ps^`&$icd]$br{U$S-9oPlrZ#%ewPz#^Wis#x.b*Vfphq#&a]mh#YlUb#l,h7mUeno$']qYV#UQrOP#j/VU[ih#(XVvDQf_>P:~5}Rhn[%)Tkc3|yz,m,1ZpuxQ#*!!k)P#ommxH+|yz,Tkc3e0}%gdiYm#.fx]Q#mitW#g-]KRyXRh&"),
(rowData% "w5;T&{GW#A[7%2x55'o8)4]7-5S:C!p8*3g;U$(T:!t#z<d#Q#h;a#A_>[#Y#{<_&7r?1[#`>]#Z#VAZ#Ms?2]#YHX#BvFY#Nl6P#|%~72&SJ`#y%X<F<k=x$i#gKT$S$tAY#NpOZ#MaGZ#MqOY#NWJa#x%x:Du#jKS$T$!{jTv$|{ku$r#c%wjlo4#m}vn$xaXd$9,kaXx$$icd]$tutQ$5#RipY$%ewPz#pZbo#;3}fXf%&a]mh#bnTh#U$n#RmX{.']qYV#^SqU#%r#aVV|*(XVvDYh^DR%p#PwYY1)Tkc3U|y2L#mnUW&*!!k#0oZxQ*/lo}]#k^g^##o#g[}]*"),
(rowData% "w5[#a#{Gb#j#[7'4x5;7o87(]7(3S:3+p8*/g;f#1T:c$d%z<OOh;g#2_>1Y#{<P#P#r?]#M`>2Z#uFu$_%cE[#NYH8e#vFr#+b90*t:~#o%SJq#v%a@[#N]N]#M|E]#M^N[#NaGQ#S%sHL(TQ#(}$p6w#IWJp#w%UQ#'|$!w~pd$xaXd$n$+Zsdv.#icd]$tutQ$A%crTj%$ewPz#pZbo#1-gbbY$%a]mh#lo}]#+9iSux$&]qYV#^SqU#Lt%mQ}^5'XVvDYh^D8?RnkU&(Tkc3U|y2@+]fxe%)!!m#.uvU]*.lo}]#k^g^#i#]&Vln^5/pZbo#oxyo#[#Z#gsw~*"),
(rowData% "w5;T&{GW#A[7%2x55'o8)4]7-5S:C!p8*3g;U$(T:!t#z<d#Q#h;a#A_>^#Y#{<_&7r?1[#`>_#Z#VAZ#Ms?2]#YHX#BvFY#Nl6P#|%~72&SJ`#y%X<F<k=x$i#gKT$S$`GZ#MpOY#NuAY#NqOZ#MWJa#x%x:Du#jKS$T$!{jTv$|{ku$r#c%wjlo4#m}vn$xaXd$9,kaXx$$icd]$tutQ$5#RipY$%ewPz#pZbo#;3}fXf%&a]mh#bnTh#U$n#RmX{.']qYV#^SqU#%r#aVV|*(XVvDYh^DP%p#alZT1)Tkc3U|y2N#Zy}`&*!!k#0oZxQ*/lo}]#k^g^##o#g[}]*")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo64
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo80
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% ")-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6l$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#")
private noncomputable def path1 := certify_kernel% (routeData% "..TiSRY)TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$e&!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<")
private noncomputable def path2 := certify_kernel% (routeData% "--~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2")
private noncomputable def path3 := certify_kernel% (routeData% "-0mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.h#PBPBPBPBPBPBPB/x9")
private noncomputable def path4 := certify_kernel% (routeData% "(-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3Z$!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#")
private noncomputable def path5 := certify_kernel% (routeData% "'.eiSRY)fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8x#Y[`xT$k[`xT$|[`xT$wZ`xT$!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,}(e#g#-z#V-V-")
private noncomputable def path6 := certify_kernel% (routeData% ")-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&_xxTf6l$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#")
private noncomputable def path7 := certify_kernel% (routeData% ",-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$_xxTf6q%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#")
private noncomputable def path8 := certify_kernel% (routeData% "$-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#")
private noncomputable def path9 := certify_kernel% (routeData% "*-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6}$!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#")
private noncomputable def path10 := certify_kernel% (routeData% "$-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf6D!#d#$%d#&d#'d#(d#)d#*d#+d#R;,U;i#l#o#r#u#x#")
private noncomputable def path11 := certify_kernel% (routeData% "*-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$|wxTf6}$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#")
private noncomputable def path12 := certify_kernel% (routeData% ",4TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$Y[`xT$k[`xT$|[`xT$wZ`xT$a%q%!#$%d#f#h#&'d#(d#)d#*+,q2e#g#-j#V-V-mCcCcC./0d#f#1i#s+23")
def fs : List Pattern := [[[0,1,14],[4,5,15],[8,9,10],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[10,11,17],[7,9,17],[14,3,15]],
[[0,1,14],[4,5,15],[7,8,9],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[6,7,8],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[5,6,7],[12,13,0],[14,3,15]],
[[2,3,14],[3,4,5],[11,12,18],[12,13,0],[0,14,18]],
[[2,3,14],[7,8,17],[12,13,20],[0,14,20],[18,11,17]],
[[1,2,14],[4,5,16],[10,12,20],[0,14,20],[14,15,16]],
[[0,1,14],[5,6,15],[6,7,16],[8,9,16],[14,4,15]],
[[2,3,14],[12,13,0],[9,11,18],[0,14,19],[18,12,19]],
[[2,3,15],[12,13,0],[7,9,17],[6,17,16],[4,16,15]],
[[4,5,16],[12,13,0],[9,11,18],[8,18,17],[6,17,16]],
[[1,2,14],[12,13,0],[8,10,18],[18,12,19],[0,14,19]],
[[2,3,15],[11,12,13],[7,9,17],[6,17,16],[4,16,15]],
[[0,1,14],[11,12,13],[5,7,16],[4,16,15],[2,15,14]],
[[0,1,14],[2,3,14],[6,7,16],[8,9,16],[14,15,16]]]
private noncomputable def ts : List Trace := [path0,
path1,
DiskCover.Shared.path35,
DiskCover.Shared.path58,
path2,
path3,
DiskCover.Shared.path61,
path4,
path5,
path6,
path7,
path8,
path9,
path10,
path11,
path12]
private noncomputable def db : List (List Row) := [(rowData% "[7Y*},x5p@v.o8b+V*]7&Y0S:W2n'p8c+U*g;~0p)T:s2Y2z<p&Q.h;e.L_>n&h2{<]F_0r?e%n.`>o&i2VAs2t*s?d%o.bEm4s(~Cr2u*uF]+gLcEl4r(l6e7n?~7V*]%SJj?c<X<k$u(k=jA[$gKP?h&tAr2u*jDs2t*aG[+fLo6]+gLWJk?b<x:;y7jK~>i&#icd]$br{U$zHx#wRPV`&$ewPz#^Wis#^+S(u^WwZ#%a]mh#YlUb#t(t/VSchq#&]qYV#UQrOs#z9mPRjo$'XVvDQf_>s)U-m{}]h#(Tkc3|yz,mAY$}gypW%)!!T*y%ZqziK*|yz,Tkc3_/y%Pw{}g#-fx]Q#mitW#y#i1_`avq#.jdpc#qTXj#`+sEkbZ]y%"),
(rowData% "w5s%q#{GQ#P#[70*x5+4o80.]77(S:-Dp8/-g;5R$T:p#9z<b#V#h;/f#_>d#H{<D^&r?Y#M`>e#GuF0W#cEZ#NYHR#OvF/X#l6h%S$~7*/SJa%c$X<D;k=@X%gKb#l$|EY#M^NZ#Nc@Z#N_NY#MWJ`%b$x:}#+jKc#m$!c^Xr%dooq%q$q$}Z~v4#Tqzj%`T]`%&<P^~y$$PVhX%[ix|$)4qceW$%{jTv$W}ek$;8PVpq%&w~pd$xaXd$U$i#mWjk.'sd^R$tutQ$p#1ei}x*(oxyo#pZbo#Af%kjrY1)k^g^#lo}]#,t#wQql*.!!i#+inkv)/U|y2Tkc3D*oUar%"),
(rowData% "[7Y*},x5p@v.o8b+V*]7&Y0S:W2n'p8c+U*g;~0p)T:s2Y2z<p&S.h;e.L_>l&h2{<]Fa0r?}*b0`>m&i2}Cu2[%kB|*c0bE{4y(~Ct2]%uF]+gLcEz4x(l6e7n?~7V*]%SJj?c<X<k$u(k=jA[$gKP?h&b@|*c0WC}*b0aG[+fLo6]+gLWJk?b<x:;y7jK~>i&#icd]$br{U$zHx#wRPV`&$ewPz#^Wis#^+S(u^WwZ#%a]mh#YlUb#t(t/VSchq#&]qYV#UQrOs#z9mPRjo$'XVvDQf_>s)W-VY}fh#(Tkc3|yz,oAW$s{htW%)!!k/V$oPcph#,b^y?i}aFw)V-gRPSh#-fx]Q#mitW#V$V,qY`TU#.jdpc#qTXj#n+mE_]wly%"),
(rowData% "[7%a#x5[%>o81X#]7EW#S:n#4p82W#g;p#*T::[$z<Q#Ch;T#=_>Q#n#{<w%EjB2`#WAR#o#}CX#U#kB1a#bE{#5~CW#V#uFT%R%cEz#6l6*n%~7J)SJQ#w%X<>6k=t$i#gKX$|#~>R#o#tAQ#n#aGS%Q%o6T%R%WJR#v%x:V#y#jKW$}##}ubp$vUzi$`%}#Zfev5$yZ~^$rjgW$U#!ewut'%uok{#n~Su#^#E{dat)&qTXj#jdpc#W#S$euoZ.'mitW#fx]Q#$`#XPyy((i}aFb^y?u$d$eX~i3+!!c#0VysV),|yz,Tkc3H,qb]Z&-Qf_>XVvDDBe^f}&.UQrO]qYV#X#g%e}fq3"),
(rowData% "[7V#@x5Q#}$o8JJ]7`#!S:1k#p8IIg;?P$T:U$~#z<p$6h;(z#VA^$;s?w$b$jBf#d#WA_$<}C9z#kBg#e#bE>W$~C:{#uFV&^#cE=X$l6S%n#~7,?SJy$_$X<:%k='}#gK3x#l=w$b$b@v$c$aGU&_#o6V&^#WJx$^$x:g$6jK4y##V|Xe%~[q^%&m%ylme4$RbuR%zp^{$7JeR]S'%}ubp$vUzi$Y#BsiZW)&yZ~^$rjgW$t$!Rw]Z0'uok{#n~Su#j$f#RdfU1*]qYV#UQrO:|$waYU1+XVvDQf_>HIywa}',Tkc3|yz,N7ZSke'-!!V#-a`Uv'.|yz,Tkc3i%Jyp`x3"),
(rowData% "w5$![7e#2x5b#q$o8Fk#]7d#1S:S$s$p8f#?_>j#q#{<S#Y&r?|#<`>k#p#VAx#5s?}#;jB^#[#WAy#6}C5n#kB_#]#bE{$W%~C6o#uFy#EcE6w#b9BKt:X%g#SJx%;u:S#Y&k=T#Z&|E`%a#pOa%`#aGx#Fo6y#Ep69z#WJy%<rO`%a#!Zhlv%`T]`%$!Wl],#V|Xe%~[q^%$R%a}vi1$RbuR%zp^{$?Z#oeZR)%}ubp$vUzi$j%T$TqTU7(ewPz#^Wis#n$h$VQYS4)a]mh#YlUb#3U#ytj~'*]qYV#UQrO&OXmpU'+XVvDQf_><GRPZU',Tkc3|yz,J3mv}x&-!!a%h#PdSY3.|yz,Tkc3_$R#Ve_{."),
(rowData% "w5[#a#{Gb#j#[7'4x5;7o87(]7(3S:3+p8*/g;f#1T:c$d%z<OMh;g#2_>1Y#{<P#Nr?Z#K`>2Z#uFu$_%cEY#LYH8e#vFr#+b90*t:~#o%SJq#v%a@Y#L]NZ#K`GQ#S%rHL(fR#(}$o6w#IVJp#w%gR#'|$~EZ#K`NY#L!w~pd$xaXd$n$+Zsdv.#icd]$tutQ$A%crTj%$ewPz#pZbo#1-gbbY$%a]mh#lo}]#+9iSux$&]qYV#^SqU#Lt%mQ}^5'XVvDYh^D8=ial{%(Tkc3U|y2@-T]Sk%)!!k#0oZxQ*.lo}]#k^g^#k#Z&}bWQ5/pZbo#oxyo#[#Z#gsw~*"),
(rowData% "[7tv$e>x5Wp&Q[(o8nh#n9]7eDv_#S:^n$`Op8{S%U]$g;lMnU%T:_n$aOz<}<Ys#h;wq#]I_>q:~}#{<ok&e_&r?om#rk#`>p:P~#VAZd$[=s?nm#sk#jB_o$PGWAYd$]=}CjDcd+kB^o$~F~7aS$cBb9[k#ut$SJS9Wg%X<YEc]$k=lW'Yk$yLw{'w/jDkDbd+fR#jDcd+o6Xp&R[(VJrd'aX%gR#kDbd+WJw{'w/|Lv{'v/#ewPz#pZbo#|g)lm']T`ahQ#$a]mh#lo}]#YEfw#Xj`{S,%]qYV#hTkKm6f[%kkuxm2&XVvDdiW:qp#^V$u}[Uv/'Tkc3`}s(u^$|JV^o~g.(!!aU'e`$Pjg|]<)`}s(Tkc3}S#]4][crw'*diW:XVvDkFgOyjccd(+hTkK]qYV#T-]c#yv~hV),lo}]#a]mh#xc%cm*u^jQwP#"),
(rowData% "w5[%x${G]$Y#z<Bx#h;T%y#_>q%({<1y#r?&#`>!*VA&$s?%&jB$(WA%!}C_#Z$kBz%8bE!k$~C^#Y$uF^#Z$cE!j$YH[$Z#vF_#Y$l6]%y$SJ[%x$k=1!}>*OgK*P#~>x%Bb@!#zLy%?uA!#XCy%={Lx%@WJ]%y$[<S%x#jK)O!k^g^#lo}]#OS&]aXm7'!!u%!__vd5(U|y2Tkc3a%P$uV]Q6)diW:XVvD&(yh|E*hTkK]qYV#!(Xke?+lo}]#a]mh##(e}kA,pZbo#oxyo#l$q$Pt`]5-tutQ$sd^R$^#2Pw|{(.xaXd$w~pd$^#1Pw|{(/|{ku${jTv$MOcY|T)"),
(rowData% "[71T#x5Q%[#o8S#<]72S#S:O-p88Cg;p$?T:T%Q%z<v#t#h;q$@_>=Y${<w#u#r?>Y$`>>Z$VAw#r#s?=Z$jBs%FWAv#s#uF:o%cEp$0b9>*t:S$_%SJg#f%_GQ#U%m6R#V%WCr%E|Eq$/pOR#T#o6P$x#VJf#g%TQ#9l#rOQ#S#bG:9UQ#:m##icd]$br{U$b%)yrWa3$ewPz#^Wis#C9uuxl&%a]mh#YlUb#9OPpjs'&]qYV#UQrO4p%_[l{4'XVvDQf_>JU#qq[[)(Tkc3|yz,Z#5_fPi()!!Z#!mho[(*|yz,Tkc3Z#8V]Zn(+Qf_>XVvD{#i$V~`T2.jdpc#qTXj#W$}%Z^RS9"),
(rowData% "[7w#V$x5|$'o8Ao%]7v#U$S:=V#p8AU#g;U$>T:.r#z<h#2h;Bv#_>f#^#{<i#1r?;~#`>T$5}C:z#kBV%R%bEk#h#~C9{#uF}$(cEj#i#b9c#h$t:2>fKr#{#_G|$'m6}$(b@<P$WCU%Q%^Nk$R#P?=s#_Nj$Q#{LX%A[<e#Z#|LW%BjKs#z##RbuR%zp^{$U#P$wrrr-$}ubp$vUzi$h$i#mmsQ1%yZ~^$rjgW$^#!wypo(&uok{#n~Su#x#U#ocSW-'qTXj#jdpc#Gf#k[Ro*(mitW#fx]Q#$n#TYle*)i}aFb^y?i#d$]VSp0,!!o%V#{i~s4-|yz,Tkc3R#4Rsbn'.Qf_>XVvDc#o#usxy,"),
(rowData% "[79|#x5o$c#o8>W$]7:}#S:}#z#p8=X$g;m%6T:|#{#z<X#:h;Q#F_>FR${<r#'r?8g#`>x#;VAW#k#s?7f#jBz#BWA=Q$uFn$b#cEu$^%W<j$Y#j=<3xLP$m#_Go$c#m6n$b#WC{#A|Et$_%pOJl$uAu#8qOIm$_NKS%Q?T#f#`NLT%|L~#l##Tkc3|yz,V$;kqjz,$!!V#+a`Uv'%|yz,Tkc3a#.w|qn(&Qf_>XVvDo#a$Vhho0'UQrO]qYV#(_#mf_p((YlUb#a]mh#M{#wUo{,)^Wis#ewPz#b#Li~[h**br{U$icd]$n#&ozve*+f^`h$m}vn$h$`#X_yl0.~[q^%V|Xe%(p&wq^P:"),
(rowData% "[74R$x5Y%9o8=a#]7?d#S:d#k#p8!r$g;x#<T:e#j#z<t#5h;y#;_>Y#W#{<u#6r?5j#`>Z#X#VAa%r$s?6k#bEH+~C)]#uFLu$cEG,~7.=b9>c#SJIE_Gv$Km6w$LtA`%s$jD*[#pOX%f#qOW%g#aG{#x#TQ#]#4p643WJJFUQ#[#3#m}vn$f^`h$v$i#s^}b2$icd]$br{U$[#%T[ge(%ewPz#^Wis#d#W#XTy_+&a]mh#YlUb#5OuZxi'']qYV#UQrO&OXmpU'(XVvDQf_><Ccnhr&)Tkc3|yz,F3adPf&*!!u%W#__vd5-b^y?i}aF@R#cg_^(.fx]Q#mitW#&P%_Yf`1"),
(rowData% "w5h#f#{Gy$'[77r#x5i#g#o8V$~$]78s#S:R#Cp8(_#g;X$2T:Me#z<i#0h;b#a#_>Fw#{<h#/r?1R$`>Q$7}Ct#V$kBh#S&bEx$(~Cu#U$b9[$q#t:%AfKa$O{Ey$'qHx$(b@2Q$WCi#T&^Nx#Q$P?]#`#_Ny#R${LU%A[<Ep#|LV%BjK`$P#!XVvDQf_>a#l#m[zk,#Tkc3|yz,R#-k`s^'$!!m$[#ubdc/%|yz,Tkc3X#<e[wn(&Qf_>XVvDZ#u#T_ZQ-'UQrO]qYV#(o#}{ff*(YlUb#a]mh#Ci#qrhn*)^Wis#ewPz#b$k#u[~l0,vUzi$}ubp$^%|#eSrm5-zp^{$RbuR%S#~#icsm-"),
(rowData% "w5Ao%{Gl$p#[7=V#x5AU#o8U$>]7.r#S:h#2p8Bv#g;f#^#T:i#1z<;~#h;T$5VA<Q$s?V%R%jBm#j#WA;R$}C_$;kBl#k#bEm$q#~C^$<l6c#h$~72>SJr#{#{El$p#qHm$q#l=<P$b@U%Q%zLk$R#Z<=s#{Lj$Q#iKX%Af9e#Z#jKW%BWJs#z#!}ubp$vUzi$^%}#eSrm5#yZ~^$rjgW$^#!wypo($uok{#n~Su#x#U#ocSW-%qTXj#jdpc#Gf#k[Ro*&mitW#fx]Q#$n#TYle*'i}aFb^y?i#d$]VSp0*!!q%P#RV]~4+|yz,Tkc3R#8q`vx',Qf_>XVvDBP#i}aZ(-UQrO]qYV#0]$}^Yk-"),
(rowData% "w5Oo%[7%*x5%!o8/6]71'S:)&p8))g;=>T:l#z#z<G*h;>=_>E[${<H)r?%+`>,'VA$3s?<#jB,+WA0&kB_%R#l6T#n%~76#SJh#q%c98-u:u#w#TJ[$j#~><c$b@7.zL%n$uA10XCh%G{Ly%:WJu%U$|Lt%V$!_rt`%[ix|$Oo%iPZn4#PVhX%W}ek$)*TQfS#${jTv$ScRY$?0cSY]%%w~pd$~vnv#1%mQkl#&sd^R$pZbo#Y$^#akVr.'oxyo#lo}]#+5qzVb$(k^g^#hTkK$d$mvqP.)]qYV#diW:(1o[Vq#*XVvD`}s(>5a}lf%+Tkc3!:'uWyn$,!!_%R#yvu}2")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo80
