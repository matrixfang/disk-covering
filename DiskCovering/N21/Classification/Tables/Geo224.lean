import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo224
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% ",4TiSRY)TZ`xT$|jSRY)|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$q%^e}ns8_]`xT$p]`xT$R^`xT$!#$%d#f#h#&'()a*e#g#*j#V-V-];R;+,-w=e#g#.j#V-V-XI/0kG12d#3d#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "-1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$_xxTf6k[`xT$|[`xT$_]`xT$Y[`xT$r%S&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+,-d#f#.i#s+/0Y>") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "*0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.j#V-V-cFXFXFXF/aBv#y#") (by decide +kernel)
def fs : List Pattern := [[[5,6,15],[6,7,16],[8,9,16],[12,13,0],[0,14,19],[3,15,19]],
[[7,8,16],[10,11,18],[0,14,19],[14,3,15],[5,16,15],[18,13,19]],
[[0,1,14],[10,11,12],[14,3,15],[10,20,17],[7,17,16],[5,16,15]],
[[8,9,10],[12,13,19],[0,14,19],[14,3,15],[8,20,16],[5,16,15]],
[[0,1,14],[12,13,0],[14,3,15],[17,10,20],[7,20,16],[5,16,15]],
[[3,4,15],[9,10,18],[11,12,18],[12,13,0],[15,6,16],[17,18,16]],
[[0,1,14],[2,3,14],[3,4,15],[8,9,10],[10,11,17],[15,16,17]],
[[0,1,14],[2,3,14],[8,9,17],[9,10,11],[6,17,16],[14,15,16]],
[[0,1,14],[2,3,14],[4,5,15],[8,9,10],[12,19,20],[14,15,20]],
[[0,1,14],[2,3,14],[8,9,10],[12,13,19],[5,16,20],[19,14,20]],
[[0,1,14],[2,3,14],[3,4,15],[9,10,18],[11,12,13],[18,19,15]],
[[0,1,14],[2,3,14],[4,5,15],[11,12,13],[11,19,20],[14,15,20]],
[[0,1,14],[3,4,15],[8,9,17],[11,12,13],[14,3,15],[15,16,17]],
[[0,1,14],[2,3,14],[4,5,15],[12,13,0],[9,18,20],[14,15,20]],
[[0,1,14],[2,3,14],[5,6,16],[12,13,0],[11,19,20],[14,16,20]],
[[2,3,15],[3,4,15],[9,10,19],[10,11,19],[11,12,13],[20,15,19]]]
def ts : List Trace := [DiskCover.Shared.path22,
path0,
DiskCover.Shared.path23,
DiskCover.Shared.path24,
path1,
DiskCover.Shared.path25,
DiskCover.Shared.path24,
DiskCover.Shared.path26,
path2,
path2,
DiskCover.Shared.path4,
DiskCover.Shared.path6,
DiskCover.Shared.path4,
DiskCover.Shared.path10,
DiskCover.Shared.path9,
DiskCover.Shared.path11]
def db : List (List Row) := [(rowData% "[7FBx5h$X%o80R#]7EAS:z#Z#p8/Q#g;9FT:d#p#z<Q#&h;:E_>AY#{<>Cr?A1`>Z#v$VA3=s?F(jB(9WA62}C4f#kBu#P$bEa#^#~C3g#uFs%P#cE`#_#j=6@|>j$R%fKV$p%}>R$P#a@%,yL|#Y#tA#.WCz#f#zL}#Z#aGr%Oo6s%P#p6Y#W&UQ#Z#X&y:a%8kKU$q%VQ#Y#W&#PVhX%zp^{$r#y%qXec7${jTv$vUzi$72c~R~$%w~pd$rjgW$Y$*qriY-&sd^R$n~Su#|#KP[iy,'oxyo#jdpc#9AXQt`&(k^g^#fx]Q#%|#yTYx+)]qYV#W]PJ:W%eijZ2*XVvDSql847Ry]U%+Tkc3~UY'<)ZY||$,!!X$:ggpW--~UY'Tkc3N*q]mp&.Sql8XVvDc$_$oW[_2"),
(rowData% "w5]~#{w*{Gfj%Z]%[7.2x5I:o8&:]7-1S:v$Dp8%9g;fY#km#T:^P(Qg&z<`_'Uo%h;gY#jm#_>Y+R#{<e$b:r?~(n)`>Z+Q#VA%n(s?y()jBbKz^%WAep*Q'}CyZ&`R%kBcK{^%YH$$`@(w)rA`p*q-xLZp*h5iDxZ&aR%oOyZ&`R%n6b}#dx*UJwn$aS+SQ#dAz+VJvn$`S+w:VS(_f&iK^d%Rm&n={['iX&|LYp*i5jK_d%Qm&sOxZ&aR%uHej%[]%VQ#eA{+!_rt`%Qh~W%Yk#VU.exY`^a##PVhX%|{ku$=JwwSS'${jTv$xaXd$)*{dZT#%w~pd$tutQ$z$,XjtT0&sd^R$fYhy#tY)fx$Ppq]kI'oxyo#bnTh#xT&p]'sxgiTD(a]mh#^SqU#t(`9XXwXm$)]qYV#Yh^DZ$p*etjaN*XVvDU|y2u(v(TyzjQ#+Tkc3v`m+Ru)|c%mvs|`M,!!]V'k-s{Znb</Yh^D]qYV#$${[P,"),
(rowData% "w5u%U${G4g#[7&#x5$&o8(#]7#(S:02p8'$g;]#>T:f#k$z<%i$h;[#=_>.o#{<[$?r?W$e#`>-n#VAIHs?E~#jBU#.WAJG}CAY%kBV#-YH3f#vF_%Nl6v%R$~7#%SJy%|#iD_%N_G^%MUJx%}#v:X#z$hKq$NkDl$]$_Nm$[$d@}$<`Nl$]$|L1v$o=a$x#}L2w$kKp$M!!!X&?gm]e7#!Tkc3($atv@$^rf.XVvD&&_Sr<%b^y?]qYV#*4cYb~#&fx]Q#k^g^#+X%VRrQ2'jdpc#oxyo#`#{#miYt-(n~Su#sd^R$~#P#aV][-)rjgW$w~pd$d$+_ic`.*vUzi${jTv$n#W#T]eZ,+zp^{$PVhX%-;yoWV%,~[q^%Tqzj%6f%g}Uo3/hZST&mo]a&{$9qRq[0"),
(rowData% "w5T%Y#{G4D[7$%x5((o8&#]7#&S:,0p8%$g;X#8T:b#R%z<%a$h;W#7_>,P#{<t#-r?/N`>+OVAv$Is?0MbEx#;~C_$Q$uFEz#cEy#<YH!;vFD0rA_$Q$hD^$R$_G$m#qH3)RQ#2d#n6Y%T#UJk%h$SQ#1e#VJj%i$w:X#`%iKc$HvA:{$|L9z$o=y#S$}L:{$kKb$G!!!g%7cXzx3#!Tkc3*$]rmJ$^rf.XVvD$$oia/%b^y?]qYV#(2e|at#&fx]Q#k^g^#+i%g[]v3'jdpc#oxyo#[#y#kjjb-(n~Su#sd^R$j#DoXnr*)rjgW$w~pd$9#Rffn$*vUzi${jTv$h$v#{d{p1-`T]`%eifl%6l$e[k`/.dooq%iTy}%T#`#ixzq*/hZST&mo]a&D-_rt|%"),
(rowData% "[7m,o(x5|(_;o8k*R*]7r._#S:^(m4p8j*Q*g;f$q1T:^6p/z<v7e(h;g$p1_>d.y'{<Ij;r?f0r<`>e.x'VAE/s?u#x$jB5;WAF0}C:GkB6<bEy%b0~CTHy6uFgBf+cEx%c0l6h;v1~7V$|)SJc9u9_GfBg+m6gBf+UJb9t9v:m<z&hKY%q>kDlHQ6gR#mHR6d@q.m?hR#lHQ6|L{;j+o=q8V5}Lz;k+kKZ%p>#Tqzj%~[q^%o%}Aqob`i%$PVhX%zp^{$W&a+iynoU#%{jTv$vUzi$x0k,ua}QP$&w~pd$rjgW$t8P$XXSeh$'sd^R$n~Su#`5[+]yQ[a$(oxyo#jdpc#^/p5eZe}l$)k^g^#fx]Q#Q$lBP^zyk%*]qYV#b^y?P#W%wSUR2+XVvD^rf.2-agtQ$,Tkc3!N-w}P{&-!!}Kg(wVUip&.~UY'Tkc3m>{&ZZ[eQ%"),
(rowData% "[7U#U#x5u$Ao81^#]7V#V#S:P%p#p82_#g;(#T:$&z<*%h;#*_>08{<)&r?a#<`>l#o%VALZ#s?`#;jBKV$WAKY#}C9:kB7=bEY#2~C%^#uFv#x#cE6W#t:Q%m#W<%'fKV%f#VCc#h#iD>FoO~#D|EFH`GMk$pO*b%aGu$Ao6t$BjKU%g#Q?_#U&|Lw#o$sOw#o$}Lv#n$#XVvDSql8o#v#wZq_.$Tkc3~UY'F)]aY{%%!!a%3PdSY3&!Tkc3*$]rmJ'^rf.XVvD(&P[{B(b^y?]qYV#(<wQkq$)fx]Q#k^g^#-Z&TrS`7*jdpc#oxyo#5@mku|%+n~Su#sd^R$v#LuS^],,rjgW$w~pd$O%m|QS'-vUzi${jTv$^#MgflV*.zp^{$PVhX%b#Q%}gjx2"),
(rowData% "w5wt#Ql#{G{6wo#[7_+x(x5a%a,o8}4l$]7`)y.S:PLqk#p8d1o*g;o`#m{%T:vs#ww$z<eR$ec$h;W|&Xy#_>}9RV%{<dR$dc$r?`X#V~$`>|9QV%VAWW&kIs?aX#U~$bE`g#Qw$~Cck$dy%uFUc#ba#cEwi'r]%YHz6vo#vFVc#ca#l6Wx#qa#~7|#~'SJVz#pZ#c9h%Q(u:o}#nT#TJUz#qZ#v:vU#x_%Y<il%tu'hKpf$oU+uAXW&jIkDWW&kIlDuk#yP%~EfR&uT(`Nqf$nU+kKqf$nU+aNpf$oU+!!!sZ$u%Xprsf-#!Tkc3o.g%{mn~c#$^rf.XVvDm-],RYe}m#%b^y?]qYV#k<at#XixXP+&fx]Q#k^g^#W5et(Xtj}ZD'jdpc#oxyo#ry$m]&kmecQ<(n~Su#sd^R$fi#mC}yiUk*)rjgW$w~pd$^q#z(uU{rm**vUzi${jTv$v}$jU$RqP[e4-`T]`%eifl%RT#fq(k}ce^D.dooq%iTy}%qV&Un&mbXjVA/hZST&mo]a&ZMd0RRf{}&"),
(rowData% "w5w%r#{G0T#[7,%x5(,o88!]7!4S:.*p8',g;Z#:T:b#w#z<HV#h;Y#9_>t#a${<GU#r?-P#`>~#Y#VAO:s?.OjBd#W#WA8KuFMKcEa$;YH/S#vFNLl6|%i#~7+/SJX&Y#c91+u:V#~#TJEZ$tA:4WCKs#^N4U$XCa$;}E`$<Q?u%U#`N3V$|Lb%OXJb%O}Lc%P#!!!V&?aQPZ7#!Tkc32(PrXu#$^rf.XVvD84y~o|$%b^y?]qYV#(4abn~#&fx]Q#k^g^#)a$]y_x-'jdpc#oxyo#3>Z[]n%(n~Su#sd^R$l$Z#a~ah0)rjgW$w~pd$[$+{fhe-*vUzi${jTv$C7RZfc&+zp^{$PVhX%MS$ad|j-.dooq%iTy}%c#f#qo{T,/hZST&mo]a&@)eon`%"),
(rowData% "w5M}#{GIC[7%*x5)%o81,]7'/S:+#p8$+g;n#KT:8S$z<7Gh;DA_>A?{<}$h#r?+C`>B@VA8Es?,DbEL)~C7FuFg#_%cEK*YHJDvFn#R#l6V#x#~7,(SJ`#s#c90!u:-V$TJ#U$Y<Lm#l=f$a$hKk#|%uA7FkD8EbG*`&hR#)a&XJc#4kKj#}%iR#*`&!{jTv$vUzi$v#Z#y}^P-#m}vn$rjgW$-&az^^#$icd]$n~Su#7%_Pa[$%ewPz#jdpc#)-VZ|c#&a]mh#[wc[#W#~$amt[2']qYV#W]PJ.h#_Uyt)(XVvDSql8]$W$Vo`c1)Tkc3~UY'8%aVv`$*!!B#Rebk%-diW:i}aF6>q_vs%.hTkKmitW#<g%ewxl3/lo}]#qTXj#Eu#Vbkv+"),
(rowData% "w5CR${Gx#%[7'*x5+'o8-*]7'/S:)!p8!+g;S#(T:0W$z<Et#h;T#'_>=;{<P%|#r?)?`>><VA:Is?*@bER#+~C9JuFo#y$cEQ#,YH,NvFI6l6Nz#~7.(SJY#u#c9.$u:'X$TJ'Y$tA9JjD:IaGE^%sHo#ITQ#IX&n=Y$s%hR#Z$r%VQ#JW&XJa#6iR#Y$s%!{jTv$vUzi$l$}#{Xhb2#m}vn$rjgW$1$]X[m#$icd]$n~Su#3'yns}#%ewPz#jdpc#)+oqX_#&a]mh#[wc[#EQ$i}iQ-']qYV#W]PJ0z#ctht+(XVvDSql8c$h$_iW^3)Tkc3~UY'6%sz|V$*!!B+Rebk%-diW:i}aF:@TStX&.hTkKmitW#>T%R_zk1/lo}]#qTXj#?c#R[dr)"),
(rowData% "w5BA{G8F[7&%x5$(o8,!]7%*S:>V#p8)&g;<m#T:CX#z<HP#h;~#D_>,_#{<GOr?9]#`>+^#VAU#Hs?:[#jB~#W#WAV#G}C9EkBBEbE7E~Cm$h#l6C<~7!%SJD7c9#%u:F3TJC8v:?z#Y<e#`$hKE]&XC_#}#kDS$_$qOF[&~E8FtH7EsOE]&kKF[&!!!X#&g{bQ(#!Tkc3($atv@$^rf.XVvD(*ihzM%b^y?]qYV#6Z#Rc{X(&fx]Q#k^g^#)u$ey[S0'jdpc#oxyo#W#s#wQYl,(n~Su#sd^R$=0{pdd%)rjgW$w~pd$C#i^{q%*vUzi${jTv$=5Xgot%+zp^{$PVhX%I~#RTh~,,~[q^%Tqzj%*j#_|g|)-SwTp%X]_|%V$^$X_Uf1"),
(rowData% "w5s#N{G-N[7(&x5%(o8(.]7-(S:!,p8)!g;Gg#T:z#1z<?6h;==_>?B{<b#f$r?E,`>@AVAC)s?F+jB55WAD*}C'9kB66bEX&Y#~C(:l6n#S#~7(+SJi#_#c9$-u:{#(TJ|#(Y<e#Il=R$R$hKf%W#}E-NsH.M~Ez%.hR#{%-XJ6d#kKg%X#iR#z%.!X]_|%SwTp%g#{#q}}W.#yoQu%~[q^%$,cQPR#$uTnc%zp^{$'4}Vv|#%qiZQ%vUzi$),V]x]#&m}vn$himb$r$V#w]^|0'icd]$d}YP$[#)Pkdd((ewPz#`cvm#Q$t#euzi/)a]mh#[wc[#'7yrXe$*]qYV#W]PJ$3iRe}#+XVvDSql80-q[u{#,Tkc3~UY'0%{Yck#-!!_&AybTU8"),
(rowData% "w5a$d#{GBT#[7*%x5&(o8,%]7%.S::Jp8+&g;P#e#T:[#q$z<LR#h;x#4_>,a#{<KQ#r?9_#`>+`#VAS$*s?:^#jBI3WA.O}C^#-kBu#Q%bEAS#~C_#.l6d$_#~7%)SJi$U#u:+1X<Jv#gK?X$tAw#HWCKe%^NK[&}EBT#sHAS#WJh$V#x:NY%jKk#T$kKK[&aNL]&!!!R%1T^Wn1#!Tkc3.$gX`]#$^rf.XVvD(*ihzM%b^y?]qYV#0NqYyw&&fx]Q#k^g^#-V&]{py6'jdpc#oxyo#Me#Pp|p*(n~Su#sd^R$A0eYVv%)rjgW$w~pd$C#i^{q%*vUzi${jTv$j#U#Rfur++zp^{$PVhX%=b#TfWo),~[q^%Tqzj%8^%VPcs2-SwTp%X]_|%>GqSuW'"),
(rowData% "[7'T#x5p#Bo8AP#]7Q#;S:=.p819g;U#(T:=Q$z</%h;*9_>-#{<@Or?''`>.$VA#'s?((jB{$EWA$(}C<IkBc#c#bEN7~C;JuFe#NcEM8l6.n#~7X#9SJd#X$c9R#7u:Z#u#TJ[$^#Y<N4l=1T#hK=f#aGd#Mo6e#NYC^&=hR#_&>XJq%IkK>g#iR#^&=#qiZQ%vUzi$v#u#cs}`.$m}vn$rjgW$r#6wUso*%icd]$n~Su#M-y}vs&&ewPz#jdpc#r#z#RRcf.'a]mh#fx]Q#'=og`P%(]qYV#b^y?4Q#awT_')XVvD^rf.(%P[{B*Tkc3!&!Zfq3+!!}$?wTmX1,!Tkc3}#:_~{P,-^rf.XVvD44PwZm$.b^y?]qYV#8e#qbP_)"),
(rowData% "[7H<x5-m#o8<R#]7O8S:#Fp8A!g;$a#T:U$Gz<r#Hh;#`#_>9!{<-Gr?)$`>7U%VA)#s?*#jB%%WA*$}C#'kB&&bER%Y#~C$(uFi#EcEX#g#l6[#G~7*Q#SJT#y#c9(Q#u:X$$TJ^$P#l=P$!~>P#V%zL~$U%aGh#Fo6i#E~EY&-hR#Z&.XJZ#x$}LP%V%iR#Y&-#yoQu%~[q^%<X$kynv,$uTnc%zp^{$5i#gckm)%qiZQ%vUzi$CFaiUV'&m}vn$rjgW$S$:cjgc,'icd]$n~Su#t#9gkt}*(ewPz#jdpc#EGosfg')a]mh#fx]Q#?S%obcZ1*]qYV#b^y?!%c^]2+XVvD^rf.&#ur|4,Tkc3!$#Tl],-!!T%S#Zydx1.!Tkc3q$B}T^s/"),
(rowData% "w5o+{'{GQ/k([7V'a,x5n+z'o8z/R1]7U'`,S:h*]%p8t'h)g;W'(T:x%x+z<v#<h;[$Y5_>h#3{<w#;r?KI`>i#4VA+Cs?LJjBq5n*WA,D}C_,h#kB{%a'bEg1i%~CX%{.b9q5h)t:]'w(fK|:Bu:V)+X<e)T5gKj0x4WCl9_%jD`)Q,SQ#}@s(kDU(`#}Ed$S,TQ#k*e-~EQ/k(tHR/j(kKiIX4VQ#hIW4!uTnc%zp^{$b%g.ieyja##qiZQ%vUzi$h&e&Xmhn@$m}vn$rjgW$Q5q&y^_{R$%icd]$n~Su#^0[&_QmZk#&ewPz#jdpc#Q+r+ykw_c#'a]mh#fx]Q#S&n4oz^cP$(]qYV#b^y?0MqYyw&)XVvD^rf.>7yZlo%*Tkc3!B(]^Ps$+!!{5z)qUa^Z$,!Tkc3Z0w%}xmzk#-^rf.XVvDo4e2y[x^m$")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo224
