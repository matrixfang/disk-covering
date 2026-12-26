import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo288
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "&1TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#h#!#$d#%d#&d#'d#(d#)d#*+,d#f#-i#s+./0REr#u#x#{#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ".1TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$T&e&f&!#$%&'d#f#h#j#l#()d#*+,V-e#g#-j#V-V-mCcCcCcC./0") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% ",-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3q%!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "#0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf63|[`xT$Y[`xT$k[`xT$!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#-V-.u#/d#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% ",-mX`xT$~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6q%!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "!-!~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8mX`xT$!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "'-eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8x#!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "%-mX`xT$~X`xT$aY`xT$jjSRY)k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "+/TiSRY)TZ`xT$|jSRY)dlSRY)^e}ns8~X`xT$aY`xT$rY`xT$|[`xT$_]`xT$p]`xT$_xxTf6`%!#$d#f#%&d#'()V-e#g#*+d#,d#-d#T4T4`BPB.Z4l#o#]E") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "(0TiSRY)TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6Z$!#$d#f#%&d#'d#(d#)d#*d#+,-]8e#g#.n#V-V-V-XF/]-v#y#|#") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "+0mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6fZ`xT$TiSRY)TZ`xT$`%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;,g5-i#.d#iCcCcC/s<t#") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "*0mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8fZ`xT$TiSRY)TZ`xT$}$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;,]8-i#.d#iCcC/U>s#v#") (by decide +kernel)
def path12 := DiskCover.AngleDag.certify (routeData% "(0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&_xxTf6Z$p]`xT$|[`xT$_]`xT$!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#-}(.s#/d#") (by decide +kernel)
def fs : List Pattern := [[[2,3,15],[5,6,16],[9,10,19],[13,0,20],[19,13,20],[15,4,16],[14,15,20]],
[[0,1,14],[5,6,16],[7,8,16],[9,10,17],[11,12,18],[14,3,20],[17,18,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,16],[8,9,16],[10,11,17],[19,15,17]],
[[0,1,14],[3,4,14],[4,5,15],[12,13,18],[15,7,16],[11,18,17],[9,17,16]],
[[0,1,14],[8,9,17],[10,11,19],[12,0,19],[14,3,15],[15,5,16],[16,7,17]],
[[4,5,16],[7,8,9],[11,12,13],[13,0,19],[9,18,17],[18,11,19],[6,17,16]],
[[0,1,14],[4,5,6],[8,9,17],[11,12,13],[4,16,15],[2,15,14],[16,7,17]],
[[0,1,14],[4,5,6],[8,9,17],[10,11,12],[4,16,15],[2,15,14],[7,17,16]],
[[3,4,14],[4,5,15],[8,9,16],[10,11,18],[0,14,19],[15,7,16],[12,19,18]],
[[0,1,14],[2,3,14],[3,4,15],[12,13,18],[15,7,16],[16,9,17],[17,11,18]],
[[5,6,15],[6,7,16],[8,9,16],[10,11,18],[12,13,18],[0,14,20],[3,15,20]],
[[2,3,14],[5,6,16],[7,8,16],[9,10,18],[12,13,0],[0,14,19],[18,12,19]],
[[0,1,14],[2,3,14],[5,6,16],[6,7,8],[9,10,17],[12,13,0],[8,17,16]],
[[0,1,14],[2,3,14],[3,4,5],[6,7,15],[11,12,13],[14,3,19],[5,15,19]],
[[0,1,14],[2,3,14],[3,4,5],[6,7,15],[10,11,12],[14,3,20],[5,15,20]],
[[1,2,14],[6,7,17],[9,10,11],[12,13,0],[0,14,19],[11,19,18],[8,18,17]]]
def ts : List Trace := [DiskCover.Shared.path36,
path0,
path1,
DiskCover.Shared.path14,
path2,
path3,
path4,
path5,
path6,
path7,
DiskCover.Shared.path37,
path8,
path9,
path10,
path11,
path12]
def db : List (List Row) := [(rowData% "w5y.P-{GS3qH[7a+c.x5Q3j#o8S(]5]7`+b.S:n'](p8p&b)g;Q3k$T:-j1z<b/R#h;o&z7_>j)W'{<y*U&r?`.Q.`>V:j$VAS&S1s?a.R.jB_Hh6WAT&T1b9u,x-t:{'_+fKp2k$k=i&T%}>j2s)yLR.v,WC^Hi6SQ#_Hh6o6X&d+gR#W&e+UQ#^Hi6tHT3pHhR#Z7X4kK1W@]<c.a5}LQ.w,lKR3m=jR#Q3l=!uTnc%Qh~W%Y&qS#ewvtg'#qiZQ%|{ku$p)w,kt}_f#$m}vn$xaXd$d1y(gsylx#%icd]$tutQ$`,U#X`ZsV#&ewPz#pZbo#^3~.ad{pb$'a]mh#lo}]#r*x6Rhfog$(]qYV#hTkK_#^+gfzlQ#)XVvDdiW:u-l0X[W~R$*Tkc3`}s(]*Q%mx|gN+!!cLd'VRxsr&"),
(rowData% "w5b(x+{Go(h$x5$#]7$!S:!$g;.IT:PMa(z<V'?h;-JjBY&]2WAU'@}Cx$X'kBQ&U#bEj+u*~CS,t*uF~&e#cE|#h'YHn(i$vFR#p.l6a({+~7#!SJ^(z+k=U'@yLV'?tAV'?zLU'@XC]*U1kD}.m%_NY7i-~Ei-[%bG}%]-rOf1~)XJ_({+y:~Lb(iR#qFh%bNZ7h-tOg1P*jR#pFi%!k^g^#hTkK.b.uZpY`##]qYV#diW:$#{[P,$XVvD`}s($!mZ~&%Tkc3!!$Wl],&!!]Mg'sw_Zw&'!Tkc3y&,awkU8+lo}]#oxyo#`+{2o]UiS$,pZbo#sd^R$z(R&Vw`kI-tutQ$w~pd$n5!cXjXU$.xaXd${jTv$|(S&_QyyI/|{ku$PVhX%l'W,aSxc[#"),
(rowData% "w5c]#s:{G^3y2[7$!o8&&]7#!S:#2p8%!g;^g'Vi&T:`]#W;z<~_#qEh;zKnE_>Q[%e5{<zn#z^%}C]Cvk%kBR[%d5bEeBbP#~Cwg#u4uFT$n)cEme(X}$YH_3x2vFS$o)l6b]#r:SJc]#s:c9!%u:c]#w:TJb]#r:Y<Zc(fs%l={}$Zi$hKUb+]Z#P?R[%d5{LQ[%e5YCQ[%e5|LR[%d5mDSZ$RX%PFQW)t|#aNVb+[Z#lKVb+[Z#bNUb+]Z#!gxkT&dooq%TKmKc`gS^(#X]_|%`T]`%$!Wl],$Tqzj%[ix|$$&wm~-%PVhX%W}ek$'2]Y`d#&{jTv$xaXd$ns(}}%g_{xsH'w~pd$tutQ$zZ$$kj[yR-(sd^R$pZbo#|y&fy$u]wQS>,XVvDU|y2_}%[P&ZPmrx=-Tkc3!]Y$l=smdW_-.!!qg(iu$Ry[aaC/!Tkc3Z1Y+u~_`M"),
(rowData% "w5qCU8{Go3_:z<o,u,h;S1uJ_>e){,{<~/n#r?v,V5`>d)z,VAU(_1s?[1p3jBU9i$WAV(^1}C`1X%kBu(r9bEU/h.~Ca1W%uFY*b.cEs6f%YHZ#d,vF{*i(l6pCV8SJqCU8X<qCU8TJpCV8Y<l4n4l=a%U+hK]1u=aGAy'sHx4x/qOk5P*jK[1t=d@T<d#|Lv,Z?PFl)P2sOj5~)aNX=~)[Ca2Z7bNW=P*~Lw,Y?!!!aU#X$PjZtr''vpwR#k^g^#d&kU#qw_`q'(z[[e#oxyo#j(]+kPji[#)~vnv#sd^R$[4Z*ZasfY$*ScRY$w~pd$b7b$RRxTb$+W}ek${jTv$~2t.Xlcu`$,[ix|$PVhX%j*j6qPR{e$-`T]`%Tqzj%Z$p1XgS_s#.dooq%X]_|%i.x1uWoeZ$/hZST&]wq_&V,z%auyQY#"),
(rowData% "[7m,u,x5S1uJo8c)y,]7|/n#S:t,R5p8b)x,g;U(]1T:[1n3z<Q9k$h;V([1_>`1V%{<s(r9r?W/f.`>a1U%VA[*b.s?s6f%jBZ#d,WA{*i(}CqCU8kBo3]:l6l4n4~7a%U+SJ]1u=sA?y'VCx4v/]Ni5})jDpCV8SQ#qCU8o6qCU8TQ#pCV8WJ[1t=x:R<b#jKt,X?kKu,W?o=_2X7}LS=P*~LT=~)f@j)}1bNh5|)#uTnc%Qh~W%f&kU#_ai_q'$qiZQ%|{ku$j(Z+keVa[#%m}vn$xaXd$W4X*}v[~X$&icd]$tutQ$b7b$RRxTb$'ewPz#pZbo#z2p.kgpX`$(a]mh#lo}]#l*l6slbYf$)]qYV#hTkKX$l1_uuxr#*XVvDdiW:g.x1RwR^Z$+Tkc3`}s(V,z%auyQY#,!!aU#V$PjZtr'"),
(rowData% "w5,Q${GZ$L[7<U$x5Z$T%o8w#t#]7;V$S:q$?p8v#u#g;X%_$T:p$@z<JZ#h;h#&_>9m${<n#W#r?d#y#`>l#r#jB$$}CS$>kB!`&bE~#v$~CT$=W<n#b$j=F#xLJe$a@e#x#VCd#y#|EZ$LrHY$Ko6d$Q#TQ#e$R#YCc#e$rOn$J`N]#^%sOo$IPF+{#VQ#d$Q#S?V$IbN[#_%~LId$!Tkc3|yz,e$U#ojSr/#!!u$N_sh^0$|yz,Tkc3]#2]Teg(%Qf_>XVvDJV#qq[[)&UQrO]qYV#8}$uifU1'YlUb#a]mh#?_#}Sre)(^Wis#ewPz#W$e#XwZ_/)br{U$icd]$Q%(aS{j1+vUzi$qiZQ%$$t`i0,zp^{$RbuR%S$r%ZWly7-~[q^%V|Xe%&d%ZPxj3"),
(rowData% "w5V%c${Gd$]#[7Jc#x5l#!o8=q$]7n#b#S:=R$p8j#Q$g;`&'T:>Q$r?t#v#`>P$f#VAY#v#s?{$=jB*l#WA_#N}C:|#kBc$g%bEe$[#~C9}#l6h#b$~7F!SJDc$X<P$f#}>~#g#tA%JWCj$x#^No$P#}Ed$]#sHe$[#[<a$m#|Lt%e#jKe#Q%g9X$?kKd#R%XJCb$~Lu%d#f@U#e$bNn$O!V|Xe%~[q^%Bo%T}ke4#RbuR%zp^{$Cc#snqQ*$}ubp$vUzi$[$_#y]W`/%yZ~^$rjgW$W$!qVWU-&uok{#n~Su#r%W$qgcT8)]qYV#UQrO,^%y[P{2*XVvDQf_>q#d$w]fW1+Tkc3|yz,g#?TxX[*,!!{$i#qh`}0-|yz,Tkc3{#BP}{],"),
(rowData% "w5Z$^%{G:}#[7_#Mx5&m#o8q$6]7[#s#S:T$8p8z#q#g;*a&T:S$7r?n#{#`>l#z#VAr#c#s?Gx$jBn##WAJb#}Cf$^#kB_%n$YH9|#vFg$_#l6^$q#~7#ESJa$KX<l#z#}>m#{#tAJ!WCn#q$^NFp$kDg$_#aGf$^#[<e#d$|Lq#o%jKU%Y#g9EU$kKV%Z#XJ`$Lf@g$NbNEq$~Lp#n%!!!s$`#XW[S0#|yz,Tkc3c#@qdTx)$Qf_>XVvDe#X$o}{]/%UQrO]qYV#*X$P}eV-&YlUb#a]mh#z#y%yn{R8)rjgW$yZ~^$[%!Trro2*vUzi$}ubp$j$f#RdfU1+zp^{$RbuR%Ed#gZPa*,~[q^%V|Xe%H|%}PR}5/hZST&ozjZ&}#?ubka,"),
(rowData% "w5W#r${GL3z<49h;]&F_>65{<$>r?L.`>56VAL2s?EFjB6FWAC!}C$c$kBW$EbE/J~C=EuFd#>cE![#YHK4vF,`#W<[%[$SJ]%]$X<Og#k=5%gKe#b#tA)1WCs#!zLj#2kD<l#}E04qOIZ#p6X#s$WJ[%[$UQ#T$7kKd#c#e@'Q#}Lk#1dGZ#DWQ#S$8tOJY#!k^g^#vpwR#-U%adX{1'!!o&.{T^z9(`}s(Tkc38*PsZk$)diW:XVvD8BRZ[Z&*hTkK]qYV#(V#cX_s'+lo}]#a]mh#/FeP}Z&,pZbo#ewPz#U$m#ZwUi/-tutQ$icd]$K&mP]n&.xaXd$m}vn$d#?PpV~)/|{ku$qiZQ%AMk|[~'"),
(rowData% "w5W2Y-{Gi5W/[7Y%[&x5V)Ao8Cv']7i'R&S:oKY-p8]$e'VAk,g&s?h/e@jBNP4WAj,f&}Ca$u-kBS4r&bEr+e,~C`$t-uF~+o(cEY$t1YHt*MvFe'U)l6R+{-~7^$,SJr(U.c9h#4u:Y'h.TJs(V.v:dFs9hKeFr9aGk&8sHr,V0qOX(l0jKdFs9d@i/d@|L{8q(}Lz8p(ZCV3[/aNu'}5bNt'|5QF}-a'tOW(m0!]qYV#hTkKa%b:qSXuq$#XVvDdiW:{%|&mi]PB$Tkc3`}s(u&t#{Xjv;%!!{Mt'qpdkz&*vpwR#k^g^#|${DiPmkx%+z[[e#oxyo#l+i/g{tSw#,~vnv#sd^R$r1R)w|icz#-ScRY$w~pd$S.`#o]sn`#.W}ek${jTv$Y.U+u~e^p#/[ix|$PVhX%`%S*PT|`N"),
(rowData% "w5R#Z&{GY#N[7$$x5%$o8!$]7##S:-!p8!#g;18T:W$d#z<A!h;27_>=U#{<49r?3)`>Lz#VA)1s?8$jB$-WA,*}CZ#MkB_#_#j=0:|>t#_$fKg#v$}>g#Da@%(yLb#ItA#*WC`#Q#zLc#JkDY#NqOZ#MtHZ#MrOY#Nq6M[&iR#N]&z:e$e#lKf#w$jR#M[&!_rt`%Qh~W%)X'ubY~;#PVhX%|{ku$#&_Xw7${jTv$xaXd$#!yWU)%w~pd$tutQ$-#u|jZ#&sd^R$fYhy#h$M]plr/'oxyo#bnTh#17{YVP%(k^g^#^SqU#+n#{[zg*)]qYV#Yh^D:S$RV{m,*XVvDU|y20/ZitU$+Tkc3!.%sin`#,!!i$2iYy|."),
(rowData% "w53J{G+%[72Fx5v$No83L]71ES:?.p8)?g;z#T#T:3`&z<r#b#h;{#S#jBa%r$WAs#c#}C<1kB.>bEH/~C/LuF_#q$cEG0YH,&vF1Jb9<-t:R#T&SJl#v%k=s#c#yLr#b#tAr#b#zLs#c#XCl%V$kD-;qOy%j#bGS$Ip6T$Jq6V#p$XJm#w%VQ#r$U#tOx%k#dGV#p$WQ#s$V#!ZWb}$|{ku$=FZSmR'#{jTv$vUzi$f$s#gy|[1$w~pd$rjgW$C(u|rq%%sd^R$n~Su#G3}iVm&&oxyo#bnTh#^$[%gaoZ6'k^g^#^SqU#*f$iyjU.+!!T'`#ZPQV<,~UY'Tkc3H.iXg`&-Sql8XVvD:>XlkQ&.W]PJ]qYV#8P%cWP`1/^SqU#k^g^#'N_q_{&"),
(rowData% "w5!$[7~*R(x5x2Q9o8U-8]7P)t*S:`)r(p8T*[%g;z6d7T:gJr(z<g$[Bh;{6e7_>o+`/{<P,{0jBa3?WA^(a4}CX.q*kBv-o&bE{6V9~ChC1uFY-PLcEz6U9l6T>~4~7P$s$SJS@]2c9R%u$u:UCg/TJT@[2l=f.a3~>!#zLg.^3P?n+c/uAo+b/YCh'~%lDa7`*`Nv1a.cGZ-~Kq6Y-PLxA`%|&bNw1`.~Lf._3!sd^R$n~Su#!$Wl],#ewPz#^Wis#x;~2qYiYe%$a]mh#YlUb#U&^*g|WcQ#%]qYV#UQrOD~+ono[U#&XVvDQf_>k5W>RoZ_v%'Tkc3|yz,c9v,qhYsx$(!!o5k#{kq|X$+b^y?i}aFR-q3{vkm_$,fx]Q#mitW#2a/Xif[g#-jdpc#qTXj#l.u8Xq~Sz$.n~Su#uok{#UBy4Xq`eV&"),
(rowData% "w5cS$XZ+{GYP)^1[72mz#x5vQ$jBo8~JX`$]7tZ#W`$S:^n([Z#p8q7rc$z<$$_>^v&Yx#{<{b'bP(r?fU$UY%`>s|%e;VAUd#QY's?kw'Rr%jB]]#tn&WAVd#RY'}Cuq%fm%kB[]#un&bEZP)_1~Ctq%gm%l6j#lh*~7eZ#k5SJxX#RT*c9_5k%u:n*PNTJn,jQ#v:yp'dp&l=xp'ep&P?kIu^#c@Sr%z9iKix$xE~EYP)^1tHZP)_1XJid#fR)y:TV#q|&VQ#lj$uT$p={/{_#lKhx$yEWQ#mj$tT$!RbuR%zp^{$v{&yy*ks`P}U##}ubp$vUzi$fQ$RY#eRThR.$yZ~^$rjgW$tU$!o_tvx,%uok{#n~Su#lW(~m%Pwc`kF'a]mh#[wc[#$$t`i0(]qYV#UQrOm<lx)u[|a^J)XVvDQf_>]w#pn$mfole2*Tkc3|yz,ed&~f#o[ord9+!!cp$];Vwrwt/,|yz,Tkc3ie$_Q#_{|ah/-Qf_>XVvDe^%u|%T~oz|;"),
(rowData% "w5|y${~*{G|U&rx&[7WNqn#x5`c#nn#o8t|#ij#]7g'Wn$S:fT'^d&p8ym#fw#z<#$_>dY%rQ&{<{p)be$r?`+Yw%`>qU%Vg$VAoU#hU&s?mV%oW(jB_h%Yd%WAnU#iU&}CPo(k0kB^h%Zd%YH}U&sx&vF~n(j0l6_^&[a)~7qHgOSJ~U'ua(c9{0}.u:~?sCTJT1pP#v:P^)tV#l=~])uV#P?s%mj#c@[|$d`$iKix$wElD~n(j0bGPo(k0XJ{u&Sa'y:hi#aw&iR#b]%s9p=x4k^#lKhx$vEjR#c]%r9!}ubp$vUzi$zP)XV&uWfjnK#yZ~^$rjgW$ha$$cdxpR.$uok{#n~Su#^w#nS#y}|Ty,%qTXj#jdpc#lf%t[(yysTkF']qYV#W]PJ#$t`i0(XVvDQf_>gg&Ug(axXq^J)Tkc3|yz,a{$Sa#_zhhe2*!!]]&VR$s_eW{7+|yz,Tkc3ob$_BqgWkb.,Qf_>XVvDqV%ur%VfzXm:/jdpc#qTXj#Qi$Xj&X`lqk<"),
(rowData% "[7r#Z#x5d#[%o8f##]7J[#S:b$;p8{$Q$g;l#j#T:c$<z<;Q$h;m#k#_>]$^%{<<R$r?]#I`>(i#VAq$<s?W#q#jB{#c#WAn#s#bE!#uF+c$cE`&0~7J$b9d#T$SJ<U$}>b$u#a@%G]Ng$MWCz#b#|E{#c#aG,b$o6+c$p6o#JWJ;V$UQ#S#~$PFe$n#VQ#T#P%sOh%`#xAQ#^$tOi%a#bNf$N#ewPz#^Wis#W%Q$Vkx]5$a]mh#YlUb#=^#ahm`)%]qYV#UQrO:l$gzQ`/&XVvDQf_>FOud`e('Tkc3|yz,R#7q`vx'(!!w$[#e`uh0)|yz,Tkc3c#@qdTx)*Qf_>XVvDi#]$g`zz/+UQrO]qYV#.V%]VyQ2-jdpc#ewPz#!#Wl],.n~Su#uok{#j&q$u[eT=")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo288
