import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
import DiskCovering.N21.Classification.PatternGuard
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo288
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "&1TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#h#!#$d#%d#&d#'d#(d#)d#*+,d#f#-i#s+./0REr#u#x#{#")
private noncomputable def path1 := certify_kernel% (routeData% ".1TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$T&e&f&!#$%&'d#f#h#j#l#()d#*+,V-e#g#-j#V-V-mCcCcCcC./0")
private noncomputable def path2 := certify_kernel% (routeData% ",-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3q%!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,")
private noncomputable def path3 := certify_kernel% (routeData% "#0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf63|[`xT$Y[`xT$k[`xT$!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#-V-.u#/d#")
private noncomputable def path4 := certify_kernel% (routeData% ",-mX`xT$~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6q%!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2")
private noncomputable def path5 := certify_kernel% (routeData% "!-!~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8mX`xT$!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;")
private noncomputable def path6 := certify_kernel% (routeData% "'-eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8x#!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#")
private noncomputable def path7 := certify_kernel% (routeData% "%-mX`xT$~X`xT$aY`xT$jjSRY)k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#")
private noncomputable def path8 := certify_kernel% (routeData% "+/TiSRY)TZ`xT$|jSRY)dlSRY)^e}ns8~X`xT$aY`xT$rY`xT$|[`xT$_]`xT$p]`xT$_xxTf6`%!#$d#f#%&d#'()V-e#g#*+d#,d#-d#T4T4`BPB.Z4l#o#]E")
private noncomputable def path9 := certify_kernel% (routeData% "(0TiSRY)TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6Z$!#$d#f#%&d#'d#(d#)d#*d#+,-]8e#g#.n#V-V-V-XF/]-v#y#|#")
private noncomputable def path10 := certify_kernel% (routeData% "+0mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6fZ`xT$TiSRY)TZ`xT$`%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;,g5-i#.d#iCcCcC/s<t#")
private noncomputable def path11 := certify_kernel% (routeData% "*0mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8fZ`xT$TiSRY)TZ`xT$}$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;,]8-i#.d#iCcC/U>s#v#")
private noncomputable def path12 := certify_kernel% (routeData% "(0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&_xxTf6Z$p]`xT$|[`xT$_]`xT$!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#-}(.s#/d#")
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
private noncomputable def ts : List Trace := [DiskCover.Shared.path36,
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
private noncomputable def db : List (List Row) := [(rowData% "w5y.P-{GS3qH[7a+c.x5Q3j#o8S(]5]7`+b.S:n'](p8p&b)g;Q3k$T:-j1z<b/R#h;o&z7_>j)W'{<y*U&r?`.Q.`>V:j$VAS&S1s?a.R.jB_Hh6WAT&T1b9u,x-t:{'_+fKp2k$k=i&T%}>j2s)yLR.v,WC^Hi6SQ#_Hh6o6X&d+gR#W&e+UQ#^Hi6tHT3pHhR#Z7X4kK1W@]<c.a5}LQ.w,lKR3m=jR#Q3l=!uTnc%Qh~W%Y&qS#ewvtg'#qiZQ%|{ku$p)w,kt}_f#$m}vn$xaXd$d1y(gsylx#%icd]$tutQ$`,U#X`ZsV#&ewPz#pZbo#^3~.ad{pb$'a]mh#lo}]#r*x6Rhfog$(]qYV#hTkK_#^+gfzlQ#)XVvDdiW:u-l0X[W~R$*Tkc3`}s(]*Q%mx|gN+!!cLd'VRxsr&"),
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
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo288
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo304
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "+0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8_xxTf6`%!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.h#PBPBPBPBPBPBPB/x9")
private noncomputable def path1 := certify_kernel% (routeData% ",0~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6Y[`xT$fZ`xT$wZ`xT$q%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;,]8-f#.d#iCcC/s<t#")
private noncomputable def path2 := certify_kernel% (routeData% "!1!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)uUZfo3~X`xT$TiSRY)Y[`xT$k[`xT$|[`xT$wZ`xT$!#$%&'()*d#f#h#j#l#+o#T4,T4T4-./y6e#g#0j#V-V-ZB")
private noncomputable def path3 := certify_kernel% (routeData% ",4TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$a%q%!#$%d#f#h#&'d#(d#)d#*+,q2e#g#-j#V-V-mCcC./0XFe#g#1j#V-V-23")
private noncomputable def path4 := certify_kernel% (routeData% "!0!TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8TiSRY)k[`xT$|[`xT$_]`xT$Y[`xT$aw^hx:!#$%&'()d#f#h#j#l#n#*g5g5g5+,-q2e#g#.j#V-V-mCcC/")
private noncomputable def path5 := certify_kernel% (routeData% "-1TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$r%S&T&!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-j#V-V-mCcCcC./0~@")
private noncomputable def path6 := certify_kernel% (routeData% "'/eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$h#x#!#$d#%d#&d#'d#(d#)d#*d#+d#,-._?j#m#p#s#v#y#|#")
private noncomputable def path7 := certify_kernel% (routeData% "#/mX`xT$#3aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$!#$%&'()*+,-d#f#h#j#l#n#p#r#.R;R;R;R;R;R;R;R;")
private noncomputable def path9 := certify_kernel% (routeData% "&0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8g#h#_]`xT$p]`xT$R^`xT$_kSRY)!#$d#%d#&d#'d#(d#)d#*+`8i#l#o#r#,-.V-e#g#/{#V-V-")
private noncomputable def path10 := certify_kernel% (routeData% "*0mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)m$}$!#$%&d#f#h#j#'(d#)d#g5g5g5*+,]8e#g#-m#V-V-./k?v#")
private noncomputable def path11 := certify_kernel% (routeData% "!1!#mX`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$uUZfo3~X`xT$TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$!#$%&'()*d#f#h#j#l#+o#T4,T4-./T4e#g#0j#V-V-ZBPB")
def fs : List Pattern := [[[0,1,14],[7,8,17],[9,10,11],[12,13,0],[14,2,15],[15,4,16],[16,6,17]],
[[0,1,14],[5,6,7],[8,9,17],[12,13,0],[7,17,16],[4,16,15],[2,15,14]],
[[0,1,14],[2,3,14],[8,9,17],[10,11,19],[12,13,19],[6,17,16],[14,15,16]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,16],[7,8,16],[8,9,17],[14,15,17]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,17],[12,13,20],[10,19,17],[16,17,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,16],[8,9,16],[17,11,20],[14,15,20]],
[[3,4,14],[4,5,15],[10,11,17],[12,13,19],[0,14,19],[15,7,16],[16,9,17]],
[[0,1,14],[6,7,16],[8,9,18],[12,0,19],[14,3,15],[10,19,18],[15,5,16]],
[[0,1,14],[2,3,14],[4,5,16],[12,0,19],[10,19,18],[8,18,17],[6,17,16]],
[[0,1,14],[2,3,14],[4,5,15],[9,10,18],[12,13,20],[16,7,18],[14,15,20]],
[[0,1,14],[6,7,16],[8,9,16],[9,10,17],[11,12,17],[14,3,19],[17,18,19]],
[[0,1,14],[8,9,17],[10,11,17],[13,0,19],[14,3,15],[15,6,20],[14,20,19]],
[[0,1,14],[8,9,17],[12,13,18],[14,3,15],[15,5,20],[16,8,20],[10,18,17]]]
private noncomputable def ts : List Trace := [path0,
path1,
path2,
path3,
path4,
path5,
path6,
path7,
path7,
DiskCover.Shared.path38,
path9,
path10,
path11]
private noncomputable def db : List (List Row) := [(rowData% "w5##[7_#P$x5~$Fo8E_%]7v#x#S:CP$p8^#U$g;z$<T:D~#z<~#6h;Nj$_>v#l#{<P$5r?[#t#`>q$3VA*l#s?_#NjBe#`$WAg$k%uFR&HcEd#a$l6Oj#~7:'SJ8q#a@#HsAn$|#]Nq$V#WCd#a$|Ee#`$aGQ&Go6R&HWJ7p#f9T$W#jKl#y$kKm#x$]<}#P$}Lj%J~Lk%IS?IP$bNp$U#!uTnc%zp^{$##t`i0#qiZQ%jxry$p#u$elnn2$m}vn$f^`h$l$e#ZanX1%icd]$br{U$Q$'oZne,&ewPz#^Wis#W$d#XwZ_/'a]mh#YlUb#Q#U$VSmU.(]qYV#UQrO*Q$]onf,)XVvDQf_>e#W$o}{]/*Tkc3|yz,g#?TxX[*+!!{%Z#qSnT6.b^y?i}aFm$X%Rxbj6"),
(rowData% "[7e0P6x5l@V+o8W(qC]7r5d4S:t(g7p8d0f7g;WAX)T:u(f7z<~:U%h;k)[>r?$!VAj.f5s?qE~/jBs#p2WAk/m+}C](S9kB}:mEbER5h4~C[(T9uFqK](cEQ5i4l6S-b1~7_'j#SJu'}2k=P;V%a@~:U%tAOy+WCp<z4^Nq=R+aGpK[(o6qK](d@r,V3`Np=Q+|LeHS*]<m9T7}LdHT*kKw0W?h9m6Y.lKv0X?YJt'|2#RbuR%zp^{$W2V?s_T_q%$}ubp$vUzi$z;]1iaRr`%%yZ~^$rjgW$Y7!V_yea$&uok{#n~Su#b:^0gRfhV%'qTXj#jdpc#d3bAeZni~%)]qYV#b^y?$!Wl],*XVvDQf_>V9fCebw}h&+Tkc3|yz,_1S)cX`Yy#,!!ZAi.mfhag%-|yz,Tkc3u.k&{xTgg#.Qf_>XVvDo8u:{w]tn%"),
(rowData% "w5i%t#{GX#L[7,'x5(,o8:$]7!8S:,*p8',g;T#6T:b#u#z<BNh;S#5_>Q%e${<AMr?#,`>?+VA-(s?$+jB'#WA$)}CW#KkBNU%l6n%k#~7+1SJy%Y#c93-u:X#|#TJEZ$tA,$WCGX%^N>Y%kDX#LTQ#W#KtHW#KUQ#X#LR?q%Y$aN=Z%}LS%OYJS%O~LT%P#!!!q&IRqjU:#!Tkc32&ie[t#$U|y2XVvD::TRmn%%Yh^D]qYV#&4y}b}#&^SqU#k^g^#/Z$cUoc-'bnTh#oxyo#3:_jo_%(fYhy#sd^R$r%g#_Q]h6)tutQ$w~pd$A!yf[e%*xaXd${jTv$+%}zbT#+|{ku$PVhX%%+mY}T#,Qh~W%_rt`%+Q&}muc6"),
(rowData% "w5z+uC[7+Dx51!o8p#V$]7t#CS:Q#:p8EGg;j,{%T:S6|7z<[/S(h;a%t-_>##{<$#r?##`>$!s?$!jBc)b)WA_5(kBm?q)l6],tC~7P$!SJ[.uCc9g$^#u:g6q7TJ|8b6v:@-Y<Z)y)hKx)l)m=Z/V(P?!${LY/W(d@!$vAY/Y(|LZ/X(wAS(T(ZC~F/aNTMt'YJZEb/lKy)m)bNSMu'!_rt`%[ix|$z+uCa{uQu%#PVhX%W}ek$;DwXX`&${jTv$ScRY$f%c#PYyf3%w~pd$~vnv#v#/ko|l*&sd^R$pZbo#n@Q4i`{yv%'oxyo#lo}]#z+x3wtjRY$(a]mh#hTkK!%gwd3)]qYV#diW:!#u]{(*XVvD`}s($!mZ~&+Tkc3!q<[)T_ZT~$,!!m?q)unbT_%"),
(rowData% "w50-{Gq$_#g;4,T:/.z<Gi$h;3+_>3D{<='r?U$P#`>`#Q#VA'$s?%'jB)&WA!-}C+)kB*%bEI9~Cg#r#uF2v#cEJ:YH49vFH,l6/.SJ0-u:0-TJ/.l=e#b$~>s#0zLW%T$c@Z$IuA(,_N`$@bGW#m#tHS%EhR#]&GmD[#{#aN]#z#~LX%S$bNT#]#jR#[&H!!!P%R#}pyc1&hTkKk^g^#&8VQh]$'lo}]#oxyo#Y#_$si`v.(pZbo#sd^R$O>cuXt')tutQ$w~pd$f%#XifV3*ScRY${jTv$+%_V[T#+W}ek$PVhX%))TQfS#,[ix|$Tqzj%#-RmxY#-`T]`%c^Xr%>[$ZTai-.dooq%gxkT&Z#^#ks`s*/hZST&muff&Z#/wRbX("),
(rowData% "w5c#}#{GE4[7&*x5'&o8!6]71$S:%*p8)%g;^#P#T:W$Q#z<;(h;1?_>=%{<A`$}C#)kB>&bE_%O~C$*uF6AcER#V#YHF3vF5Bl6[#Q$~7.+SJP#]$c9*1u:]$JTJd$9Y<o#1l=]#Z$hKz$x#P?>&{L=%YC=%|L>&PF`&'iR#a&(YJe#r#lK{$y#jR#`&'!c^Xr%`T]`%>a$R}y}-#Tqzj%[ix|$#.RmxY#$PVhX%W}ek$18w{Ur$%{jTv$ScRY$-&wSh[#&w~pd$tutQ$f%#XifV3'sd^R$pZbo#K9w{_X'(oxyo#lo}]#^#d$gRql/,Tkc3!<%klhr$-!!a%GPdSY3.!Tkc3g#6cR_l)/U|y2XVvD20yssZ$"),
(rowData% "w5Q.l7{Gk+`)g;$!z<_'b)h;{LT)_>o'x'{<Lc*r?V0y&`>n'y'VAT-w#s?S+a.jB](i/WAS-v#}CP%g/kBY2h%bE~&{+~Cb'r*uFW9{/cE`'n<YHY*m#vFa$x+W<hA^9SJiA_9X<d-Z2k=Y(OgKo3Y1jDc$r&|Ea,s2^Nr.~-aGw6Q&sH`#s'TQ#f5p#p6R.m7WJhA^9UQ#g5q#kKn3Z1e@Q'Y3}Lq8P$~Lp8~#[C}+~+bNs.P.!k^g^#vpwR#f$|>ZQg_Y%&Tkc3!$!mZx*'!!ZR#/mSipb'(`}s(Tkc3k(i${[VnE)diW:XVvDg*s,qg{`h#*hTkK]qYV#P$X0yX|hk#+lo}]#a]mh#v&q-wg]Tc#,pZbo#ewPz#Y/}+T}Txv#-tutQ$icd]$b,X#w|x~V#.xaXd$m}vn$h>r.{nm_e%/|{ku$qiZQ%x'[*}gyaU#"),
(rowData% "w5#![7<Ex5_&Bo8<=]7&JS:e#8p8;>g;V#*T:K]#z<>a#h;U#)_>.a#{<l#1r?7N`>9IVA^$c#s?;n$jBG*WA,O}CW#U$kBNCl6U#m#~7?%SJu#h#}>.7a@R#q#yL^#Y#tAT$3WC'<pO|#)o6U%^$TQ#V%_$WJt#i#x:9r#jK_$,mDX#V$VQ#U%^$sO}#*lK^$+p=P#O~L_#Z#!Tkc3!#!Wl],#!!y&%kRoP;$`}s(Tkc3@.P{fj%%diW:XVvDJT#Xe]R)&hTkK]qYV#,e#edl`)'lo}]#a]mh#9X#TZ`g((pZbo#ewPz#`#P#u|~g*)tutQ$icd]$O&m|QS'*xaXd$m}vn$x$[#ko~x1+|{ku$qiZQ%=G_SjX',Qh~W%uTnc%+x$Ppzj0"),
(rowData% "w5$![7]$d'x5oKZ-o8g'~%]7Ew'S:T)Bp8Y%Z&g;g5V/T:S2Z-z<e'V)h;r*N_>Y$s1{<~+l(r?`$s-`>r+b,VAQ4s&s?a$r-jBj,g&WAN~3}Cj/d@kBk,f&l6['i.~7f#3SJs(U.c9[$+u:P+z-TJr(V.Y<r,S0l=k&9zLX(m0o6dFr9TQ#eFs9lDk/e@UQ#dFr9rOy8p(wAT3]/sOx8q(aNu'|5S?}-`'bNt'}5~LW(l0!Tkc3!$!mZx*#!!{Mu'qpdkz&$`}s(Tkc3q&w#T~gi;%diW:XVvDy%{&T{spA&hTkK]qYV#c%a:u}qkq$'lo}]#a]mh#^%T*_ygZN(pZbo#ewPz#Y.V+u~e^p#)tutQ$icd]$S.a#o]sn`#*xaXd$m}vn$p1~(ZW_Tz#+|{ku$qiZQ%l+h/g{tSw#,Qh~W%uTnc%~$zDR^dmx%"),
(rowData% "w5o#8{G,e#[7$!x5!$o8$$]7#$S:!$p8#!g;=a#T:r#$z<32h;;1_>/:{<p$[$r?=%`>09bE#)~C>&uFX%h#cE$*YH@)vF08l6n#9~7!#SJo#<c9!#u:s#%TJr#(Y<X#Ol=T%{#hK[&KkD=%qO>&bGf%R#tHI[#hR#a&,e@>&sO=%YJ&AlK]&LjR#`&+!gxkT&dooq%y#{#XYbY/#X]_|%`T]`%$${[P,$Tqzj%[ix|$!&gwd3%PVhX%W}ek$#$ssa.&{jTv$xaXd$`$c#}p`g/'w~pd$tutQ$M!u]lr&(sd^R$pZbo#~$r#P|^U3)oxyo#lo}]#/=c]v_%-Tkc3!<%klhr$.!!Z%`#mn[i2/!Tkc3N0w}P{&"),
(rowData% "w5W(U+{Gg(l$g;2`#T:uLw)z<}#z#h;1a#_>u&N{<|#{#r?X#8`>IBVAZ#k#s?l#'jBQ/{0WAh#W#}Cp%k&kBQ&#bE|(m&~Cn&l&uFd&6cEb#v%YHf(m$vFj#U3l6X(V+SJW(U+}>z%n#a@61yLg%P$tA03WCX%c$zLf%~#XC{/[3kDa*$_N[8Z3~Ea*EbGP(q2`N`0z1XJX(V+y:tLv)VQ#mF^#bNmF^#WQ#lF_#!k^g^#hTkK0r-y{ZS]#&!!VMg(aShjv&'!Tkc3m#;sUun'(U|y2XVvDw$y$k]iz5)Yh^D]qYV#0X#Pge~'*^SqU#a]mh#3e#qYk_)+bnTh#ewPz#j0s/Plt}V$,pZbo#sd^R$r)i&}bQ^N-tutQ$w~pd$l-!a[uc[#.xaXd${jTv$v'b%{U`^C/|{ku$PVhX%Q*h0VSrSu#"),
(rowData% "w5b#q#{GK1[7+,x51+o8+.]7'5S:EAp8,-g;'!T:'Mz<'#h;(!_>$-{<($r?%-`>X&IVA:3s?&.uF<0cE94YH/y#vF;/l6e#l#~72,SJt#c#sA94]N:3|E:3^N94sHZ#h#o60(TQ#h#c#WJ_#j#x:Lo#jKY$%kKZ$&R?Y&V#iR#P$Y#YJ8*jR#~#Z#WQ#i#b#!{jTv$xaXd$^$a#a|tX/#w~pd$tutQ$;!ckku$$sd^R$pZbo#1)Vgjy#%oxyo#lo}]#;M}qqe'&a]mh#^SqU#-Mufby&']qYV#Yh^D!#imz*(XVvDU|y2*+aoT`#)Tkc3!T&U#Zer~6*!!>'u[wU%.hTkKk^g^#$Beovc%/lo}]#oxyo#Ik#oV[x*"),
(rowData% "w5Xt)re&{GTS&y{$[7g(j%x5q%a(o8P+Q&]7[$w,S:a1w6p8~*R&g;{z#{FT:lu$qP(z<Ur$ss(h;zz#zF_>o#]&{<h/o$r?C]&`>n#[&VA[(V#s?D[&jBrs$ka#WAjQ%tu*}Cn[%Y~$kB}n$`o#l6xw)c_&~7Y&[)SJT|)UW&sAoBU2VCu&u/]NdGa$rHSS&x{$pOTS&y{$VJS|)VW&w:]f$hf(iKwf'c_$jKvf'b_$n=oP%bv(hR#Xf$uU+wAXf$uU+iR#Wf$tU+nDo[%Z~$tOSS&x{$bNeG`$!!!]w-xh#sPSut_##!Tkc3X,u$gPR]V#$U|y2XVvDs(u({a|[Q#%Yh^D]qYV#a(y:ec}xs$&^SqU#k^g^#pJmv(Tnr|RE'bnTh#oxyo#Qn&w|'iw}ifH(pZbo#sd^R$x-{(TYfwf#)tutQ$w~pd$b$!RY~v-*xaXd${jTv$h'U%RtR[A+|{ku$ZWb}$^u'Ye)q]tpSR#,Qh~W%_rt`%p=jn&czqby9")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo304
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo320
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "-5TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$k[`xT$|[`xT$_]`xT$Y[`xT$r%S&T&!#$%&d#f#h#j#'(d#)d#*V-+f#,d#-d#u@m@m@m@./0d#f#1i#s+234yJ")
private noncomputable def path1 := certify_kernel% (routeData% ",3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)q%r%!#$%&'(d#f#h#j#l#n#)*d#+d#,d#w=w=w=-./R;e#g#0m#V-V-}K12tCw#")
private noncomputable def path2 := certify_kernel% (routeData% "!4!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TiSRY)p]`xT$R^`xT$^e}ns8_]`xT$!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<e<e<012d#f#3i#")
private noncomputable def path3 := certify_kernel% (routeData% ".0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$e&!#$%&'(d#f#h#j#l#n#)*d#+,-V-e#g#.j#V-V-cFXFXFXFXFXF/m?")
private noncomputable def path4 := certify_kernel% (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)~$`%!#$%&'d#f#h#j#l#()d#*d#+d#,d#w=w=w=-./w=e#g#0m#V-V-}K12jFw#")
private noncomputable def path5 := certify_kernel% (routeData% "!3!YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8mX`xT$~X`xT$aY`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)aw^hx:!#$%&'()*d#f#h#j#l#n#p#+,d#-d#./0{/e#g#1s+s+jJaJaJaJaJaJ2")
private noncomputable def path6 := certify_kernel% (routeData% "+2TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$k[`xT$~$`%a%!#$d#f#%&d#'d#(d#)d#*+,g5e#g#-j#V-V-mCcC./01jFw#z#")
private noncomputable def path7 := certify_kernel% (routeData% ")1~X`xT$aY`xT$YjSRY)pkSRY)p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$l$k[`xT$|[`xT$_]`xT$Y[`xT$!#$d#f#%&d#'d#{/{/()*d#f#+i#s+s+,-./k?v#e#g#i#0i.i.")
def fs : List Pattern := [[[9,10,17],[12,13,19],[0,14,19],[14,3,15],[5,16,15],[16,8,17],[17,18,19]],
[[4,5,15],[7,8,17],[12,13,20],[0,14,20],[14,3,15],[10,19,17],[16,17,15]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[10,11,18],[12,20,18],[14,15,18]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[11,12,19],[17,10,19],[14,15,19]],
[[0,1,14],[2,3,14],[4,5,15],[9,10,18],[10,11,19],[12,13,19],[14,15,18]],
[[9,11,18],[11,13,19],[8,18,17],[6,17,16],[4,16,15],[2,15,14],[0,14,19]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,11],[12,13,20],[0,14,20],[14,15,16]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[8,9,17],[10,11,12],[15,16,17]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,18],[9,10,18],[10,11,12],[14,15,16]],
[[1,2,14],[7,8,16],[12,13,19],[0,14,19],[14,3,20],[20,6,16],[14,16,19]],
[[4,5,15],[7,8,16],[10,11,18],[0,14,20],[3,15,20],[15,6,16],[20,16,18]],
[[2,3,14],[3,4,15],[5,6,16],[12,13,19],[0,14,19],[16,8,20],[19,15,20]],
[[0,1,14],[2,3,14],[7,8,17],[12,13,19],[13,0,19],[8,10,17],[18,19,17]],
[[3,4,15],[5,6,15],[6,7,16],[9,10,17],[12,13,0],[14,3,20],[16,17,20]],
[[0,1,14],[2,3,14],[3,4,15],[10,11,17],[11,12,13],[8,17,16],[15,6,16]],
[[0,1,14],[2,3,14],[3,4,15],[9,10,17],[12,13,0],[15,6,16],[7,17,16]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path21,
path0,
path1,
path1,
path2,
DiskCover.Shared.path39,
path3,
DiskCover.Shared.path40,
DiskCover.Shared.path23,
path4,
path5,
path6,
DiskCover.Shared.path41,
DiskCover.Shared.path25,
DiskCover.Shared.path17,
path7]
private noncomputable def db : List (List Row) := [(rowData% "w5h@~?{GV&l3g;%-T:RIb,z<uGb,h;&._>(){<..r?*%`>'*VA8:s?)&jBc.X/WAQ-TJ}Ce$]+kBf*m#bEZ&k1~Cr6v'uFS1k1cEY&j1YHU*}$vFh$Y+UCz%t0hD_4d%[Nb0Z4_Gm3`(qHP&o0RQ#l7^*n6i@P@UJWM~&SQ#o.~:VJXMP'w:QIc,iKU&b1n=QHV,|L{Ch;jKV&c1}LzCi;wAk,lJaNa9T1bN|*^CWQ#}*_C!oxyo#lo}]#b<lQ#s_PXx'&Tkc3!}Hn,weZUa&'!!yGU,kqbiZ&(!Tkc34&VpT}#)`}s(XVvD$&Ti]0*diW:]qYV#0>Tx{S%+hTkKk^g^#a#]W#_T^er',lo}]#oxyo#Q(y,mb`g`#-pZbo#sd^R$h2s+]q[wR$.tutQ$w~pd$^5!gedfS$/xaXd${jTv$n,[(Z~TT`#"),
(rowData% "w5Z,y:{Gd%P$S:!#g;[-g*T:^Cd*z<Q(X#h;z#x'_>b*w${<e#b1r?v)l4`>c*v$VA#'s?(%jB%'WA2%}C*+kB&(bET#z%~CcK}.uFV*l$cES#{%YHu$)vFEX$W<X/l$j=m&Z0fKt3l-a@q)q4sA/,]Nb)z4`G`)6rH@v#fR#q(c#o6Y,x:VJ{2]<gR#p(b#WJz2[<x:_Cg*jKb2u3mDjKr.aNkKs.bNWDX(lKXDW(!c^Xr%`T]`%u(y<]~fP~$%{jTv$ScRY$!#Wl],&w~pd$tutQ$jN$ZjS`u&'sd^R$pZbo#|)p&_oTpO(oxyo#lo}]#|(j._tfPj#)k^g^#hTkK<d7Xv{P_$*]qYV#diW:&+gSuS#+XVvD`}s(.+aWyi#,Tkc3!.%sin`#-!!gLR+cZcYs&.!Tkc3R)_#gbjkD/U|y2XVvDP$P$TXh}/"),
(rowData% "w5V*c2{Gb,P#[7>o'x5W(i#o8[%i*]7l+d%S:`-e%p8U'~'g;^(Z$T:f*S*z<f)b#h;'`*_>p#^#{<T#`%`>a+x7}CX;f*bEs'Q#~C}$c%uFk,+cEP#u*YHc,OvF~&m/l6|#z3~7P+Y$SJQ)V6c9c*h$u:s)P+TJU2f(v:T.`&Y<e(V(hKh4t#m=c(s&P?n)X9iK]#z=lDU>T'~Er(r)rOyDo$cGj'b/sOk'c/YJX9n/lK]3q?tOdJQ2!Tqzj%[ix|$[$c3Ttj{t##PVhX%W}ek$j'X)e^vbL${jTv$ScRY$x.T'X}omc#%w~pd$~vnv#f2j$y{Szp#&icd]$pZbo#t0x'}o~]m#'ewPz#lo}]#l)r+X]mp[#(a]mh#hTkK=n&ckvz7)]qYV#diW:a+x7wkRSd$,!!X;f*ggf_v$-!Tkc3q*a$gaSmN.`}s(XVvDk-k*yVQXf#/diW:]qYV#c'm.yTkQc#"),
(rowData% "w5Z*}1{Gf,T#[7@m'x5W(i#o8W%g*]7f+d%S:^-c%p8S'|'g;`(Z$T:f*S*z<h)d#h;'d*_>r#^#{<V#d%`>a+|7}CR6U*bE}.Y$~Ck'Z)uFg'>cE.o%YHg,S#vFY&s1l6Q$f3~7w*W$SJt(o5c9]*h$u:o)P+TJz1f(v:V.^&Y<g(Z(hKl4z#m=c(y&P?l)]9iKZ#U>~EY/d#bG[#`2UQ#g0u3mDl;LVQ#m;KYJq8W/lKc3R@WQ#SJx2!Tqzj%[ix|$[$R3kkQZs##PVhX%W}ek$h'V)Vs|SL${jTv$ScRY$n.R'i{^kb#%w~pd$~vnv#b2j$Zdtgp#&icd]$pZbo#v0x'uWXgm#'ewPz#lo}]#n)x+qwk^]#(a]mh#hTkK=r&wSW_8)]qYV#diW:a+|7mW|ed$,!!R6U*TzW}Z$-!Tkc3i4P'k_vPS$.`}s(XVvDs']&Xjz`C/diW:]qYV#](o0s~}cm#"),
(rowData% "w5i$K{G$![7.%x5**o88!]7!2S:.(p8%,g;X#c#T:S#T$z<*Fh;E._>4T#{<|#)r?+T#`>3S#VAEFs?,S#jBp#KWAFE}C/7kB0p#~C:U#l6p$D~7--SJ}$7c93+u:HY$TJ5e$Y<3n#l=u#=hKb#]$XCc#m$kD-m#qOU#Y&lD$!UQ##!uH#!VQ#$!YJh$|#lKc#[$tOV#Z&!!!k$KouVX/#!Tkc36&sz|V$$`}s(XVvD82arps$%diW:]qYV#*2gtTt#&hTkKk^g^#&g%az_Y3'lo}]#oxyo#=R#TaS|'(pZbo#sd^R$j#Lksr|*)tutQ$w~pd$=!yifP%*xaXd${jTv$;/cdaV%+|{ku$PVhX%Kp#a]ig+,Qh~W%Tqzj%!W$}Vuo,-`T]`%X]_|%:U#_Xxr'"),
(rowData% "w5q{%^n&{Gup&ie%[7Tt$W~$x5gIqb&o8uX(Xa#]7St$X~$S:ie&gFp8|s%gX&g;cY$oW(T:he&fFz<au#i]&h;Sc(pG_>^f%ix&{<`u#h]&r?lh$am%`>zo$U|'VA~}&s(s?mh$`m%jBfy&|]&WAkS&rS'bEkJdIcEg_%h{$UCgy&}]&zE~v*jb%nOi|%bK{E}m&iW)qHtp&he%RQ#w$~q%tAeKP|&pOh|%cK^NTR%bw'P?ZV(mS#_NSR%cw'{LUT%~z([<qX&|`'|LVT%P{(jKv])Qk#g9vd$ni'kKw])Rk#XJ~w&m}%r6Wu&m-YJPx&l}%WQ#v$Pr%!!!gm*tX#c_un]N#`}s(Tkc3km%ic#aZvdp5$diW:XVvDqd%a`&w`ycP>%hTkK]qYV#kA}}&gfXjf;&lo}]#a]mh#U[$Xb'ZTVlh?'pZbo#ewPz#rl&we%c}UoW?(tutQ$icd]$n['P=_nwiu<)xaXd$m}vn$hX't_$qXdpu>*|{ku$qiZQ%bf$lf%cfudk7+Qh~W%uTnc%zFpa+Pk~WnQ#-SwTp%}ZeW&kJdIeRdt|'.dooq%_SPY&g_%h{$wwcXc7"),
(rowData% "w5id)Rx'{GWU#ks#[7P2X,x5`)a2o8X3XA]7^={0S:Oa6p8r4Lg;e4Z`$T:lx&d+z<We$sS$h;d4Y`$_>[r#i,{<b2rq#r?[U%yS#`>})np)VAh{$z<s?]U%xS#jBvh#te$WAi{${<uF}P$~v$cEwh#ue$YHaY#pHvFR(u_#l6Yy$Ww#~7_-S;SJ{m$]b$c9k#SBu:my&z,TJW{&PMl=ku$~2~>_j#Vf)zLx`&UT)XCwh#ue$}Evh#te$bG~V$Zh#tHW&xKhR#X[$`=q6|b&Yb&XJVn(yt%iR#W[$a=YJx`&UT)~Ly`&VT)!iTy}%dooq%a_(ml){xZ{xS##Zhlv%`T]`%o*i<]XhP|$$V|Xe%[ix|$U,TP#kx{b}&%RbuR%W}ek$r5]7ullcR%&}ubp$xaXd$Wf&uU$mmdZ|:'yZ~^$tutQ$lw$f-T`ctb0(uok{#pZbo#nS$Yg#en`Qz.)qTXj#lo}]#^|$tl(PeYlgF*mitW#hTkKs*to#TooRg*+i}aFdiW:qc#xx#Zwynu-.!!ui%Y3_XqXX4/~UY'Tkc3c`#T8Zae_W)"),
(rowData% "w5a#l#{G.L[74/x5&8o8B%]71:S:T#u$p8=0g;8FT:=T#z<.P#h;M&_>+>{<9-r?5Z#`>U#`#VAh#4s?6Y#jBI1WA0I}Ch#EkBV$Y%YH-KvFi#Fl6d#V#~7#+SJg#Kc9%+u:k#ATJf#Lv:Q$W%Y<8IhKk#R&m=.CP?a#DiKl#!vAZ#8YC[#k%`N$Q&mDi#FcGh#ElK$Q&bN#R&!!!m#AuvU]*#~UY'Tkc38*]XTk$$Sql8XVvD26qgvu$%W]PJ]qYV#8T%cx_s1&fx]Q#k^g^#'y#szfe+'jdpc#oxyo#AT#u}Wg((n~Su#sd^R$C2ongU&)rjgW$w~pd$j#'Xbc{)*vUzi${jTv$S#GirQx(+zp^{$PVhX%;Y#y}ps(,~[q^%Tqzj%>~%syR]6/hZST&mo]a&]#'VTb{'"),
(rowData% "w5w%t#{G0T#[7*%x5(*o82!]7!0S:,&p8%*g;L4T:Q#]#z<*i#h;K3_>5L{<E1r?d#{#`>h$Y$VA72s?%EjBA&WA6=}C5^#kB>-YH/S#vFT$>l6|%m#~7)+SJV&b#c9-)u:H`#TJ;i#l=>W#~>}$_#zLj%'c@i#U#uA$.qOj#JYC&*lDn#BrOk#ImDT$>cGS$=YJj%'~Lk%(!!!V&AaQPZ7#!Tkc30&yU{j#$^rf.XVvD20yssZ$%b^y?]qYV#(.mSw_#&fx]Q#k^g^#'o#och`*'jdpc#oxyo#CV#X_qu((n~Su#sd^R$Y#<alQt()rjgW$w~pd$|%/y}g~5*vUzi${jTv$;5ig`k%+zp^{$PVhX%-9kuW{$,~[q^%Tqzj%*j#_|g|)/hZST&mo]a&u#7R]_V+"),
(rowData% "w5v(i7{GW,2[7f&y+x5f/r$o8S&P%]7[%W&S:S3x&p8S$v,g;l&y#T:`&`/z<|&Oh;m&x#_>&x.{<}&P#r?X#U-`>{5b&VAi%Y&s?X)]#WAa=s+uFa)X3YH_#i&vFQ$V#~7s)p'b9X(w)SJz/U$a@`*y+sAx@h'yLZI`&`G^'^4rHy*x&SQ#j%X9o6_6t4VJ^-}5TQ#~*W#WJh#[7x:e7Z4hR#z5R%iR#{5Q%R?~5]3}L&Y0YJs<e%~L^Ik4WQ#k.~7!PVhX%W}ek$~2y7P[Ybv$#{jTv$ScRY$|3V)oVnZ}#$w~pd$~vnv#`)W#{ffqD%sd^R$z[[e#W5p1kS_qh$&ewPz#lo}]#|*f-Zly}f#'a]mh#hTkK1x$k_se/(]qYV#diW:R'x-VqxY_#)XVvD`}s(T7h1Vh[]o$*Tkc3!q,|$RT`|X#+!!a=s+P~VgR%.diW:]qYV#a)X3}tQZz#/hTkKa]mh#Co'{Pgm<"),
(rowData% "w5P^+rt#{G$$S:Pc#R]%g;]V#w;T:S4ch%z<c5c@h;fBZ'_>fZ#Rj${<dZ#d:r?p{#Ph$`>d~%hk#VAr`#w9s?hKtc#jB`j#TNWAzZ#~i&}Cdw#|Z#kBaj#SNbEY,r2~Cq@WAuF%%cETU$bj#YH##vF&&W<t5QAj=RG|'fK[3PGa@Zw$YT#sAok$XQ&yLxc'|{$jDsW#V{#|Exy#V{#pOVC[w%o6~]+st#gR#P^+rt#x:zOdt(jKaQ&oIhR#dQ%uz'kKSo%no#R?{Y'hN}Lvj#Xn$jR#j[(QV&~Lq}(u/tOUC]w%!!!R^+pt#T|XopQ#%diW:]qYV#Pc#R]%agYQk2&rUeAk^g^#XDZS&]c{Q`5'vpwR#oxyo#S/mEuX^Xx%(z[[e#sd^R$ze$mP$gxcXw0)~vnv#w~pd$U{'gLPayp}=*ScRY${jTv$[[$|JP{Zz]-+W}ek$PVhX%[u$zk%w|uyY7,[ix|$Tqzj%S/QY${ba{`,-`T]`%X]_|%g6zQ#_nY`^'.dooq%]wq_&PU$fj#aYrtZ./hZST&muff&$$sdn%"),
(rowData% "w5[/g;{Gh1q#[7,a#x5d$7o8[#V#]7+`#S:b##p8!U#g;b1W(T:^&`?z<h,d1h;e-r6VA!#jBNf%WAsLP*}Cc%^%kBMg%bEc'^#~Cb%_%uFq.m=cEb'_#YHu#q(vFj&u$b9]#!t:/}<SJM|<u:P(e$X<}%{<gK|+`?l=i,e1zLh,d1aGU*b@sHs/b*TQ#l'uHp6q1~:WJN}<UQ#n2|#}Li,e1wArL|)iR#ZBf)WQ#]8vFlK}+a?jR#YBg)!ZWb}$W}ek$t>X=R^dn[&#{jTv$ScRY$Y$Je^PU-$w~pd$~vnv#f#+axt|(%sd^R$z[[e#b#W#VQqe*&oxyo#lo}]#p5hEiuYxa&'k^g^#hTkKLWFy[b{y%*Tkc3!!#Wl],+!!qMi&RsRfy&,!Tkc3e$*cUmZ--U|y2XVvDP$P$TXh}/.Yh^D]qYV#_){>sggeY%/^SqU#a]mh#t$g+mdWwR#"),
(rowData% "w5l+p2{Gq)z0[7x$h#x5i*t1o8b#`$]7e%8S:<x#p8q#]#g;s$U,T:i.k-z<X,z+h;r$V,_>_1r%{<W,{+r?T7}A`>^1s%VAq%V1s?x-w'bEt#},~CS1f+uFt-Z(cEu#|,YHx*r#vF]$S*l6}/k)~7;R#SJb/l*c9/T#u:S/p+TJc/m*b@Y+tG^NZ+uGaGi+y#sHt$w+TQ#r(p-tH}%w(p6x.{:UQ#{*rAwAp%U1mDT1g+aNb-o'WQ#W$eMbNX$dM!k^g^#fx]Q#z#lAuiWvf%#]qYV#b^y?o'^3q|TU{#$XVvD^rf.R$x#]ll_/%Tkc3!]$=ZY`l-&!!]1e#sPScq#'~UY'Tkc3e),]ezfC(Sql8XVvDV'X(i~thJ)W]PJ]qYV#u'qEPd{h}%*[wc[#a]mh#W*}6X}dif$-tutQ$yZ~^$x2g#eg|fx#.xaXd$}ubp$~+r&XdawY#/|{ku$RbuR%l(v+ghps^#"),
(rowData% "[7~&x&x5e+5o8n#S(]7P'y&S:cLj+p8o#T(g;g#p#T:Z%}$z<g$Ih;MX$_>s$u#{<r#a#r?Z'V(`>~'](VAk'P*s?j,;jB~,y1WAj'~)}C^(R&kBv'S'bE`(g)~CU1t8uFd+6cEa(f)t:x&o'W<97fKc'W'k=C7}>V(p&gKb'X'~>x$`%b@a'j'zLf${*XCw2t,kDe7s4_N[H|)bGe+5p6d+6y:rJNiR#sJM~Lg$z*bN]H})jR#rJN#XVvDSql8e&^'kwayD$Tkc3~UY'a%Y#{[n}3%!!RNf%Tf[[{&&!Tkc3q&]#sU^S:'^rf.XVvDi#_#i]|n+(b^y?]qYV#P#V%V|}x1)fx]Q#k^g^#Ec.usSoa#*jdpc#oxyo#~&e)}ypYO+n~Su#sd^R$j2y)R_YjP$,rjgW$w~pd$U.Q#R^Xe`#-vUzi${jTv$f7^1eeVUz$.zp^{$PVhX%S%Q)PcjtH"),
(rowData% "w5{#Y${G{$R%[7:1x5(>o8L%]75@S:]#q$p8E2g;DJT:Kc#z<@P#h;Y#'_>h#R${<?Or?Au#`>S$~#VA~$&s?Bt#jBf#2WA6n$}C^#OkBg#1bEHY%~Cm#%l6Q$m#~7%/SJV$^#c9'-u:]$Q#TJU$_#v:l$Q%Y<8ChKV$u%kD/T#}Er%*_NR&[#~E{$R%tHz$Q%wAk$k$aNQ&]#}Lg#v%lKU$t%S?m%#~Lf#w%!!!w&Hefbu:#~UY'Tkc3@.w_{h%$Sql8XVvD8<PTmr%%W]PJ]qYV#8R%choi1&fx]Q#k^g^#)]$cS|c-'jdpc#oxyo#;Jq]~Y'(n~Su#sd^R$W$R#XhmW.)rjgW$w~pd$t$+]WzR0*vUzi${jTv$^$p#{pac0+zp^{$PVhX%Q#^$yjos.,~[q^%Tqzj%*`#Xylw(-SwTp%X]_|%e$^%u_Vp6"),
(rowData% "[7S,w/x5[0S7o8v2a)]7c*b2S:S9W=p8P1h+g;W%d$T:e&f'z<h$Y%h;w&4_>q$S'{<i$Z%r?XAU4`>g=k5VA27s?:FjBB#WA18}C:8kB32bEP:c/~CrBm>uFw&PDcE~9b/l6e+z.~7q#k$SJU-a,c9w#X$u:|.X*TJV-`,v:mAg:Y<n#R$hK|?h<XC//kDZBS?_NzAc?bGv&~Cp6w&PDkK}?i<R?W@f0}L,Q.f@pAa3bN{Ab?~L+R.#sd^R$d}YP$`:[)T[lew$$oxyo#`cvm#d*Q+RWggb#%k^g^#[wc[#S*pFP]f{X&&]qYV#W]PJ]#z)XTidJ'XVvDSql8_$v$RxYb4(Tkc3~UY'Z'x#oTh}=)!!o]#e#{mY^j(*~UY'Tkc3J0}Yjn&+Sql8XVvD26qgvu$,W]PJ]qYV#(HebQZ&-[wc[#k^g^#r*PLTujWu&.`cvm#oxyo#W5m6Zr{hV%")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo320
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo336
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#!#$d#%d#&d#'d#(d#)d#*d#+,-d#f#.i#s+/0dFq#t#w#z#}#Q$")
private noncomputable def path1 := certify_kernel% (routeData% "!4!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)uUZfo3k[`xT$|[`xT$!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?0Z?Z?Z?Z?12e#3d#^FXFXF")
private noncomputable def path2 := certify_kernel% (routeData% "&2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8rY`xT$V#g#h#|[`xT$_]`xT$p]`xT$k[`xT$!#$d#%d#&d#'d#(d#)d#*+,-W;k#n#q#t#./0s+e#g#1y#V-V-")
private noncomputable def path3 := certify_kernel% (routeData% "-0mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6TZ`xT$fZ`xT$wZ`xT$TiSRY)S&!#$%&'()d#f#h#j#l#n#p#*]8]8]8+,-q2e#g#.m#V-V-cFXFXFXF/")
def fs : List Pattern := [[[11,12,13],[0,14,19],[11,19,18],[14,3,15],[9,18,17],[7,17,16],[5,16,15]],
[[10,11,12],[0,14,19],[12,19,18],[14,3,15],[9,18,17],[7,17,16],[5,16,15]],
[[9,10,11],[0,14,19],[14,3,15],[9,18,17],[7,17,16],[5,16,15],[12,19,18]],
[[0,1,14],[6,7,16],[8,9,18],[12,0,19],[14,3,15],[18,11,19],[15,5,16]],
[[8,9,10],[0,14,19],[14,3,15],[10,18,17],[7,17,16],[5,16,15],[12,19,18]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,18],[11,13,19],[10,19,18],[14,15,16]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,10],[10,11,18],[12,13,18],[14,15,16]],
[[0,1,14],[2,3,14],[7,8,17],[8,9,17],[13,0,19],[11,13,19],[18,19,17]],
[[0,1,14],[1,2,14],[4,5,15],[12,13,0],[14,3,15],[11,19,20],[14,15,20]],
[[3,4,15],[4,5,15],[7,8,17],[8,9,17],[12,13,0],[0,14,20],[15,17,20]],
[[6,7,16],[8,9,17],[10,11,17],[12,13,19],[0,14,19],[14,3,20],[16,17,20]],
[[0,1,14],[2,3,14],[3,4,15],[6,7,16],[10,12,19],[15,6,16],[16,17,19]],
[[0,1,14],[2,3,14],[3,4,15],[11,13,18],[15,6,16],[10,18,17],[8,17,16]],
[[2,3,14],[3,4,15],[9,10,17],[11,13,19],[0,14,19],[15,6,16],[16,8,17]],
[[2,3,14],[3,4,15],[12,13,19],[9,11,17],[0,14,19],[15,6,16],[8,17,16]],
[[0,1,14],[7,8,16],[9,10,18],[12,0,19],[14,3,15],[5,16,15],[11,19,18]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path4,
DiskCover.Shared.path23,
path0,
DiskCover.Shared.path3,
DiskCover.Shared.path24,
DiskCover.Shared.path4,
path1,
DiskCover.Shared.path42,
DiskCover.Shared.path30,
DiskCover.Shared.path43,
path2,
DiskCover.Shared.path40,
DiskCover.Shared.path17,
path3,
DiskCover.Shared.path16,
DiskCover.Shared.path44]
private noncomputable def db : List (List Row) := [(rowData% "w5o%U#{GBF[7&'x5,,o8*%]7%(S:04p8)&g;Z#8T:d#R%z<,R$h;Y#7_>.c#{<z#=r?`#]#`>-b#VAOLs?3z#jBl#7WAP#K}CY#/kBc#b#bE,Y$~CZ#0zEBFpHAEm6x%LTJ]%x$RQ#>}#|EKe#SQ#=|#pOi#:VJ[%y$w:V#d%iKV$<YC,y#rOh#9`N_#`#e@s#@aN^#a#}L5~#p=q#d#~L6P$lKU$;!!!a&1P~a`8#!Tkc30&yU{j#$^rf.XVvD&$ur|4%b^y?]qYV#(8cs^a$&fx]Q#k^g^#+i%g[]v3'jdpc#oxyo#Ok#_qS`+(n~Su#sd^R$n#F}S^Z+)rjgW$w~pd$l#'o`^V**vUzi${jTv$b#Oqqjn*+zp^{$PVhX%=b#TfWo),~[q^%Tqzj%*p#gh|k*-SwTp%X]_|%e#z#{iRS."),
(rowData% "w5k%[#{G*>[7&)x5,.o8*%]7%*S:26p8)&g;]#:T:f#}$z<(Z$h;[#9_>.i#{<~#Ar?l#a#`>-h#VAS#Ns?5Q$jBt#AWAT#M}CQ#GkB_#h#YH)=vFu$)hDR#H^GQ#Gm6t%P#TJc%r$RQ#4s#`Gr#P#SQ#3r#pOV$DVJb%s$w:V#b%iK]$@YC8Z$rOU$C`No#f#e@R$BaNn#g#}L3W$p=y#h#~L4X$lK[$?!!!s%?XriY5#!Tkc30&yU{j#$^rf.XVvD&&_Sr<%b^y?]qYV#*:VhXo$&fx]Q#k^g^#+g%RaSl3'jdpc#oxyo#U#q#eqo],(n~Su#sd^R$r#H]~{q+)rjgW$w~pd$x#)o|hf+*vUzi${jTv$h#S#gYWe++zp^{$PVhX%An#wpiP+,~[q^%Tqzj%.`$}c[{-/hZST&mo]a&m$Ec[Pl/"),
(rowData% "w5h#Q%{G_#9[7)%x503o8%']7*&S:,+p8&(g;,CT:e%V#z<o#/h;+D_>X#5{<-k#r?g#]#`>W#6VAX#Ns?t#@jBW#u$WAW#MuFQ$>cE5t#YH^#:vF([$UC5t#zE6u#m6Z#e%TJ`%t$RQ#V$?UJa%u$v:n%KhK0x#XCm#OqO+_$_Nb#^#d@0z#`Nc#_#|Lp#>o=b#[#}Lq#=kK/y#dG{#o#WQ#U$@tO,^$!k^g^#fx]Q#+j%kd[Q4#]qYV#b^y?(7cs^a$$XVvD^rf.&#ur|4%Tkc3!0%yU{j#&!!o%4{i~s4'~UY'Tkc3e#6am]g)(Sql8XVvDLV#VUh_))W]PJ]qYV#0q#Rppo**[wc[#a]mh#=m#X|mo*+`cvm#ewPz#`$w#Zwu~0.xaXd$}ubp$f$W#}mdw//|{ku$RbuR%W#r#wQYl,"),
(rowData% "[7/c#x5Q&4o89X#]7=^#S:z#&p8:W#g;b#.T:<`$z<W#[#h;c#-_>CW#{<T$5r?(K`>H>VAm%W$s?s#]$WA!$}C$!kB!$bE((~C#!uFZ#i$cEh#V$l6>S%~7L%SJh#X%}>%<a@x#`#yL}#FtAl%V$WC!#pOm%S$aGY#h$o6e%q$TQ#Y$)WJi#W%x:a#]$jKx$LsOl%T$PFc#[$VQ#Z$*lKy$Kp=Kq#~L|#E#m}vn$himb$`&u#]qcp9$icd]$d}YP$U#'w[Wr'%ewPz#`cvm#b#S#wQnz*&a]mh#[wc[#GS$snl_-']qYV#W]PJ,h#gukr)(XVvDSql8a#l#m[zk,)Tkc3~UY'N/Xp[Q'*!!a'&Pjof=+!Tkc3!$Wl],,^rf.XVvD$$oia/-b^y?]qYV#&(w|]@.fx]Q#k^g^#/o&Xurh9"),
(rowData% "w5g%U#{G,D[7&'x5,,o8*%]7%(S:06p8)&g;]#:T:f#}$z<(V$h;[#9_>.i#{<~#?r?n#a#`>-h#VAl#:s?9Q$bEY#5~Cq#d$uF-l#cEZ#6YH+CvFq#.rAm#9hDl#:m6p%LTJc%r$RQ#0w#UJb%s$v:X#b%hKZ$@kD%{#qOr#7_Nw#d#d@X$B`Nv#e#|L1U$o=y#f#}L2V$kKY$?dGd#a#WQ#/v#tOs#8!!!q%3RV]~4#!Tkc30&yU{j#$^rf.XVvD&$ur|4%b^y?]qYV#(:Vzdi$&fx]Q#k^g^#+g%RaSl3'jdpc#oxyo#U#m#mUwy+(n~Su#sd^R$r#Jgjut+)rjgW$w~pd$z#)uYsp+*vUzi${jTv$U$h#qpvY/-`T]`%eifl%8x$}o{o0.dooq%iTy}%NW#gg}m)/hZST&mo]a&g#7un`u)"),
(rowData% "w5{%p#{GZ#V#[7(%x5&(o80!]7!.S:*&p8%(g;H2T:M]#z<*_#h;G1_>3F{<A-r?3o#`>n$z#VAj#Js?4n#jB=&WA2A}C?1kBD1bE+?~CD#l6~%k#~7')SJV&b#c9+'u:F`#TJ;g#l=:Q#~>R%V#zLj%%uAZ#)XC'.qOS#%~E,@tHY#U#UQ#P#8mD%4VQ#O7sOT#&YJj%%~Lk%&!!!V';al^a<#!Tkc3,$y|fS#$^rf.XVvD0.q[u{#%b^y?]qYV#&,ovvT#&fx]Q#k^g^#'m#Zh_U*'jdpc#oxyo#?NPYkw'(n~Su#sd^R$S#:k[vS()rjgW$w~pd$Q%-avPd1*vUzi${jTv$W#EwUgS)+zp^{$PVhX%-=}m``%,~[q^%Tqzj%&A]ldi%-SwTp%X]_|%:Aujwb&"),
(rowData% "w5w%t#{Ga#e#[7*%x5(*o82!]7!0S:*&p8%*g;L4T:O]#z<,i#h;K3_>5J{<E1r?;{#`>j$W$VA[$Bs?<z#}C#!bE5+~CDf#uF-3cE:&YH&1vF0,l6|%m#~7)+SJV&b#c9-)u:H`#TJ;i#l=<W#~>P%_#zLj%'uA]$AkD[$BlDk#F~E%(rOf#KcG#*uHd#S#sOg#LYJj%'~Lk%(!!!X'1gXkk<#!Tkc30&yU{j#$^rf.XVvD20yssZ$%b^y?]qYV#&.k[T`#&fx]Q#k^g^#%o#m`g`*'jdpc#oxyo#AV#svfn((n~Su#sd^R$Y#:Zm}m()rjgW$w~pd$U%-asuw1*vUzi${jTv$p#Y#w|bi,,Qh~W%Tqzj%#!Wl],-`T]`%eifl%0p#Rppo*.dooq%iTy}%./k^uP$/hZST&mo]a&4'}f_S$"),
(rowData% "w5[,l3{G{)z5[7v$f#x5u*n2o8`#[$]7a%8S::v#p8o#Z#g;q$|+T:T-g,z<c,U,h;p$}+_>o1v%{<b,V,r?k7RB`>n1w%VA_%V+s?d*T&jBT#s*WAx,S#}CU#w,kBh*f+bE~2V&~CV#v,l6e.m(~79P#SJz-l)c9/R#u:l-n*TJ{-m)b@U/UFtAT*z%^NR'RJuA9U&XCe)D_Nz(c%tH!$p6|,o=UQ#},p=PFP3U&uHz)y5VQ#S+r1WQ#x#eMbNy#dM!k^g^#fx]Q#`$hGqfurU&#]qYV#b^y?}'U4ywe_P$$XVvD^rf.P$t#TWd|.%Tkc3!X$=ggpW-&!!u/:_}sui#'~UY'Tkc3q))gmTmC(Sql8XVvD]'_(RhpdK)W]PJ]qYV#{'yEXp~c~%*[wc[#a]mh#U'Z/qUcjj#+`cvm#ewPz#t+o)iR{na#,d}YP$icd]$n+a#uZ`WS#-himb$m}vn$x1p(s^qzy#"),
(rowData% "w5!#[7sb#{Ix5f:T[$o8}@]F]7fP#]7S:U6u]$p8le#|5g;de#kU$T:xt$jS#z<b?P3h;[HWG_>Q-}-{<Qj&xc'r?v.w%`>R-|-VAr,l$s?w.v%jBh(`(WAs,m$}CIW%kBi(a(bETd)xi$~CJX%uF_W$[Z#cEmQ$ya$l6vm#tP#~7m)~ASJZf#uq#P8x:W?c9oE^2TJt,gOY<q]$b_#l=eX'yQ'hKUf)fr%aG^W$]Z#o6_W$[Z#WJz_$^;x:PZ%YY#jKSKis#PFpe+P*iR#qe+~)YJgT#|V$lKZa*}}#jR#pe+P*!X]_|%`T]`%!#Wl],#yoQu%~[q^%]IPU%_bxsl1$uTnc%zp^{$h1i[#}x]_](%qiZQ%vUzi$ry#ww#kcPYt.&m}vn$rjgW$^Z&PR#k[}rR7'icd]$n~Su#nf#W6mv_pd)(ewPz#jdpc#Su&zV'_SkVQD)a]mh#fx]Q#t#U*kdw]J*]qYV#b^y?T$d(wyQrB+XVvD^rf.Z&r%PTv[=,Tkc3!o'X%ui_s2-!!}d)pf$wqkkXH.!Tkc3{X&mV#qza}i7"),
(rowData% "w5$![74d#x5_Em%o8w#t#]73e#S:c0Z+p8v#u#g;i'u'T:b$m%z<k%u(h;x's%_>Z'k+{<v//r?x+P0`>Y'j+VAQ,X&s?~&x)jBS*'WAQ%t,}Cb)o#kBP#U;bE^(W$~Cc)n#uFp#p(cE_(X$t:~-v.W<P%h&fKP+a3X<n$~&k=],f(gKl)g-b@y0U(tAT&g(^N|41uAP+(XCT)];_NS2b;bGq#q(p6p#p(q6nCT%iR#oCS%lKb#v>bNREs;jR#nCT%!Tkc3!$!mZx*#!!qEX$RZqa~%$!Tkc3e#1gYee'%^rf.XVvDk.P-RvWrs#&b^y?]qYV#V%c+}R`vQ#'fx]Q#a]mh#^$i,RgfUV#(jdpc#ewPz#l*]+oU|X`#)n~Su#icd]$S1e&iYVPo#*rjgW$m}vn$Q1p%]hc|m#+vUzi$qiZQ%U-z,ZQ[dn#,zp^{$uTnc%b(f9cXnqj$-~[q^%yoQu%T#v%ovtX5.SwTp%}ZeW&m&h&TpwXA"),
(rowData% "w5t&z.{GX'z$S:$$g;(9T:XM}&z<o#n#h;':_>R(Z${<n#o#r?e$R$`>f#m#VA^#V9s?Q({#jB'e#WAS#(}C|#R%kB~$S#bEY#F~CU#U#uFx+c'cEj8h:YHW&6vFy#j&|>j&v%`@m%|%xLNu)sAc$[9VCV%1]Nh'm9jDT%z#|Eu9s9^Nx<v7aGP*GsHOg$TQ#~(n#p6u&{.WJt-j0UQ#P)o#XJu-k0y:YM~&iR#eAj+~LMt)bNcBt#jR#dAk+!k^g^#hTkK4v1cVZ]q#%Tkc3!$$sdn%&!!_Me&ydlew&'!Tkc3i#U#u[_u%(U|y2XVvDc&y%gmz_>)Yh^D]qYV#No%{jym4*^SqU#a]mh#`)R;}xuPv$+lo}]#ewPz#Y#k#_gS]+,pZbo#icd]$|&}#ytdy:-tutQ$m}vn$`$1gQZR-.xaXd${jTv$dBU5}PfXR&/|{ku$PVhX%^$U&oyXb9"),
(rowData% "w5e#f#{G.N[7.)x5&0o88%]7+2S:>Z#p83,g;BBT:EX#z<<Jh;Q#)_>r#}#{<;Ir?GT#`>n#[#VAS#Ns?'v#jBb#.WAT#M}CU#S$kBc#-YH-MvFa&&l6h#X#~7#)SJk#Oc9%'u:o#ITJj#P#v:f#h#Y<29hKV#R$P?>Cc@ND{Lj#!lDV#T$bG`&%UQ#Z%~#kKU#Q$R?u$$}Ln#P$~LZ%~#WQ#Y%P$!!!q#9RPpq*#~UY'Tkc32({fQy#$Sql8XVvD..RQvv#%W]PJ]qYV#,e#eT]_)&fx]Q#k^g^#%y#uy]d+'jdpc#oxyo#7Bmyp[&(n~Su#sd^R$^$T#_wUx.)rjgW$w~pd$f$)oiyg.*vUzi${jTv$Y#Ic}_j)+zp^{$PVhX%/AirSw%,~[q^%Tqzj%.`$}c[{-/hZST&mo]a&T&Iupda6"),
(rowData% "w5R$[${Gy$s$[781x5(<o8H']73@S:]#u$p8C2g;DHT:Ic#z<>Lh;W#'_>^#w#{<=Kr??q#`>S$|#VAn$0s?@p#jBp#4WA>x$}Cf#b#kBq#3bE7t#~CZ$;l6W$q#~7%/SJ]$b#c9%+u:a$W#TJ[$c#v:r$~$Y<6AhK_$q%}E8u#sHx$r$qOc$NjK^$p%Q?c%(|LS#k%mDC}#sOb$MaNV%OxAR$k$bNU%P#~LT#j%!!!{&8qn{Z;#~UY'Tkc3>,oZP]%$Sql8XVvD6:uknd%%W]PJ]qYV#:V%iT^P2&fx]Q#k^g^#'Z$ZxfY-'jdpc#oxyo#;FuSqw&(n~Su#sd^R$z#La{Vq,)rjgW$w~pd$r$-ai|x/*vUzi${jTv$~#b#itc].+zp^{$PVhX%S#f$oTon/,~[q^%Tqzj%,t#o^_R+-SwTp%X]_|%s#`$Xrcr0"),
(rowData% "w5T$D{G/k#[7R#*x5IZ#o8@V#]7Q#)S:p#e$p8U#5g;1a#T:x$!z<9X#h;=`#_>S$#{<:W#r?j#0`>>t$VA[#b#s?k#/jBI^#WAc$;}C(S#kBN@bEZ%r$~CP$m$b98At:o%g#SJU&Eu:Lz%X<N!gKx#{%WC%@jDU$h#^NZ$J}EY%s$sH0j#TQ#{$W#p6Y#|#WJV&FUQ#z$X#kKy#z%R?g#w$}L`%T#~La%S#xAU#}#bNY$I!X]_|%SwTp%u#_$saro0#Tqzj%~[q^%*c#kXxR)$PVhX%zp^{$3N_}eX'%{jTv$vUzi$v$P$Zd`f3&m}vn$himb$Y%a#s^zl3'icd]$d}YP$U#)Vpns'(ewPz#`cvm#j#Y#wyx~+)a]mh#[wc[#Mf$w~ec/*]qYV#W]PJ0p#Rppo*+XVvDSql8i#x#{ToV.,Tkc3~UY'T#5Tyxx'-!!Z''mtwu<"),
(rowData% "w5V$>{G?X#[7R#(x5GV#o8BP#]7Q#'S:l#k$p8S#3g;-_#T:p$&z<7X#h;?[#_>U$!{<8W#r?j#2`>8v$VA`#d#s?k#1jB7r#WA_$AuF]$j$cE{$q$YHF;vF*Lb94=t:g%_#SJx%Au:H|%X<L#gKr#P&`Gd$o#rH'=SQ#k$Q#XC8s#}Ez$p$_Ne$Np6^#r#WJy%BUQ#j$R#kKs#~%R?o#w$}Lb%X#xAMV$bNd$M~Lc%W#!iTy}%dooq%g#u#ignp-#eifl%`T]`%,]#uphe($a}RZ%[ix|$1J_dSr&%]cow$W}ek$p$X$X~^e3&}ubp$xaXd$|$c#ok}f2'yZ~^$tutQ$U#%Txqq'(uok{#pZbo#n#W#T]eZ,)qTXj#lo}]#S#f$oTon/*mitW#hTkK,t#o^_R++i}aFdiW:w#d$]}da1.!!X'(gXkk</~UY'Tkc3N2iaXV'"),
(rowData% "[7Mot$x5xm(k}#o8Y9oe$]7hr#l[$S:xQ&VEp8Z9ne$g;tg$yT#T:t-[X'z<[{$Qs'h;ug$xT#_>f.l'{<a;zCr?^%p/`>g.m'VAV'h*s?u*q&jBie$Qz%WA}Y*mm&}Ckl#p]#kBk%ey#bEZV%f)~CSk#_R$uF]r%]T&cEpv$mf#l6i#|U(~7gs#Q:SJ~t#Po(a@f'P+sAS`*Se&yLke*T[&WCSi$mP$jDf#lEpOkj$~Z#aG[r%[T&o6al(cW&TQ#Sy$U%WJPu#~n(x:o^&Vd&jKnS(yZ$o={a$}f(}Lje*S[&kKoS(xZ$QFh0U_#WQ#Ty$V%tOjj$P[##{jTv$vUzi$vn(Zs&V~^_ZK$w~pd$rjgW$rZ$R+utcj_-%sd^R$n~Su#ni%hp#_{Sgt5&oxyo#jdpc#js$bS&{etav:'k^g^#fx]Q#f5zw(_QejmD(]qYV#b^y?y.hIPU]Ub&)XVvD^rf.X+S*ThiX^#*Tkc3!{/v%qrkfj#+!!go,kCcehhtX#,~UY'Tkc3Vp#s=]{xq~*-Sql8XVvDVk#wy#o{psb..W]PJ]qYV#kKyj'_pmde>")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo336
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo352
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "(1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6Z$[$wZ`xT$k[`xT$|[`xT$Y[`xT$!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+,-./y9p#s#f#h#0k#i.")
private noncomputable def path1 := certify_kernel% (routeData% "#03aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$p]`xT$_xxTf6_]`xT$!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;-.d#/g#}(")
private noncomputable def path2 := certify_kernel% (routeData% "+0TiSRY)TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$`%!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#.j#V-V-cFXFXF/rCu#x#{#")
private noncomputable def path3 := certify_kernel% (routeData% "*3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$uUZfo3k[`xT$|[`xT$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.j#V-V-cFXFXFXF/0cC12d#dI{#~#")
private noncomputable def path4 := certify_kernel% (routeData% "(0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#(d#)d#*d#+,-]8e#g#.j#V-V-cFXF/TEt#w#z#}#")
private noncomputable def path5 := certify_kernel% (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)`%a%!#$%&'d#f#h#j#l#()d#*d#+d#,d#w=w=w=-./w=e#g#0m#V-V-}K12jFw#z#")
private noncomputable def path6 := certify_kernel% (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$`%!#$%&'d#f#h#j#l#()d#*d#+d#,d#-h#Z?Z?./0Z?e#g#1j#V-V-aMVM2_Iz#}#")
private noncomputable def path7 := certify_kernel% (routeData% "*4TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6}$~$k[`xT$p]`xT$|[`xT$_]`xT$!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-n#V-V-V-cCcCcC./01`4d#2g#3d#")
private noncomputable def path10 := certify_kernel% (routeData% ")3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$VVZfo3l$p]`xT$_xxTf6pkSRY)!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#.n#V-V-V-XFXF/p.w#z#01g5e#2}(eP#")
def fs : List Pattern := [[[0,1,14],[8,9,17],[13,0,19],[10,12,19],[14,3,15],[15,5,16],[16,7,17]],
[[10,11,18],[8,10,17],[18,13,19],[0,14,19],[14,3,15],[7,17,16],[5,16,15]],
[[0,1,14],[4,5,15],[6,7,17],[12,0,19],[14,3,15],[17,9,18],[11,19,18]],
[[0,1,14],[4,5,15],[6,7,17],[12,0,19],[14,3,15],[10,19,18],[8,18,17]],
[[0,14,20],[14,3,15],[12,20,18],[12,18,10],[9,18,17],[7,17,16],[5,16,15]],
[[0,1,14],[2,3,14],[4,5,15],[5,6,16],[7,8,16],[12,0,19],[14,15,19]],
[[0,1,14],[4,5,15],[13,0,20],[6,8,16],[14,3,15],[5,16,15],[14,15,20]],
[[0,1,14],[2,3,14],[4,5,15],[8,9,10],[10,11,18],[18,13,19],[14,15,19]],
[[2,3,14],[3,4,15],[9,10,19],[11,13,20],[0,14,20],[11,20,19],[20,14,15]],
[[0,1,14],[1,2,14],[5,6,15],[9,10,18],[10,11,18],[14,3,15],[14,15,18]],
[[0,1,14],[7,8,16],[9,10,18],[12,0,19],[14,3,15],[15,6,16],[11,19,18]],
[[0,1,14],[5,6,15],[7,8,17],[12,0,19],[14,3,15],[11,19,18],[9,18,17]],
[[0,1,14],[4,5,15],[6,7,17],[12,0,19],[14,3,15],[8,18,17],[18,11,19]],
[[0,1,14],[4,5,15],[7,8,17],[9,10,17],[10,11,12],[12,13,0],[14,3,15]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path45,
DiskCover.Shared.path24,
path0,
path1,
DiskCover.Shared.path23,
DiskCover.Shared.path44,
path2,
path3,
path4,
path5,
path6,
DiskCover.Shared.path46,
path7,
path10]
private noncomputable def db : List (List Row) := [(rowData% "w5Jc${G;0[7LP#x5W#R$o8BT#]7b#)S:b#T$p8AS#g;Cw#T:Q$U$z<t$.h;Dv#_>x#4{<F|$r?l#h#`>y#3VAOf#s?i$5jB*[#WAT#F}CP%h$kBT${$YH@#vF'Dl6n$z$~78GSJX$s%sA%BVC[$n#]Na$NrH%-n6}$h#SQ#x$u#kD~$i$aG(CTQ#y$t#WJW$r%x:e%$jK[#q%kK]#p%o=P$q$}L[%P#~L]%Of@K}#bN`$M!Tqzj%~[q^%0q$qUvp/#uTnc%Qh~W%-R%km[g1$qiZQ%|{ku$ALZdQu'%m}vn$xaXd$S$P#{}Up-&icd]$tutQ$t$/kxeX0'ewPz#pZbo#Q$j#T[WQ/(a]mh#lo}]#S#j$ZqPU0)]qYV#hTkK.z#aXTu+*XVvDdiW:i#z#{Srb.+Tkc3`}s(]#7sgSw(,!!T'4ZPQV</diW:i}aF:Bujwb&"),
(rowData% "w5iF`3{Gu1c2[7*+x5*0o80']7),S:BP#p8/(g;i-T'T:n/y>z<Nq6h;h-S'_>i$i0{<n5b(r?p.Z/`>h$h0VAv8T%s?h#f6bEb)S&~Cm.Q>uF~&j'cEw*LYHX$U*vFP'k'hDw4e,zEd#X%nOb3l/sAw8S%iDdAm3]Nm*h0pOc3m/rH|3[*SQ#<`'o6pFR3VJ]Gb8TQ#;a'WJ[Gc8x:}.x?jK_:g)e@Z0])aNl*i0}Ll't7p=q4^0~Lm'u7lK^:f)!!!_V#Myh[pw'#!Tkc32&ie[t#$^rf.XVvD(&P[{B%b^y?]qYV#4V#Xqns'&fx]Q#k^g^#U$}Cu_`qr%'jdpc#oxyo#j,m1g]aUS$(n~Su#sd^R$U3V*RWcpS$)rjgW$w~pd$Y1^#{RTSp#*vUzi${jTv$`:b3R_hP^%-`T]`%eifl%Z'UBoY~^k%.dooq%iTy}%w%n&}q_b@/hZST&mo]a&X)j$]^^eH"),
(rowData% "[7S-e&x5Q9`Ao8W,m#]7s(`,S:Y*b,p8X,l#g;S(h,T:y4x&z<o#[*h;Z)R'_>XG^7{<u5X9r?D3`>6DVAR#7s?/V#jBT$m$WAQ#8}CP.m'kBv/R:bEc$u5~C~-l'uFp/T=cEv6l,l6y>r-~7a&{'SJYCw'X<U#g'k=d7z0gKk8e+~>lGk6b@5C^NRHv5aGq/S=o6v'TMTQ#x)~1WJZCv'x:n,]1jKj8d+aNQHw5ZCs-n<sO_<w(QFe4W+WQ#y)P2tO^<v(#ewPz#`cvm#UDz<iUcbt&$a]mh#[wc[#d%r*e||aQ#%]qYV#W]PJ}#~-}qpa`#&XVvDSql8u.b1mfg~X$'Tkc3~UY'y*Y%knslQ#(!!}Z#y#wmika()!Tkc3X#2g{bQ(*^rf.XVvDD@__ft&+b^y?]qYV#R#T%Rlwq1,fx]Q#k^g^#v#o?{d}|[%-jdpc#oxyo#l+X0Xjicy#.n~Su#sd^R$hDg2}TYSY&"),
(rowData% "[749x5]&Fo865]7$>S:N*p856g;L4T:EHz<6Fh;C!_>&e${<Y$Er?/J`>?EVAf#>s?![#jBK4WA,b#}CW#n$kBL3bE#!~C$#uF!#cE$!l6Og#~75%SJe#b#X<)3k=u#!gKl#4~><n#b@04^NI]#aG!$o6[%[$TQ#]%Z$WJd#c#x:)OjKm#3mDV#q$VQ#[%Y$sOV$7xA]#FtOU$8bNJ[##!!o&.{T^z9$`}s(Tkc38*PsZk$%diW:XVvD:>XlkQ&&hTkK]qYV#(Z#iZ|W('lo}]#a]mh#/FeP}Z&(pZbo#ewPz#U$o#q`ym/)tutQ$icd]$M&V~Vx&*xaXd$m}vn$f#?cccX*+|{ku$qiZQ%AOy]kW(,Qh~W%uTnc%-Q%km[g1-~[q^%yoQu%!#Rhd*.SwTp%}ZeW&$#_bm/"),
(rowData% "w5is)xq${G]4qf#[7]-`2x5k9y;o8a5Y+]7[-a2S:qGwP#p8`5Z+g;Zw$yY#T:p^%c`(z<Z1V{&h;Yw$xY#_>R<sa%{<xe&hh#r?Uo%q~$`>Q<ra%VA`b$yU$s?lObi&jBn|%jc#WAab$xU$}CrY$`]$kBRw$rV%YH[4pf#vFo_(f-l6S]*PW$SJ}c)tx'dR#VIuq%TJ|c)ux'u:Pg$Ya)gK}{&eg#`GWP%ww#fR#UItq%pO_x%}x#aGf_%`l#qOsT#~@kDsY$a]$YCmU#_j&rOQ}&|X#`New%`a%e@sn&qi#aNdw%aa%}L^GQz&p=oU&lc%~L_GRz&lK|{&dg#!!!uV*W[#_PZYxK#!Tkc3wDi+edZzy%$^rf.XVvDT*V)Zr^XV#%b^y?]qYV#a4RZ#}SraY(&fx]Q#k^g^#f7]j)yweVXH'jdpc#oxyo#~g$]q%icoQj8(n~Su#sd^R$vy%Zx#}Wcyr7)rjgW$w~pd$WZ&Q3]`[xb7*vUzi${jTv$|a%hc$XRjry6+zp^{$PVhX%^k#di%kSndh5,~[q^%Tqzj%_>Sd'R|tbh=/hZST&mo]a&c{'Wr#ZuPTq@"),
(rowData% "[7T#m(x5|4V(o8l$_(]7v%r'S:f&c$p83p&g;Y0z#T:g%~/z<U*Y0h;k(d-_>p$d#{<{)j0r?[#W$`>Z%6VA:p#s?k#X#jBi$Y+WAg-m,}CT+x*kBh$Z+bEu/`%~CS+y*uFs6ZHcEt/a%l6b#n*~7s$ISJ`#i+c9P%l#u:P#m-TJ~%~+Y<o)a/l=l.y7hK}&YEm=w.{(P?9P#{L^.z)d@/P#vA~-z*|L_.{)cGr6YHq6a6i$VQ#4qEYJa'8lK|&ZEWQ#3pE#{jTv$vUzi$x3s.okctc$$w~pd$rjgW$d(<]PulB%sd^R$n~Su#x&^$maYX=&oxyo#jdpc#r,z1XcgzT$'k^g^#fx]Q#j#n;wvlqv$(]qYV#b^y?Z'~1qd`et#)XVvD^rf.}#r#emRo.*Tkc3!T$9Vpgl,+!!P0c#}zU{j#,~UY'Tkc3k(2kZg}?-Sql8XVvDq&i'TlXhF.W]PJ]qYV#}(kK][Rim&"),
(rowData% "w5|/a?{G~6t#[7#&x5%#o8%(]7#'S:/%p8&'g;f1S'T:3f@z<~(W.h;T+Q(_>v'[3{<mB^4jBX%n-WAT6}6}Cy+l+kBW%o-bEy0n%~Cx+m+uFa2{&cEx0o%YHa$PKvF`2z&l6}/^?~7&$SJQ0]?X<c(V-k=h2P-gKV,U8rHo4YIn6&!fR#r4ZIP?w']3uAS6|6{L]0q%WJP0[?x:Bk@jKp0^#o=S+g5}L[0p%kKa9t1YJ$!lKt4ZIjR#s4YI!]cow$W}ek$|Dk=cirpy&#}ubp$ScRY$'$]j[@$yZ~^$~vnv#'!PQr;%uok{#z[[e#++u[Xg#&qTXj#lo}]#x1jERPsj]&'mitW#hTkKT$Y4qYwiP$(i}aFdiW:u<jE{u^ry&+!!]9_+sidgl$,~UY'Tkc3q(R$oVa}D-Sql8XVvDP'}'{{zYI.W]PJ]qYV#g#k*Rd[uM/[wc[#a]mh#~/TF}^e`[&"),
(rowData% "w5Ou${G[%,[7#(x5'%o8'(]7%)S:'!p8!'g;v#CT:8n$z<;Gh;HA_>OM{<c%h#r?/U#`>P#NVAy#~#s?0V#}C!$bEZ#!~C2R$uFX#0cES#DYH(s$vFW#/l6V#p$~7($SJ[#o$c9(!u:1o$TJ,n$Y<P#e#l=v$a$hKw#t%uAx#P$kDy#~#lDY$%~E'CrOa$HsO`$GuHV%|$VQ#Eu%YJR#!lKv#u%WQ#Ft%!{jTv$vUzi$[&P%sqj]<#m}vn$rjgW$)$uYyI$icd]$n~Su#+#m]iQ#%ewPz#jdpc#''s^hJ&a]mh#[wc[#`#b%qtYc4']qYV#W]PJ.h#_Uyt)(XVvDSql8c$f$s[XT3)Tkc3~UY'B)Rzgi%*!!X$IggpW-,U|y2XVvD!$ZbS'-diW:i}aFk#R$opq}..hTkKmitW#&R#Pmn['/lo}]#qTXj#Q#e$}ha`/"),
(rowData% "w5h:l#{Gn,U1[7'&x5%/o8'%]7(%S:%'p8&#g;=r3T:_:r,z<^%U.h;kEa$_>q$x+{<_%V.r?V*z)`>p$y+VAZ.~$s?U*{)jBT0i*WAY.P%}Cc'k)kBY*/bE[;cE~Cx+r)b9$(t:Y:q,SJX:v,u:!*X<|Dc1gK}Dj1WCx'Y*jDg&*SQ#c#R*}Eg2^@sHo,V1gR#U=X1p6m:{#WJW:u,hR#5p.PFu*S'iR#b)V/VQ#b#Q*jR#}Dl1YJ!$lK|Dk1!sd^R$n~Su#WEr2krnl]&#ewPz#jdpc#++}ghf#$a]mh#fx]Q#!)PpxD%]qYV#b^y?!)wkiB&XVvDSql8q9f>cji}R&'Tkc3~UY']Bt+R]s^o%(!!P(]$}btv@)~UY'Tkc3e'}#axXW?*Sql8XVvDT&{&min[B+W]PJ]qYV#y#i-u^[{]#,[wc[#a]mh#v$])wTS`I-`cvm#ewPz#UEo=w}}nz&"),
(rowData% "w5d&T;{Gt,f'[7n&u)x5U+^$o8|&k&]7l)j(S:x2x&p8z#h,g;v$c#T:U(x.z<d%W%h;w$b#_>9d#{<s#d#`>_5Y0jBZ4x)}C}.Y#kB_&y'bEZ)8~CDe'uFo-[#cEv&]3YHu,g'vFn-]#l6k/t8~7m*V$SJW8o6P8o%`%c9y(}'TJh,l$l=q#m&~>t4o1hKT3[6XCh8P$kDl$j%qOV;k#lDS-?~Eb$r3rOg/c4XJt$v3y:P9s3kKY6&YJgE+lKV%X6tOlH|5!PVhX%W}ek$Y1m5_Sqyh$#{jTv$ScRY$t/g'ckt[h#$w~pd$~vnv#j.~#}aia^#%sd^R$z[[e#t4b1ikSdf$&ewPz#lo}]#|*f-Zly}f#'a]mh#hTkK=j&]iXg7(]qYV#diW:Z#x$}|^j0)XVvD`}s(_5Y0owc}d$+!!Z4x)mUpkQ$,!Tkc3]3o&_Zbi{#-`}s(XVvD}){'ZdwZP#.diW:]qYV#w(P2qW{[t#/hTkKa]mh#Is(ylqrA"),
(rowData% "w5##[7A]+x5^:m*o8^#c)]7h(p(S:|?[(p8_#b)g;92T:Gt#z<;$h;:1_>/G{<<#r?U&U)`>a=v6VAN^'s?w&Z%jBa*^/WAT-a/}Cg'b&kB.e(bEu,;~Cb'R)uFu.X0cEp+R'l6u#~8~7Z)j$SJ~*k;a@A{%sAQ.Q*yLs.V&WCl*y(jD%n$pOq*Y&aGt.W0o6k8e0TQ#t+-WJP+j;x:u@R*jKtIi3kKuIh3R?Q=o7}Lr.U&QFS#f&WQ#u+.tOp*Z&!PVhX%W}ek$##t`i0#{jTv$vUzi$~:y3uQvSb%$w~pd$rjgW$v)BgzxnI%sd^R$n~Su#n>n/}]WYg%&ewPz#jdpc#`#d#cPeh+'a]mh#fx]Q##/gnee#(]qYV#b^y?.IcY`a&)XVvDSql8Z9|={rzd~%*Tkc3~UY'u'S$_uZQA+!!e5$]n`wW$,~UY'Tkc3s'R$]Slr@-Sql8XVvDc'g(T^kiL.W]PJ]qYV#T%Z5s_~YV$"),
(rowData% "w5%![7M:x5r$^$o8E2]7.U#S:M[$p8F1g;'#T:03z<#'h;($_>&'{<&$r?_#p#`>u%T$VA>7s?&BjBc#*WA;J}CV#.kBMHbEBg#~CU#-uF?e$cEn#=l6k$b#~7B>SJ[%Fk=#&}>x%|#gK{%y#b@b#P#tA#3^Ne#=aG@d$o6.q%TQ#K[#WJ]%Ex:@o$jKz%x#PFNIVQ#L]#sOx#3[C5OtOy#4bNd#>!w~pd$~vnv#%!_pV3#sd^R$n~Su#p%t#Xcyp6$oxyo#jdpc#9EaTWs&%k^g^#fx]Q#)l$s]gX/&]qYV#b^y?*5_nnY$'XVvD^rf.&%_Sr<(Tkc3!*%gaTK)!!T'4ZPQV<*~UY'Tkc3B,ypqn%+Sql8XVvDHR#gakp(,W]PJ]qYV#*T#}bgj'-[wc[#a]mh#5Z#Twdg(.`cvm#ewPz#^$w#{i_w0"),
(rowData% "w5#$[7)X#x5l%6o83N]79S#S:`#,p84Mg;^##T:>t#z<A?h;J1_>G[${<R%1r?#?`>H2VAy$S#s?8HjB$#WA$&}C$#kB#$bE(&~C#$uFa#c$cEn#o$l68x$~7B%SJW#}$X<64k=`$P#gK{#b#~>!{#b@5)^N6r#aG`#b$o6X%c$TQ#v#!WJX#|$x:Dk#jKz#c#wAz$P#sOa%r$aN5s#tO`%s$QFi#r$WQ#w#!!{jTv$xaXd$#$}lj.#m}vn$himb$t%m#V^hr6$icd]$d}YP$K']Yyn&%ewPz#`cvm#MCcuWT(&a]mh#[wc[#Av#w|Sx+']qYV#W]PJ*OZ]WU'(XVvDSql8Z$l$sVY[3)Tkc3~UY'F/XQ~Y&*!!a%-PdSY3+!Tkc3&$ZXj6-b^y?]qYV#&(w|]@.fx]Q#k^g^#/R'R`zg;"),
(rowData% "w5;*{G%)[7EP#x5[%d#o8IB]7$^#S:`#9p8JAg;Y#AT:i#j#z<1Mh;P#&_>7v#{<_%X#r?R$`$`>8w#VA:3s?(@jBL'WA5B}CZ#w$kBE4bE&$~C%*uFS#y#cE%#YH&*vFE0l6X$t$~7D0SJz$g$X<,>k=|$+gKs$3b@W$q#tA%/^N]$b#XC'-kDc$U#_N[$c#lDh%x#bGi%y#cGn#Q&q6o#R&YJ{$f$z:)T$lKr$4!w~pd$rjgW$?!ahaZ%#icd]$tutQ$Q&5_fml6$ewPz#pZbo#G=on{X'%a]mh#lo}]#7Y#uQyl(&]qYV#hTkK0[$Tznj-'XVvDdiW:@IZq^g'(Tkc3`}s(w$?}~mY0)!!i$9iYy|.*`}s(Tkc3@.P{fj%+diW:XVvD8<PTmr%,hTkK]qYV#6Z%]~pe2-fx]Q#k^g^#!,XjuS#.jdpc#oxyo#W#w#sruz,/pZbo#uok{#A8XRa[&")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo352
