import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo240
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "*0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.j#V-V-cFXFXFXF/aBv#y#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "+0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$`%!#$%&'d#f#h#j#l#()d#*d#+,-{/e#g#.j#V-V-cFXFXFXFXF/~@w#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "*3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$VVZfo3}$_xxTf6_]`xT$p]`xT$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.n#V-V-V-XFXFXF/T0x#0T41{#2d#oM") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "(1mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8y#Z$[$!#$%&'d#f#h#j#l#()d#*d#+d#,d#-d#m@m@m@m@./0m<n#q#t#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "(1mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8y#Z$[$!#$%&'d#f#h#j#l#()d#*d#+d#,d#-d#m@m@m@m@./0m<n#q#t#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "*0~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$}$!#$%d#f#h#&'d#(d#)d#*d#]8]8+,-R;e#g#.j#V-V-cF/rCu#x#{#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$dlSRY)^e}ns8|[`xT$_]`xT$p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$TiSRY)`%!#$%&'d#f#h#j#l#()d#*+d#,d#-d#w=w=./0w=e#g#1s#V-V-}KsK2{Gv#y#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ".0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6T&e&!#$%&'()*+,d#f#h#j#l#n#p#r#t#v#-m@m@m@m@m@m@m@m@m@./") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[2,3,14],[10,11,12],[12,13,19],[5,16,20],[19,14,20]],
[[0,1,14],[2,3,14],[4,5,15],[9,10,11],[12,19,20],[14,15,20]],
[[0,1,14],[2,3,14],[9,10,11],[12,13,19],[5,16,20],[19,14,20]],
[[0,1,14],[6,7,16],[10,11,12],[12,13,0],[14,3,15],[5,16,15]],
[[0,1,14],[9,10,17],[14,3,15],[7,17,16],[5,16,15],[10,18,12]],
[[0,1,14],[1,2,14],[4,5,15],[9,10,11],[12,13,19],[14,15,19]],
[[0,1,14],[1,2,14],[4,5,15],[8,9,10],[12,13,19],[14,15,19]],
[[0,1,14],[3,4,15],[5,6,15],[6,7,16],[12,13,0],[14,15,16]],
[[0,1,14],[9,10,19],[11,12,19],[12,13,0],[14,3,15],[6,17,15]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[8,10,19],[15,16,19]],
[[0,1,14],[2,3,14],[7,8,16],[9,10,16],[5,7,20],[14,15,20]],
[[0,1,14],[2,3,14],[8,9,16],[5,7,20],[7,16,20],[14,15,20]],
[[3,4,15],[4,5,15],[6,7,16],[11,12,19],[12,13,0],[15,16,19]],
[[3,4,15],[4,5,15],[7,8,17],[11,12,19],[12,13,0],[17,19,15]],
[[0,1,14],[1,2,14],[4,5,16],[6,7,17],[11,12,13],[14,16,17]]]
def ts : List Trace := [path0,
path1,
path1,
path2,
DiskCover.Shared.path23,
path3,
path4,
path5,
path7,
DiskCover.Shared.path27,
DiskCover.Shared.path28,
DiskCover.Shared.path28,
DiskCover.Shared.path9,
path8,
DiskCover.Shared.path29]
def db : List (List Row) := [(rowData% "w5|+q8{Gx5d#[77Nx5S#;o8b#L]7Cj#S:S##p8&Og;^-e#T:u$`9z<`*n2h;_-d#_>p*d*{<]Bn5r?x$h,`>q*e*VA}$t,s?y$i,jBc+W+WA|$u,}CP9q'kBb+X+YH_%w2vFf4X3l6R-U8~7Z#>SJ[.i7c9_#&u:p#c9TJ4f9jD~8p'`GP9q'aGh&x8sHk2b1TQ#Q.]Hn=z9_FhR#{9^FVQ#R.[HXJy-}#iR#z9_F!{jTv$vUzi$v?]7XWcyP&#m}vn$rjgW$j#4R{xu)$icd]$n~Su#U$?mTvs,%ewPz#jdpc#OQ#o[~|(&a]mh#[wc[#h*z7R^uok$']qYV#W]PJ}$S4]aegP$(XVvDSql8k9S>qcryP&)Tkc3~UY'w'S$_`hZA*!!w'-eQp{?+~UY'Tkc3e(m#ssTpB,Sql8XVvDm/y0mlaqX$/lo}]#qTXj#W1PDZb}zS&"),
(rowData% "w5.X${GS#)[7!*x5+!o8)0]7-)S:+&p8%)g;z#$T:?Q$z<G5h;.M_>O+{<u#v$r?==`>P#,VA)As?>>jB:EWA*BuF{$T$cE9FYHT#*vFIs#l6#W$~7.!SJ+X$c9.'u:J}#TJU#v#Y<o#Ll=M]%hKAW&XC9F}E:EbGQ$v%hR#R$w%XJa#1kKBX&iR#Q$v%!PVhX%zp^{$GP$XQox,#qiZQ%vUzi$+*g`g^#$m}vn$rjgW$5(VUXW$%icd]$n~Su#/%{WXi#&ewPz#`cvm#j$~#}eic2'a]mh#[wc[#;b#gQqj)(]qYV#W]PJFQ%{XWi1)XVvDSql843kiqr$*Tkc3~UY'6%sz|V$+!!B%Rebk%.diW:i}aFc$y$udWo4/hTkKmitW#,{#yZRr+"),
(rowData% "w54V${Gp#L[7!*x5+!o8)0]7-)S:)&p8%)g;IBT:GQ$z<l#U#h;JA_>G+{<m#Y%r?99`>H,VA)?s?::jB<KWA*@uFy$o#cE;LYHBBvF9Fl6)U$~7.!SJ%V$c9.'u:P#}#TJ[#v#WC;L|E<KaG`$d$sHP#l#TQ#a#R&n=!a&hR#!`&VQ#`#Q&XJa#/iR#!a&!PVhX%zp^{$^#R%}Vqo2#qiZQ%vUzi$+*g`g^#$m}vn$rjgW$5(VUXW$%icd]$n~Su#-%kTh_#&ewPz#`cvm#p#`#Tbi{,'a]mh#[wc[#Cv#VsZ{+(]qYV#W]PJFd%XTli3)XVvDSql80/ZitU$*Tkc3~UY'2'{fQy#+!!D-XQou%.diW:i}aF_$k$RskR3/hTkKmitW#*g#cv`h)"),
(rowData% "w5l+e.{Gf%U%[7j%Z/x5b>R#o8b'm-]7z'x.S:p7;p8c'l-g;b2P%T:_([=z<x/U1h;c2~$_>[+d0{<{:b'r?k#z-`>X,a)VAT'r4s?m7m>jB}1h1WAS's4}CRIa,kB|1i1uF$!YHg%V%vF`-k0l6],bH~7g+1SJr5sH}>KT)a@W9p2yLT:m+jDQI`,`GRIa,aGr=z:o6s={:WJs5rHx:c1w=jKUE{,o=Q-i6}LS:l+kKVEz,!{jTv$vUzi$S/_+giaQt##m}vn$xaXd$|A]0ofQax%$icd]$tutQ$^-[#gWWo[#%ewPz#pZbo#^2W.aR~T[$&a]mh#lo}]#S,[:sf[Wz$']qYV#hTkKi$U4whatP$(XVvDdiW:o1v5iVTQu$)Tkc3`}s(s-j&qe[wb#*!!q<y+RVRV~$+`}s(Tkc3y,Z%gz}gZ#,diW:XVvDT9y;m}qrt%.fx]Q#a]mh#$!Wl],/lo}]#qTXj#x)q3wZ[sU$"),
(rowData% "w5q%Y${G4g#[7(#x5&(o8*%]7#*S:24p8)&g;_#>T:f#k$z<%o$h;^#=_>.o#{<^$?r?U$e#`>-n#VAKHs??|#jB^#'WALG}CCn$kBT#AYH3f#vFc%P#l6t%T$~7%'SJy%|#VC,HiDn$o#]Ne$f$UJx%}#v:V#|$hKs$P#c@u$:_Nd$g${L1~$n=c$~#|L2P%jKr$OmDc%P#cGb%O!!!T&CZer~6#!Tkc3,&m|aU#$^rf.XVvD(&P[{B%b^y?]qYV#*8ZS{d$&fx]Q#k^g^#)X%VaTQ2'jdpc#oxyo#b#R$]jkf.(n~Su#sd^R$Q$P#mRYf-)rjgW$w~pd$b$+Z]XU.*vUzi${jTv$j#U#Rfur++zp^{$PVhX%3M_}eX',~[q^%Tqzj%2`%ygS}2/hZST&mo]a&P%7TrXi0"),
(rowData% "w5^+R({Gp)U-[7S(*x5Jv'o8^'[$]7o%S'S:v(b&p8c+d%g;c$f.T:w(c&z<]%U&h;c(g#_>&/{<aAX.r?65`>%0VAD)s?56jBP#@WAC*uFd7m8cEO?YHb&s%vFS%x#l6e*+~7;m%SJx)b%P8P%_#c9S&q'TJT#~(Y<t*P-l=lDQ*hKcM|$XCO?}EP#@bGi:r6tHT.c)UQ#lFa/XJu(c,kKbM}$VQ#mF`/!icd]$n~Su#~2S'_xtxx##ewPz#jdpc#Y'n']UpXG$a]mh#fx]Q#n#`)ikPcF%]qYV#b^y?k$v)crQxI&XVvD^rf.Z+S*srh^^#'Tkc3!o+n${{skS#(!!eAy-]dyfh%)!Tkc32'aeXY#*^rf.XVvD0.q[u{#+b^y?]qYV#.HqRYX&.z[[e#uok{#d8}7uuq{^%/~vnv#yZ~^$f)y#qVl]G"),
(rowData% "w5^+R({Gp)U-[7S(*x5Jv'o8['[$]7o%S'S:v(b&p8a+d%g;c$f.T:w(c&z<]%U&h;c(g#_>&/{<aAX.r?65`>%0VAN$s?56bEDJ~CM#uFf7m8cECIYHb&s%vFQ%x#l6e*+~7;m%SJx)b%P8P%_#c9S&q'TJT#~(Y<t*P-l=lDQ*hKcM|$uAM#kDN$bGi:r6tHT.c)UQ#lFa/XJu(c,kKbM}$VQ#mF`/!icd]$n~Su#~2S'_xtxx##ewPz#jdpc#Y'n']UpXG$a]mh#fx]Q#l#`)XRYcF%]qYV#b^y?i$v)]qSsI&XVvD^rf.Z+S*srh^^#'Tkc3!o+n${{skS#(!!eAy-]dyfh%)!Tkc32'aeXY#*^rf.XVvD:8gigc%-vpwR#qTXj#+H]WrU&.z[[e#uok{#Y8s7Pjie]%/~vnv#yZ~^$d)y#myaRG"),
(rowData% "[7f/y,x5x;d)o8h)a+]7[+`3S:j5h*p8i)`+g;^#AT:Hd#z<[#|#h;]$O_>*l#{<g#(r?T*W0`>u:_$VAc$v*s?}<i3jBg)^)WAb$w*}C}-z$kBf)_)bEX/}%~C|-{$uFX(a9cEW/|%l6q5z1~7s8g(SJdLe+u:s4}+X<Mq#gKt3n-l=+w#~>S:W$hK_:2P?Ig#c@QE`%{L{Ey#bGW(`9p6X(a9XJeLd+kKh(_-}LzEx##w~pd$rjgW$`Ie%skja`&$sd^R$n~Su#t2~){ixwQ$%oxyo#jdpc#Q.x3VVysa$&a]mh#fx]Q#7U$kvbj,']qYV#b^y?P#|$]f^R1(XVvD^rf.o#f#]taq,)Tkc3~UY'yBx-VT}aw%*!!a?q*PUss]%+~UY'Tkc3T'i#XP[g<,Sql8XVvDg&c&Vapy@-W]PJ]qYV#Z#y(Rk^UE.[wc[#a]mh#~(c5Pnzi[$"),
(rowData% "w59J[7#Nx5[$Do8%D]7CAS:^$/p8&Cg;%&T:17z<%!h;&%_>#'{<&!r?GG`>m%`$VA-Ks?HHjBg#n#WA.L}C2-kB&6bE@%~C/8uFNZ$cE;.l6(~$~7F-SJK]%VCj#Z#iD#+RQ#m#O|E%)`Gq#GSQ#l#P#aGn$b#o6o$c#WJL[%x:o$FjKj%g$R?j%g$kKk%f$!PVhX%|{ku$9JySa}&#{jTv$vUzi$^$q#{pac0$w~pd$rjgW$G$gZqV&%sd^R$n~Su#Y$Q#P|fa.&ewPz#bnTh#53uPZy$'a]mh#^SqU#!%gwd3(]qYV#Yh^D$'uUj@)XVvDSql8u$W%RqtX7*Tkc3~UY'<%klhr$+!!s#CXl|{*,~UY'Tkc36*Zj|`$-Sql8XVvD24{^rm$.W]PJ]qYV#4g$cVTo."),
(rowData% "w5Z#d#{G,F[72-x5&6o8>%]7/8S:R#m$p8;.g;6DT:;P#z<,Nh;K&_>)<{<7-r?1T#`>S#Y#VA~#%s?2S#bE[#/~CV$t%uFCAcE]#0YH+EvFDBl6^#P#~7#+SJa#Ec9#)u:c#=TJ`#Fv:x#~$Y<8GhKc#w%m=.AP?]#@iKh#$vAP$&lDU$u%UQ#(x%kK(x%VQ#'y%!!!e#?]fQb)#~UY'Tkc36*Zj|`$$Sql8XVvD04cUag$%W]PJ]qYV#8y$}o{o0&fx]Q#k^g^#'s#gYzt*'jdpc#oxyo#AR#wUy_((n~Su#sd^R$?0_swm%)rjgW$w~pd$d#'_W_])*vUzi${jTv$n#W#T]eZ,-`T]`%eifl%JS&P[Uy6.dooq%iTy}%:3iZoR%/hZST&mo]a&:%}aoi$"),
(rowData% "w5y%r#{G,J[7*#x5&(o82!]7!.S:*(p8%*g;L4T:Q#_#z<1]$h;K3VA-@s?p%W#jB92WA&A}C7#kB03bEU#-~Cc#W#uFCCcEV#.YH+IvFDDl6|%m#~7)+SJV&b#c9-)u:Jd#TJ=m#b@:^#tA*$zLA]#XC,$kDKZ#{LB[#n=2[$d@X%g$hR#h%+XJh%+iR#i%,!!!T&IZer~6#!Tkc3.&sin`#$^rf.XVvD2.agtQ$%b^y?]qYV#&0qegh#&fx]Q#k^g^#'q#R_qj*'jdpc#oxyo#[#y#kjjb-*ScRY$Xw[f$|%9qi{U6+W}ek$]cow$51TgTv$,[ix|$a}RZ%)5oqia$-`T]`%eifl%.d#g[``).dooq%iTy}%47Ry]U%/hZST&mo]a&:'uWyn$"),
(rowData% "w5Zg*fl%{GV3}a#[7s0n'x5T+X.o8X?4]73}:S:a0}*p8Q)e/g;ep#Z?T:^z#gw$z<~3oq%h;dp#Y?VAWDVS$s?~S)QV%jBpY#gIWAa*to#}C[P$q=kBqa#p[$bEbw#p6~C]P$p=uFUZ#pX#cEcw#q6YHU3|a#vFVZ#qX#l6^p*_`%~7`0^5SJo~*~z$c9U8v/u:}k#dQ%TJvT#]`%tAw;`4WC~(Zc#zLv4xOm=P4nq%c@uw'_Z%gR#tZ(a8d@Z[#[&|Lw4yOhR#Qo#lKXJvy)[5iR#wy)]5!!!ax*hZ$PtYggO#!Tkc3w9i(eY~bo$$^rf.XVvDu>a;]QrkQ&%b^y?]qYV#_)c8yW[~f$&fx]Q#k^g^#x+qf%ekwlj3'jdpc#oxyo#dS$eS%mXoYr4*ScRY$Xw[f$Ww)zR#oxkpyI+W}ek$]cow$`Q#^GaXP]m(,[ix|$a}RZ%j?~n#gQpl|*-`T]`%eifl%y)bR#Vl{eb'.dooq%iTy}%]>~CketVx&/hZST&mo]a&PI[*g~fWZ&"),
(rowData% "[7T#$x5ET#o8N@]7S##S:7T$p8M?g;=FT:G5z<A4h;AG_>Q#&{</j#r?-'`>(7VA+#s?<KjB''WA,$}C#%kB((bEk$E~C$&uFu#!cE@Bt:_#n#W<D4fKQ$]#X<<1k=P#X#gKj#G~>L4b@/R#zL=d#}EY%&aGOS#TQ#Z&P#bGET#p6FS#kKm%5}L>e#VQ#Y&O#yoQu%~[q^%0V#cqXo'$uTnc%zp^{$'>_eu|$%qiZQ%vUzi$d#e#c^~t+&m}vn$rjgW$d#2cyXV)'icd]$n~Su#b#5idQQ)(ewPz#jdpc#`#f#wkzn+)a]mh#fx]Q#'=og`P%*]qYV#b^y?2MgVwx&+XVvD^rf.&%_Sr<,Tkc3!&$aog.-!!m$Aubdc/.!Tkc3e$B]Q`h."),
(rowData% "[7>+x5)>o8B*]7=,S:(_$p8A)g;1V#T:G!z<;Hh;O5_>=T#{<S#j#r?n##`>>S#VA;1s?2AjBG3WA_#S#}C7AkBH4bEP#S#~C8BuFi#+cE{#>t:B^$W<J!fKj#_$X<8Ak=o#DgKU$#b@_#DtACe#^N;W$}Ez$8aG`#3TQ#]&%bG)>p6*=aN<X$VQ#[&&kKq%[$#}ZeW&SwTp%64iUcu$$yoQu%~[q^%&4sjkz#%uTnc%zp^{$;V$aYzn,&qiZQ%vUzi$W#V#wVwx)'m}vn$rjgW$j#4R{xu)(icd]$n~Su#p#7VpUg*)ewPz#jdpc#Q#U#ZZVe)*a]mh#fx]Q#+Q#mTbV'+]qYV#b^y?8f#qvkh),XVvD^rf.2/yssZ$-Tkc3!g#3VR{j).!!e%4]lmn3"),
(rowData% "w5m=~-{G.4[7g*t#x5w%X'o8](-]7V#u(S:w);p8l&a,g;X(u(T:v)<z<NR'h;Q';_>h)k,{<^*x'r?|$u#`>[&j%VA;@s?r7d8jB?,WA<?}C;'kB@+bE-3~C<(l6dAw(~7x%Y'SJ_El#P8r',c9n#S,TJc)y+Y<U#Y(l=a)HzLY(c'P?u-~(c@q:o6_NfFn/~E.4tH-3XJpL[*}LZ(b'aNgFo/!!!y=l-kReWU%#!Tkc3_.c%yzeYb#$^rf.XVvDc)i(RUnqQ#%b^y?]qYV#Z%u+]mZvS#&fx]Q#a]mh#n#a)ikPcF'jdpc#ewPz#S&g&y^k[?(n~Su#icd]$v1q&}ygxr#)rjgW$m}vn$Y)t#kXY~E*vUzi$qiZQ%^8t7yiax]%+zp^{$uTnc%%5T_WT$,~[q^%yoQu%&1qRWr#-SwTp%}ZeW&0-cWUz#")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo240
