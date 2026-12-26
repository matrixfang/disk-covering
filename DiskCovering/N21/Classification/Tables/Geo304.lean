import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo304
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "+0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8_xxTf6`%!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.h#PBPBPBPBPBPBPB/x9") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ",0~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6Y[`xT$fZ`xT$wZ`xT$q%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;,]8-f#.d#iCcC/s<t#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "!1!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)uUZfo3~X`xT$TiSRY)Y[`xT$k[`xT$|[`xT$wZ`xT$!#$%&'()*d#f#h#j#l#+o#T4,T4T4-./y6e#g#0j#V-V-ZB") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% ",4TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$a%q%!#$%d#f#h#&'d#(d#)d#*+,q2e#g#-j#V-V-mCcC./0XFe#g#1j#V-V-23") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "!0!TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8TiSRY)k[`xT$|[`xT$_]`xT$Y[`xT$aw^hx:!#$%&'()d#f#h#j#l#n#*g5g5g5+,-q2e#g#.j#V-V-mCcC/") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "-1TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$r%S&T&!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-j#V-V-mCcCcC./0~@") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "'/eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$h#x#!#$d#%d#&d#'d#(d#)d#*d#+d#,-._?j#m#p#s#v#y#|#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "#/mX`xT$#3aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$!#$%&'()*+,-d#f#h#j#l#n#p#r#.R;R;R;R;R;R;R;R;") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "&0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8g#h#_]`xT$p]`xT$R^`xT$_kSRY)!#$d#%d#&d#'d#(d#)d#*+`8i#l#o#r#,-.V-e#g#/{#V-V-") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "*0mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)m$}$!#$%&d#f#h#j#'(d#)d#g5g5g5*+,]8e#g#-m#V-V-./k?v#") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "!1!#mX`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$uUZfo3~X`xT$TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$!#$%&'()*d#f#h#j#l#+o#T4,T4-./T4e#g#0j#V-V-ZBPB") (by decide +kernel)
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
def ts : List Trace := [path0,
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
def db : List (List Row) := [(rowData% "w5##[7_#P$x5~$Fo8E_%]7v#x#S:CP$p8^#U$g;z$<T:D~#z<~#6h;Nj$_>v#l#{<P$5r?[#t#`>q$3VA*l#s?_#NjBe#`$WAg$k%uFR&HcEd#a$l6Oj#~7:'SJ8q#a@#HsAn$|#]Nq$V#WCd#a$|Ee#`$aGQ&Go6R&HWJ7p#f9T$W#jKl#y$kKm#x$]<}#P$}Lj%J~Lk%IS?IP$bNp$U#!uTnc%zp^{$##t`i0#qiZQ%jxry$p#u$elnn2$m}vn$f^`h$l$e#ZanX1%icd]$br{U$Q$'oZne,&ewPz#^Wis#W$d#XwZ_/'a]mh#YlUb#Q#U$VSmU.(]qYV#UQrO*Q$]onf,)XVvDQf_>e#W$o}{]/*Tkc3|yz,g#?TxX[*+!!{%Z#qSnT6.b^y?i}aFm$X%Rxbj6"),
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
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo304
