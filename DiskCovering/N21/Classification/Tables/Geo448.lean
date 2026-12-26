import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo448
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "!3!rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3mX`xT$~X`xT$aY`xT$TiSRY)p]`xT$R^`xT$^e}ns8_]`xT$!#$%&'()*d#f#h#j#l#n#p#+,d#-d#.w=w=w=w=w=w=/01d#f#2i#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ",0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_ydcc&^e}ns8k[`xT$wZ`xT$Y[`xT$q%!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;,R;-f#.d#iC/b;") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% ",/mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6q%!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-h#Z?Z?Z?Z?Z?.v9q#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "+3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3`%|wxTf6|[`xT$_]`xT$R^`xT$^e}ns8|xdcc&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,-q2./d#01R;e#2") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "$3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6D|[`xT$Y[`xT$k[`xT$!#d#$%d#&d#'d#(d#)d#*d#+d#,d#-d#.h#/eCl#o#r#u#x#{#~#0s+1{#2d#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "&4TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6V#g#h#!#$d#%d#&d#'d#(d#)d#*d#+d#,d#-./d#f#0m#s+123x+t#w#z#}#Q$T$") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "+/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$|wxTf6k[`xT$~$`%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,-.T7p#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ")0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3l$^e}ns8TiSRY)_ydcc&!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#-.m@e#/s#") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "'0TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$h#x#!#d#$%d#&d#'d#(d#)d#*+,]8e#g#-j#V-V-./pCs#v#y#|#") (by decide +kernel)
def fs : List Pattern := [[[4,5,15],[7,8,17],[8,9,17],[10,11,19],[0,14,20],[14,3,15],[19,13,20],[14,15,20],[15,16,17]],
[[1,2,14],[3,4,15],[5,6,16],[6,7,8],[11,12,19],[12,13,0],[0,14,19],[4,16,15],[2,15,14]],
[[0,1,14],[3,4,15],[5,6,17],[6,7,8],[10,11,12],[12,13,19],[8,18,17],[18,10,19],[14,2,15]],
[[0,1,14],[1,2,14],[7,8,16],[10,11,18],[12,13,0],[0,14,19],[14,3,15],[15,6,16],[12,19,18]],
[[0,1,14],[9,10,11],[11,12,13],[13,0,19],[11,19,18],[8,18,17],[6,17,16],[4,16,15],[2,15,14]],
[[1,2,14],[4,5,16],[7,8,9],[10,11,18],[11,12,19],[12,13,0],[0,14,19],[9,18,17],[6,17,16]],
[[1,2,14],[6,7,16],[9,10,18],[12,0,19],[0,14,19],[14,3,20],[11,19,18],[9,18,17],[18,19,20]],
[[1,2,14],[2,3,15],[9,10,11],[11,12,13],[11,19,18],[8,18,17],[6,17,16],[4,16,15],[0,14,19]],
[[6,7,8],[11,13,18],[6,20,16],[4,16,15],[2,15,14],[0,14,19],[8,17,20],[13,19,18],[10,18,17]],
[[2,3,15],[5,6,16],[7,8,18],[10,11,12],[12,0,20],[12,20,19],[9,19,18],[15,4,16],[14,15,20]],
[[0,1,14],[2,3,14],[3,4,15],[7,8,18],[10,11,12],[12,0,20],[12,20,19],[9,19,18],[14,15,20]],
[[0,1,14],[5,6,15],[8,9,17],[12,13,18],[14,3,15],[6,16,20],[10,18,17],[8,17,16],[14,15,20]],
[[0,1,14],[4,5,15],[6,7,17],[10,11,18],[11,12,19],[12,13,0],[0,14,19],[14,3,15],[8,18,17]],
[[2,3,14],[3,4,15],[12,13,19],[0,14,19],[5,16,15],[16,8,17],[12,19,18],[10,18,17],[14,15,19]],
[[0,1,14],[3,4,15],[10,11,12],[12,13,18],[14,3,20],[15,6,16],[10,18,17],[8,17,16],[15,16,20]]]
def ts : List Trace := [path0,
DiskCover.Shared.path58,
path1,
path2,
path4,
path5,
path6,
DiskCover.Shared.path39,
path7,
DiskCover.Shared.path51,
path8,
DiskCover.Shared.path52,
DiskCover.Shared.path3,
path9,
DiskCover.Shared.path40]
def db : List (List Row) := [(rowData% "w5eP*zb%{Goa'_u#S:#!g;Pu$Rx%T:bf$ai*z<{4P[$h;p}#]<_>TS#ib%{<th'~Dr?`T$ib%`>SS#hb%VA[s$XJs?f-[n$jBY^$U;WAy7Ur$}Cfa%t|%kBsn%`Z)~C&%W<^G^d&j=yT'~f#fKj^&_z'a@w`$[DsAw'e`#]Nnf$W=tAkV$i9WCha#gt)^NQF~]*kDca%y|%TQ#ba%x|%p6dP*{b%WJq^)WR&hR#sB]@XJp^)ZR&y:ef$`i*kK]w&Vg&WQ#ca%y|%vHna'^u#jR#]P$jW$ZJ!#mKPr$[h#kR#~q$_h#nKp[%Wy*dNq[%Xy*!!!Tb/ll#Zuzlpg#%diW:]qYV##!Wl],&hTkKk^g^#m0cb.gWvnZ`#'lo}]#oxyo#tj#]v$y}wSz1(pZbo#sd^R$pe&im$gtzpi;)tutQ$w~pd$dW%!}`QZn1*xaXd${jTv$r~$St#]plcX3+|{ku$PVhX%`v#[]%V^Wsf4,Qh~W%Tqzj%]/UX-R]^a^Y#-`T]`%X]_|%&%yhP6"),
(rowData% "[7_&P7x5zCj%o8W4e5]7r'd5S:U2o0p8x(Y>g;U7^#T:V.z0z<b:r)h;T;r5_>|(~>{<Z9}$jBu(t:WAi9TA}Cq8U8kBt(u:bE}Lg(~Cp8V8uF_5{0cEY3c/~7e#j#b9@V$SJS$;u:P&.X<~%{&gK!W'l=X#u&~>j2S$zLc1p$P?i9TAuAh9SA~Er;x5UQ#s;y5cG^5z0q6_5{0r6m0`-YJV-ZAWQ#r;x5_<$V2PMb1q$mKa1v4j9c:o(nK`1P:[JQ+n@#}ubp$vUzi$l?e3_rZnv%$yZ~^$rjgW$z9!PmqZo$%uok{#n~Su#~8j/ctUg}$&qTXj#jdpc#~*Y2Xi}uR$'mitW#fx]Q#Bf=yQugR%(i}aFb^y?]2Q<kXU|c%+!!_@_(yStob%,|yz,Tkc3{1o$a[Vap#-Qf_>XVvD]6m>qSv~y%.UQrO]qYV#T$_>Tk[SW%"),
(rowData% "w5uy)oY'{Grm)R|&[7wT$Vt$x5vs%w+o8k(qq&]7Yl%[p$S:vr#RV&p8^]$QV&g;z`%Zr#T:{4pe%z<dS+p3h;PW&jg*_>|U&`P%{<X^&tT%VA#!jB|HxT%WAe`)qA}Co}'h_&kB}HyT%YHa]'P9vFdQ$mp&l6|U&fd'~7cg#x%SJkn$ah'u:{_#`AX<SGat(gKv9~S(l=]u&gg%^N[u&fg%P?}U&aP%uA|U&`P%lDdQ$mp&bGeQ$lp&uHca$Qe'VQ#ba$Re'xAdY%o_$tOvk#Uv'bN]u&gg%uOwk#Vv'oDY|%S3XQ#ca$Qe'[Jjn$`h'j9sU$n<nKw9PT(!V|Xe%~[q^%R.qV,oS|_yU##RbuR%zp^{$~n#}}$oYRmc3$}ubp$vUzi$ne%eQ$urdVf6%yZ~^$rjgW$UP&!egxXf6&uok{#n~Su#~{$fr#}b{sc3'qTXj#jdpc#d{&[y*PT}_yU#(mitW#fx]Q#Z)UU(cgtf[A*XVvD^rf.#!Wl],+Tkc3|yz,gg(Wd$ici}PE,!!mv(nY#uWV}PE/b^y?i}aF{Z%mX']`zp[A"),
(rowData% "w5!#[7REso#x5hP%mb%o8P*TU#]7QY#j3S:xp(R|#p8`CW^#r?xh#[J`>ku$b~(VAY4^S#s?_Z#e%jBz>Q_$WAPi%V]#}CwP#nj$kB{>R_$bEXo#[e#~Cn/u{#uFXd&q_#cEjr#V{#l6xN[V$~7{:Q>SJ}5_s$P8z&UAc9a;T*TJd6R9b@k/wFtAtU%v*zLZw$~=kDWCy>}Ec%x7qOu?~(bGra&[P#p6sa&]P#q6`3j[$XJkS#Pd$VQ#YBd)YJSS#`o'z:yp(Q|#lKtm'cl)mKum'bl)T?ju$c~(PMYw$P>fGd$d0YQ#ZBe)vOt?P)!Tqzj%[ix|$!#Wl],#PVhX%zp^{$f[$aR'RZswz=${jTv$vUzi$QQ#iCkxjj`(%w~pd$rjgW$Yd)y?yiu{kG)]qYV#W]PJq]#nx)u||aYJ*XVvDSql8THxOuP_|i(+Tkc3~UY'Tz$zQ#}Y`~h1,!!sn#l-XdtRf*-~UY'Tkc3ia#i8evqd^).Sql8XVvDmp$wZ%qbaiZ7"),
(rowData% "w5T$s%{Gh$o#[7_#e$x5[%0o8U#s%]7S$`$S:U#i$p8f#t$g;t%:T:V#h$z<r$4h;i#`%_>[$t${<s$3r?t#Q$`>{%AVAV#W%s?u#R$jBq#l#WAX%w$bEk#c#cE((l6`#d$~7F%SJ<i$VCp#m#{Eq#l#|Eh$o#rHi$n#o6i$l#TQ#h$m#~EIj#UQ#i$l#rOn#X%wA^&2sOo#W%aNo$w$S?n#g%bNn$v$~L_&?_<]$w$PM^&@mKR$f%j9m$MnKQ$g%[J;h$!uTnc%Qh~W%5c'qfVc=#qiZQ%|{ku$|#s$y_jR3$m}vn$xaXd$Y%c#osjr3%icd]$tutQ$l$-eVU]/&ewPz#pZbo#n$~#gzXw2'a]mh#lo}]#Y#|$wa}X2(]qYV#hTkK8W%cqvZ2)XVvDdiW:V$r$T_Qk3*Tkc3`}s({$U#Rahw1+!!y&Z#kRoP;-^rf.XVvDk#c#{pnU,.njQ0i}aF((PVxJ"),
(rowData% "w5$![7W%Q8x5V>i,o8o*[2]7g(y1S:Z:Y:p8U#yDg;aMc%T:Y:Z:z<{0i(h;r/k+_>X,a;{<t7r#r?|#m:`>r9t)jB##}Cl6g1kBh0UFbEY:p&~CX.S3uFb:`0cEc;Q<~7^%X(b9h)l4SJw,e.X<l?|.k=y(t&yLs8s3b@}#l:WC|#m:kDe*m#}Et1V8qOa)r9~Em0m*UQ#l0l*cGc:a0q6b:`0r6t%w%YJv,d.WQ#m0m*]Ci2k-uO`)s9cNW+^EU?k/j3dNX+_EQMr8r3!XVvD^rf.$!mZ~&#Tkc3|yz,}:h-ui~gR%$!!V13a[[rp#%|yz,Tkc3T9o,TmR}v$&Qf_>XVvDV5m=qulpr%'UQrO]qYV#X#T2a]aeu#(YlUb#a]mh#l-m9wRze{$)^Wis#ewPz#p;w2{Sw~c%+rjgW$m}vn$##gdY+,vUzi$}ubp$UEn6TkX^i&-zp^{$RbuR%Q.t7g}pYt$.~[q^%V|Xe%P#bJuPZhg&"),
(rowData% "w5#![7xUe#QX`#x5kZx%[|R(o8`X0nTN]7TbT#RX.S:koS$zxV$p8Tfa#etY#g;ob&xS2T:oQ]4acR'z<Pk1vW1h;nb&yS2_>Tn;[^({<~j1wW1r?}p@iY+`>Sn;]^(VAce<si>s?|p@hY+jB`ga*uwZ,WAbe<ri>}Cv`o#XUn#kBQq]#nvDbEQpp'_kW$~Cbms$^h[&uFjRb&~Z1cEfkF[Zr&~7us1PPS#b9r]R#to-SJ}hBY`GWCcXn+UQg+jDZ}c&Vcm$pOlVR0Pnx(aGkRb&P[1o6dnX&go{#TQ#Ud*fz[$p6{c1u]V&WJQ}x%ffh$UQ#Vji%^vm#XJTeW%qu_%y:Yq`6diz$iR#V]X3[]5QFi[g(}nj$WQ#|rs&axOtOjhr#^hj%vOXot1pU_%YQ#}lc#exy$lR#U]X3]]5!k^g^#rUeA#!Wl],#]qYV#b^y?qTd$^Uc)VwhmwnG$XVvD^rf.sXFl{Akr`QlS'%Tkc3!oUe%fTMZ}qm[o3&!!_da4g_q&uxjRo^R$'!Tkc3aX-RLajU_yU#(^rf.XVvDTS,ky*eqlR~c#)b^y?]qYV#yR'ug1wendzq#*fx]Q#a]mh#j[&Z`5wZZwuS$+jdpc#ewPz#r{{*R_m+gaP}Yib#,n~Su#icd]$xQ|$i^JqWsrTw0-rjgW$m}vn$d^e*~{S$efP|{SL.vUzi$qiZQ%QnW'[fR'yY}xP~D"),
(rowData% "w5a4j4{Gs0y/[7a7l5x5T+cAo8wDy&]7t0i6S:]8u(p8p4X5g;P2_?T:r=W#z<s*s8h;j=l*_>l5{;{<r*r8r?h0e5`>j.jAVAhB~'s?i0d5jB[6W/WAX2^DbEP&x%cE}2|0~7j(Kb9]-n1SJp&k2c9b=b*u:g'l'gK{7P0WC]6X/|E[6W/}Es0y/sHr0x/~Ed1V4UQ#r8b?rOXH]-wAa2_JsOWH[-aNw7Q?S?XBo'bNv7R?~L`,pD_<k-p6PMa,qDmKz7~/t6d=v.[Jq&j2YQ#s8c?!!!TCp&Zw]}p%#`}s(Tkc3e@u-icrdl%$diW:XVvDR6c;m`t|j%%hTkK]qYV#k%};]jquy$&lo}]#a]mh#r-V>wj`ha%'pZbo#ewPz#v4V0sS]_l$(tutQ$icd]$`>X%g~{kV%)xaXd$m}vn$S=U.q~]e]%*|{ku$qiZQ%~3d;a^gzd%+Qh~W%uTnc%S&fQ#Vzvi['-SwTp%}ZeW&P&x%{h`{<.dooq%_SPY&}2|0m}Qeb$"),
(rowData% "w5{2sG{GjLm*[7w'w9x5j:t.o8v4w9]7v'v9S:S3R3p8f%W?g;v>S&T:T3Q3z<r=t(h;i>j9_>v'xK{<s=u(VA!$jB]'^5WAiCP<}C{;f.kB['_5bE]@P'~CQ-s8|>a6kCrA`6jC{E[@~&qHiGQ%oO[)R*~>h0_*fR#W)x-zLq7k%Z<0o={Lp7j%iKc7S:f9_8a'jKb7T:WJKd?q6o)|:XJLe?VQ#j*f&xAW/i)bNP(b5jR#X)y-wHR'j'XQ#k*g&uOl/T#pDx0[,vOy6U+dN~'c5!RbuR%zp^{$n;aP#]ahsy'#}ubp$vUzi$r4R-ugYXd$$yZ~^$rjgW$n:!mShPs$%uok{#n~Su#j6U.ynnQo$&qTXj#jdpc#r-U7ko^jp$'mitW#fx]Q#F`@y|SXb%(i}aFb^y?{7SEqchel&*Tkc3!!$Wl],+!!uHq(_TVZ`&,|yz,Tkc3o6w(X[jYb$-Qf_>XVvDZ5s=kSigs%"),
(rowData% "[7_5P+x5f8y=o8V'P?]7^5~*S:|$T.p8p,~'g;v6X2T:h,p5z<h4o-h;t(l@_>S2v#{<T,l.r?d>f3`>mCS6VA[*|-s?}2LjBa&p5WAu0_.}C]1`0kBe/Z1uFw7]5vFV,w+b9k'~8t:g/m)fKQ5c1k=e*N}>h3{7yLT+x8b@g-k2tAh(1pO|&Y2kD[1a0aG]1`0bGhFo%p6g8x=hR#R0Z:cGp,b4iR#i9^$VQ#v.q6[Ct3g&WQ#w.p6tO}&Z2mKh4^G_<m=e0PMS+y8nKkG{7lR#jGz7#uTnc%Qh~W%W%yFacXkS&$qiZQ%|{ku$W0P6}huZq$%m}vn$xaXd$n/T(olgsn#&icd]$tutQ$`Ah%mqnyf%'ewPz#pZbo#^;|4sxt[g%(a]mh#lo}]#~'d0qRZZr#)]qYV#hTkKX'jGyrrYX&*XVvDdiW:q*Q-RW`Zj#+Tkc3`}s(V5b)mkf|[$,!!q>JR]ncY%.^rf.XVvDw7]5a|wyR%/njQ0i}aFV,w+Tnr^g#"),
(rowData% "[79Lx5[$Y#o8O:]7,S#S:S#5p8>?g;MQ#T:]#U#z<`#`#h;]%Q#_>3h#{<a#a#r?e#W$`>4i#VALAs?$R#jBT$2WAIZ#}Cy#m#kBd#_#vFj%i$l66E~70*SJC>c94(u:ELTJ4Q#v:>@Y<^$T$hKq#r$c@f#V#uA#9qOi#=lDx#l#bGy#m#cG-z$q6w#P$iR#j#LdG}#Y#jR#,]$WQ#W$Q#]C?n#XQ#X$R#uOh#>[J26nKp#s$lR#a#W%#icd]$tutQ$t$/kxeX0$ewPz#pZbo#E;iecy&%a]mh#lo}]#7S#Pl}~'&]qYV#hTkK0W$VeoU-'XVvDdiW:{#b$kWch1(Tkc3`}s(N)q]mp&)!!w#?etgb+*`}s(Tkc3N2PgfV'+diW:XVvDZ#k#ulrQ,,hTkK]qYV#6{$w]fz0/pZbo#uok{#j%i$koYQ8"),
(rowData% "w5oy$iu*{Grk$g|$[7i(g;x5j<o,o8P*}@]7[J|-S:Yx$}@p8~)|@g;j2]AT:tr$db#z<pOy%h;k2[A_>h@l9{<u1~<r?tW$pA`>y`&^z)VAl@lY$s?uW$qAjBU&rDWAac#a4}Cej$QLkB{2cHl6S_$WQ+~7sCh/SJak#q_+k={?V9}>WS&g}(gK]d%lf)tAi$Z7WCt.n%^N],j3sHsk$f|$qOrk$g|$WJpV$UT*x:Pl'gBjK^e%ob)R?w3ee#}LYOv/iR#c=lV#nDdj$RLtOsk$f|$bN^#eQ$yA[FRa#cN|*xn#PMZOw/[Ja<jZ#nKR#}%lR#b=mV#!Tqzj%Qh~W%{/Ps-cVx`S]##PVhX%|{ku$Q6VFyw{_e&${jTv$xaXd$[BP5q]xVQ&%w~pd$tutQ$YQ%!mQpf}0&icd]$fYhy#`T%WBybapp1'ewPz#bnTh#U?b=TWRs^&(a]mh#^SqU#r0lT#Zr{mo')]qYV#Yh^DTX$~k*iiSUvM*XVvDU|y2Xh#zh#{za`k,+Tkc3!Z_#b2e[h]r(,!!a{$n%PfqUP1"),
(rowData% "[7h3un$x5fe)X?o8YP#P]$]7YOdi$S:fr%a'p8ZP#~[$g;vl%z%T:Ve#Yg'z<d|#ds#h;}b$`P#_>W]$YY({<wU*bIr?Mzn#`>TY$wIVA_c&~Q$s?wX#VU$jBc/|3WAe4q<}C{Al#kBb/}3bEaDkE~C^3s2uFX`&Ty'cElW'Vp)l6y1[c$~7sa#`'SJlq#mh$X<yY#]T#k=bX(wl$gKi}&Sq%~>T%c`'b@xW#Y7^NuT#Wy&kDl0U1}EVZ(`P(qOhz'g`(~Exu#`e$UQ#yu#ae$cGW`&Sy'q6X`&Ty'r6et$~T&YJjNaj(WQ#xu#`e$ZJXp$|R+{:a^$ya'mKh}&Tq%zAru&_f#vOiz'f`(dNtT#Xy&#m}vn$himb$~v)}]%Vv}dwL$icd]$d}YP$d~#d.XwktU,%ewPz#`cvm#[r$nV$R~qug3&a]mh#[wc[#pW$Uk'osX_W@']qYV#W]PJi6ts$uZP[T0(XVvDSql8ox'lR)iS^R_P#)Tkc3~UY'VX$SFR]vYp-*!!Vl'V%aQmwq>+!Tkc3wAs*er`gj%,^rf.XVvDi4a2__|jl$-b^y?]qYV#R3_V#_lSYu'.fx]Q#k^g^#dHZj/Pewshg#"),
(rowData% "w5^3U.{Gg$l0[75!x50Ko8-3]76!S:$-p80!g;q$v'T:Z8Mz<yL[)h;o)a'jBk+_%WAx*{:}Ce%_0kBj+^%bEo$c/~C|0W(uFl:c/cEn$b/YHx*]%vFU)p.b9#4t:~6h#SJR7V#u:[#s$X<`,8gKm-Y%`Gs0b'rHc(a-SQ#U7|'o6P3R/VJr5z&TQ#s$U*n=xL])|L{7t8jK}6i1}Lz7u8wAy*z:aNR/V$dGP3q&WQ#f1k'tOh#[,oDi-U*uOi#],cNQ/U$[J^#u%nKjB^.YQ#yCi*!oxyo#lo}]#v0r<TUyX^%#a]mh#hTkK'KccQ^&$]qYV#diW:*3cYb~#%XVvD`}s(2-yYTQ$&Tkc3!{:t(RR{|t$'!!iT#z#i`Qin'+hTkKk^g^#BZ>gz{iQ%,lo}]#oxyo#U(P-gtR[a#-pZbo#sd^R$^.Z)yTghi#.tutQ$w~pd$[=!iecv{$/xaXd${jTv$~1d+{wpw~#"),
(rowData% "w5u$h${G{#e$[7>1x5,@o8L/]73LS:e#Z%p8K0g;LHT:Q#{#z<BP#h;^#'_>S#y#{<AOr??u#`>U$Q$VAx$,s?@t#jB|#:WA8x%}Cl#b$kB}#9YH,h#vFy#Fl6~$y#~7+;SJZ%^#u:W$S$X<4AgKu#u$jDy#F`Gx#EsHU$KqOV$LWJY%_#x:u#Q%hR#e#s#kKx#l$R?Z%*}L`#e$nD-m#tOU$KbNc$AyAc$o%cNb$BPM!`&nK&)QMa#{#lR#d#r#!!!q&%RqjU:#~UY'Tkc3H0ZoUe&$Sql8XVvD:>XlkQ&%W]PJ]qYV#:i%{[d{3&fx]Q#k^g^#'s$oW~u/'jdpc#oxyo#=JcVn`'(n~Su#sd^R$t#Jufr~+)rjgW$w~pd$t$-guWT0*vUzi${jTv$Y$j#Rsmp/+zp^{$PVhX%f#`%aQZf4,~[q^%Tqzj%2z$e_eu0/hZST&mo]a&T$C]pjW-")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo448
