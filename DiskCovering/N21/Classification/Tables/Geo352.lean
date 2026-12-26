import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo352
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "(1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6Z$[$wZ`xT$k[`xT$|[`xT$Y[`xT$!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+,-./y9p#s#f#h#0k#i.") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "#03aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$p]`xT$_xxTf6_]`xT$!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;-.d#/g#}(") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "+0TiSRY)TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$`%!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#.j#V-V-cFXFXF/rCu#x#{#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "*3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$uUZfo3k[`xT$|[`xT$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.j#V-V-cFXFXFXF/0cC12d#dI{#~#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "(0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#(d#)d#*d#+,-]8e#g#.j#V-V-cFXF/TEt#w#z#}#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)`%a%!#$%&'d#f#h#j#l#()d#*d#+d#,d#w=w=w=-./w=e#g#0m#V-V-}K12jFw#z#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$`%!#$%&'d#f#h#j#l#()d#*d#+d#,d#-h#Z?Z?./0Z?e#g#1j#V-V-aMVM2_Iz#}#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "*4TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6}$~$k[`xT$p]`xT$|[`xT$_]`xT$!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-n#V-V-V-cCcCcC./01`4d#2g#3d#") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% ")3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$VVZfo3l$p]`xT$_xxTf6pkSRY)!#$%d#f#h#&'d#(d#)d#*d#+,-g5e#g#.n#V-V-V-XFXF/p.w#z#01g5e#2}(eP#") (by decide +kernel)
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
def ts : List Trace := [DiskCover.Shared.path45,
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
def db : List (List Row) := [(rowData% "w5Jc${G;0[7LP#x5W#R$o8BT#]7b#)S:b#T$p8AS#g;Cw#T:Q$U$z<t$.h;Dv#_>x#4{<F|$r?l#h#`>y#3VAOf#s?i$5jB*[#WAT#F}CP%h$kBT${$YH@#vF'Dl6n$z$~78GSJX$s%sA%BVC[$n#]Na$NrH%-n6}$h#SQ#x$u#kD~$i$aG(CTQ#y$t#WJW$r%x:e%$jK[#q%kK]#p%o=P$q$}L[%P#~L]%Of@K}#bN`$M!Tqzj%~[q^%0q$qUvp/#uTnc%Qh~W%-R%km[g1$qiZQ%|{ku$ALZdQu'%m}vn$xaXd$S$P#{}Up-&icd]$tutQ$t$/kxeX0'ewPz#pZbo#Q$j#T[WQ/(a]mh#lo}]#S#j$ZqPU0)]qYV#hTkK.z#aXTu+*XVvDdiW:i#z#{Srb.+Tkc3`}s(]#7sgSw(,!!T'4ZPQV</diW:i}aF:Bujwb&"),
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
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo352
