import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo432
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "&4TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$V#g#R^`xT$^e}ns8p]`xT$!#$d#%d#&d#'d#(d#)d#*d#+,-d#f#.i#s+/0dFq#t#w#z#}#Q$12qR#e#3{#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "!4!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</01i.e#g#2s+s+WI}H}H}H}H}H3") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)k[`xT$|[`xT$_]`xT$Y[`xT$aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<012o9e#g#3j#V-V-kJaJ4") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "-5TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$k[`xT$|[`xT$_]`xT$Y[`xT$r%S&T&!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-j#V-V-mCcCcCcC./0d#f#1i#s+234qM") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "-4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)r%S&T&!#$%&'()d#f#h#j#l#n#p#*+d#,d#w=w=w=-./]8e#g#0m#V-V-}KsKsK123ZE") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "/5aw^hx:^e}ns8~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$mX`xT$TiSRY)|[`xT$_]`xT$p]`xT$k[`xT$f&v&!#$%&'()*+,d#f#h#j#l#n#p#r#-u#e<e<.y#w=w=w=w=/01m@e#g#2j#V-V-34") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% ".,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8e&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+g1") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "'0TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8h#x#k[`xT$fZ`xT$wZ`xT$Y[`xT$!#d#$%d#&d#'d#(d#)d#*+,}6j#m#p#s#h#-.d#/d#") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[2,3,14],[4,5,16],[7,8,17],[10,11,19],[11,13,20],[16,6,17],[20,14,19]],
[[0,1,14],[3,4,15],[5,6,15],[7,8,16],[12,13,19],[0,14,19],[14,3,15],[19,15,16]],
[[0,1,14],[1,2,14],[7,8,16],[14,3,15],[15,6,16],[12,19,20],[10,18,20],[14,16,20]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,17],[12,13,19],[0,14,19],[7,17,16],[14,15,16]],
[[0,1,14],[4,5,15],[7,8,16],[8,9,17],[14,3,15],[15,6,16],[18,13,20],[10,20,17]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[8,9,17],[12,13,18],[10,18,17],[15,16,17]],
[[5,6,15],[7,8,16],[8,9,17],[12,13,18],[0,14,20],[3,15,20],[15,6,16],[10,18,17]],
[[0,1,14],[4,5,15],[7,8,17],[9,10,17],[13,0,20],[14,3,15],[14,15,20],[15,16,17]],
[[0,1,14],[1,2,14],[5,6,15],[7,8,17],[8,9,17],[9,10,18],[14,3,15],[14,17,18]],
[[0,1,14],[3,4,15],[5,6,15],[7,8,16],[11,12,19],[12,13,19],[14,3,15],[15,16,19]],
[[0,1,14],[4,5,15],[6,7,16],[9,10,18],[12,13,19],[14,3,15],[10,19,18],[15,16,18]],
[[0,1,14],[4,5,15],[7,8,17],[8,9,18],[10,11,18],[13,0,20],[14,3,15],[15,17,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,17],[8,9,10],[10,11,18],[13,0,20],[8,18,17],[14,15,20]],
[[0,1,14],[9,10,17],[12,13,19],[14,3,20],[5,16,20],[16,8,17],[12,19,18],[10,18,17],[14,20,19]],
[[3,4,15],[7,8,16],[9,10,17],[0,14,19],[14,3,15],[5,16,15],[12,19,18],[10,18,17],[15,16,17]]]
def ts : List Trace := [path0,
DiskCover.Shared.path56,
path1,
path2,
DiskCover.Shared.path57,
DiskCover.Shared.path57,
DiskCover.Shared.path57,
path3,
path1,
path4,
DiskCover.Shared.path47,
path6,
path7,
path8,
DiskCover.Shared.path13]
def db : List (List Row) := [(rowData% "w5xy#Su${Ggl#l{#[7~(Y/x5Z0z*o87h:]7o>1S:y*|-p8k0m'g;ii#|U$T:Zg*]m%z<}C`<h;V&VJ_>Xf#~${<QBaOr?Tf#a<`>h[#oBVAiDR_#s?hY#Y(jB{JRU%WA^y$~i#}Cxb'c}%kBzJQU%bEWs$R@~Cl`#pa$cE!$l6ok#P~$~7n7k/SJ~T#j]%c9S0{4u:Sp*^a%TJX~*c|$Y<nm#w[#l=z#~4zLko#vHc@j-U6uAuU$},_NYy#X+lDgr(pl#~E}5XEUQ#dW)iHPFZ_$[d#uHfl#m{#iR#rB`9~Ljo#wHS?n+n?bNZy#W+kR#sBa9ZJWy)X1XQ#eW)hH!k^g^#fx]Q#b/pq&eVrxv9#]qYV#b^y?Z)U8yxyne$$XVvD^rf.X>x:}y_y|%%Tkc3!e9`(RYu]m$&!!sP,_g#XQ_seU#'~UY'Tkc3THu/Tevbe&(Sql8XVvDVEaLs]kqQ()W]PJ]qYV#k+P^#iYzpj(*[wc[#a]mh#~6wW#Zgyl`(+`cvm#ewPz#b~#Rk#mZdbt.,d}YP$icd]$t](aI}WgR~A-himb$m}vn$tS&nq#yjvj`8.xaXd$qiZQ%!$Wl],"),
(rowData% "w5q^&eI{GT-mg$[7ZW#{%x5p'i`$o8wR#w5]7vX#c<S:tY#]a%p8vR#v5g;f%yl#T:vU%}P#z<xm#}m#h;^Y#nX#_>Qb#a0{<z?WU#r?rs$d&`>|w#lv'VA~7^-s?m/lW#jB'#WAe`#pU%}C##kB($~C$$uFe}'fW$YHZl#^/vFsEPMl6SGr$~7m#^@SJgERCu:i#[BX<u]#Y5gK^_#gU#l=u]$t9~>PZ%]h'hKtg'f~&c@Vf$R]#uAdIPb%{Lpl#Qn&bGWs(gZ#tH^w#^Y$UQ#gk*wNq6za%YV%XJq_%X-VQ#Z$Rz$YJWT&YNz:T_&|o%lKz+Xn&XQ#pm*xx%mKPQ)WEPMql#Rn&!]wq_&dooq%ui&Ra%}TzRa<#X]_|%`T]`%iQ#ed${kg|^.$Tqzj%[ix|$~'ZP#Zm`rr&%PVhX%W}ek$l]$e{$}k^t^3&qiZQ%xaXd$^Y%wm$ktiPa5'm}vn$tutQ$Ww$_6R[meb/(icd]$pZbo#|P$vFVvqSW,)ewPz#lo}]#pl&Q{'yplaPE*a]mh#hTkKb*zc#eZZqn(+]qYV#diW:_`#rU%yddPy1,XVvD`}s(&!]f}+-Tkc3!$$sdn%.!!e}'fW$]tirn@/!Tkc3}a$q?_trpW."),
(rowData% "w5]U*Sf${GZ#e&[7T[#x,x5sBcEo8uCS&]7]&TBS:gg$wZ%p8v<qZ#g;T^#c*T:S;yx%z<PQ#_Kh;S^#b*_>dz#i^%{<~P#^Kr?dp$}Y%`>zS'UP$VAds#_?s?QY#~u#jB^{#qX#WAhr#by'}CS^$`m#kB_{#pX#bEU:`-~CV]#`g#uF(Y?cEV:a-YHY#d&vF{T%WDl6~v*qp#~7t9r;SJu`+|U#P8jGi&c9|(lV#TJiNTR#b@gy%|c#tA}f%T['zLda)Uw%VJx}$T^'w:b|#pT)iK]{&mv#jK[{&lv#Q?a~(b^#|LSS$PU%cGQU%cb#iR#RU%bb#nD}P#qT%jR#|P#pT%ZJd`)YY'PMid+VCkR#ST$Tg&!!!gV*na$cy^nvK#!Tkc3w|#i:ehedQ,$`}s(XVvDRHP>o|Xku&%diW:]qYV#oz#if&VwUup8&rUeAk^g^#PD]R&k]ShZ5'vpwR#oxyo#S.{B{]ftj%(z[[e#sd^R$d{$Zc$TPjPo3)~vnv#w~pd$`t)wY#akRmrF*ScRY${jTv$f|$pW#kY{uu0+W}ek$PVhX%vn%pp&{Xtqs=,[ix|$Tqzj%t2Qv$alZyY/-`T]`%X]_|%PDpr#T`gsu*.dooq%]wq_&]:x3PUXrR%/hZST&muff&qS%lHijlwv1"),
(rowData% "w5}~*Sz${GR/R<[7q.`&x5R+Z,o8m<V#]77X4S:e.R)p8l&a-g;PT${@T:f}#eP&z<{4yp%h;~S$z@_>r5kb#{<xf#~-r?dv(o|#`>ht$n|#VAEw#s?l-t(jB~#.WAFv#}C)&kB0IbEr^#h2~Cq{$[S(uFS=fS#cEs^#i2YH`#p5vFo:a/l6va&Rh#~7Y.v/SJRn&YY#c9~7f.u:Rq#fW&TJQZ#}d&l=}R#xd%~>]Y%T<zLY]&ux$XCq#>kDh{$XS(_Nwy$tS(bGe$VFtHp-`(UQ#]+t?q6Ww&wW#XJeQ'lv#VQ#[+u?f@RS)xu#bNvy$uS(~LYX&z]&ZJde*Ud#PMee*Vd#!!!P^+Q`$}`{dpQ##!Tkc3s7y'XcXid$$`}s(XVvDV<_5Zo]r^%%diW:]qYV#w)c4kat`Q$&hTkKk^g^#i'ap&apf]W9'lo}]#oxyo#Sp#}P%RsPwS3(pZbo#sd^R$lz#kU#}ZUq{,)tutQ$w~pd$|k+!mibocQ#*ScRY${jTv$b.|&{vu[a#+W}ek$PVhX%Y#j#_gS]+,[ix|$Tqzj%(EmzjR%-`T]`%c^Xr%}m#td(c[h}uB.dooq%gxkT&oB|Bc^fc~&/hZST&muff&_9`(ZhZql$"),
(rowData% "w5}W*W`&{Gs{$Pu#[7y/r(x5w)o.o8a4x*]7x$i:S:kZ#ZT%p8`4y*g;kHa9T:[D_[%z<_.q8h;f;J_>`Dsd#{<hJr7r?U@{b$`>zQ)Sc$VAdv#{Is?z'nP$jBtb#g7WA<j|$}Cj_#hs#kB{b#WQ#bE-'~CNOuF%#cE.(YH#!vF&$l6t`*iR&~7~,t3SJuk*ro%X<S/Y:k=Z>MgKU1X;b@RF[3tAo)ym$zLpMl[$uAZn#Y;XC'q;_NSn#7WJtk*so%x:^8h`(jKTS+uo$kK|r*|Y%R?]u)aN}LqMm[$vHp{$~t#jR#q{$Pu#oDm^#it#kR#p{$~t#cNTn#8!!!qT-Wj$RqtaQ[##!Tkc3q7{'c}ied$$U|y2XVvDg1o1X}twa$%Yh^D]qYV#ZHT^%Zp~ls2&hTkKk^g^#_&os%e]hyj4'lo}]#oxyo#W/k9Tkrbz$(pZbo#sd^R$xm#PNPYYa`+)tutQ$w~pd$Qq))ao}lRH*xaXd${jTv$`|#rV#]Tz{V-+|{ku$PVhX%Yb#Sg$RZb|P0,Qh~W%Tqzj%a%pt$gn}mr/-`T]`%X]_|%BU#eguq'.dooq%]wq_&*&ib}#/hZST&muff&$$sdn%"),
(rowData% "w5BG{Gy$g#[7,'x5$,o84#]7).S:V#y$p81*g;4DT:1>z<*T#h;I*_>-@{<9+r?3_#`>b#^#VA|#4s?4^#jBC)WA*I}COx$kBT#f#bE%#~C2;uF#'cE&$YH$%vF&$l6C>~7#'SJF7c9#'u:H1TJE8v:l#U%Y<8KhKV#R&m=2IP?o#@iK~#,vAu#8YC1o#`Nd#U$cG#&uHz$b#sO}$_#nD@e%tO|$^#bN_$U$mKJ[&cNI]&!!!k%@oae_4#!Tkc3.&sin`#$U|y2XVvD,,yhwh#%Yh^D]qYV#FR%{XWi1&hTkKk^g^#$a#}^Yo('lo}]#oxyo#A]#mabU)(pZbo#sd^R$E6oaWc&)tutQ$w~pd$t#!Xohv**xaXd${jTv$j#Kksr|*+|{ku$PVhX%;Q#ioXx',Qh~W%Tqzj%&`&kanf7-`T]`%X]_|%.=RQYT%.dooq%]wq_&$%Ti]0/hZST&muff&(#atv@"),
(rowData% "w5gwm4j~o*{GkfS(i~n%[7%!x5&$o8+!]7&!S:uzU$odc*p8,!g;VVg#aw4T:ti_#qy~'z<eW@i^z#h;UVg#`w4_>~ZO}dz#{<jSb#xm9r?~R^#{uV'`>tVQ2ruV'VAU|z%Rk}#s?~o+|Yc&jB[fq$qYJWA}w)xee'}CSfl$xsl%kBeWs$xgR$bEz%l#~Co,v,uF[#S$cE{%m#YH79vFNV#j=V{Bnob#|>oUi'sTS$fKtQ[(SeAa@Psg#|kDsAoW,oYm&yLnzq#pmx%tAi{h%v_V#WCWq#X^X#^N`Zg%`}#aG0NsHSfS(~}n%qOueS(R}n%p6jwm4i~o*hR#kwm4h~o*y:~aG`_c0kKkYe5w_r'iR#jwm4i~o*lKtWY/ryQ'S?V]g-R]X#~Lozq#qmx%oDeZl$q~l%uOteS(Q}n%cNaZg%a}#!!!R_q:QPQ'}ggVQzs$#!Tkc3!$Wl],$U|y2XVvD'!dtv@%Yh^D]qYV#P{U$odc*sp]TbxL&hTkKk^g^#al)Rrc(i}Zv|pA'lo}]#oxyo#p}GXfg#mWfnVd*(pZbo#sd^R$j_a$Tvb#eyo`oh/)tutQ$w~pd$tY_3*sWUThlx#*xaXd${jTv$UmU&znd$eQWoWo9+|{ku$PVhX%^mi$W[k&i~X^|w;,Qh~W%Tqzj%aq(r[o'XVm[f~=-`T]`%X]_|%s(d.cP^}a#.dooq%]wq_&o$7aUvs*/hZST&muff&8>T`c:"),
(rowData% "w5m/e:{Gx'w'[7&,x5'$o8*4]73#S:h#R#p8)3g;r0i+T:l>h+z<n)T#h;f$Q)_>[,m%{<@|6r?p+j3`>],l%VA;Y#s?e#GjB%Q$WA}$'}CLQ#kBc#6bET#~%~CoI_0uFy%t%cES#P&YHR-g%vFx%u%l6j/d:~70)SJ]/m:X<Z3f$k=P)y5gKY:b3b@]*c4tAb$a#^Nx'r5XC^#m#kDjJ[/_NyKo-tHW'^+p6&#hR#T'a+XJ^/j:y:V@g*kKv2T2YJ$#lKR'c+jR#S'`+mKPFS*cN~ET*!c^Xr%`T]`%s)]@ejPba%#Tqzj%[ix|$#.RmxY#$PVhX%W}ek$+2{]jv#%{jTv$ScRY$p#@gTle*&w~pd$tutQ$`M!k_{ao&'sd^R$pZbo#U,|'qrxT]#(oxyo#lo}]#l+`3uogRV$)k^g^#hTkK<W7}VXr]$*]qYV#diW:JQ$q{Sb,+XVvD`}s(y$W$gtRr2,Tkc3!_$=wdXu--!!sJ_,Xne]j&.!Tkc3u$,Ttny./U|y2XVvDX)])uu^fT#"),
(rowData% "w5ko)Y_${GLa%[7gc#Q-x5XHTIo8yBW%]7P'VAS:c]$Vt$p8j9Pa#g;iLy&T:~2P|$z<};wS#h;hLx&_>W0{U#{<xFQ,r?|r$Ra%`>W~%v^$VA`w#TBs?YV#[y#jBlv#d*WAl9dv$}Cr@U/kB_.fv$bEY'[#~CiIWr#uFz$x$cEZ']#YHK`%vF{$y$l6rg*Vf#~7U:h:SJyP+lLP8`Oe&c9^+v]#TJoX#cX#l={,tI~>a^&{W#hK[i&U0c@Xy%tf#uAqY#RP$_NxS'[:vA]V#_'YCa7oi$`Nll#|n$ZC}S#]7mDt*_P$sOWKjf$YJxm$Pc'z:bz#Uq'lK]i&V0ZJnk)tn'cNgp(ZX%uOXKkf$!!!gp)xZ$cPUtfI#!Tkc3oZ$R>{gX_f-$`}s(XVvDyG}=X{rxt&%diW:]qYV#ws#VU&Xtthy6&rUeAk^g^#i;yQ%XZ|We0'vpwR#oxyo#j2}NTtSpx&(z[[e#sd^R$QU#yKVtxcq()~vnv#w~pd$Ur(ZR#{[kitA*ScRY${jTv$j}$WX#kjl[{0+W}ek$PVhX%Y`$x~$Z^Vvr3,[ix|$Tqzj%d4lT%Vjill0-`T]`%X]_|%_Dds#}fZhy*.dooq%]wq_&_$l#{`i}./hZST&muff&P$7TdkT,"),
(rowData% "w5u4P,{GS(s5[7T%y$x5|%{%o8P%P&]7Y(*S:h/g,p8~$~%g;l&_(T:p1U%z<f,k$h;l$r)_>Y'j#{<5r'r?^)j%`>P%p?VAO`#s?q$l$jB55WA{(b&}C'7kB66bEy1p)~C(8uF{/W#cEP&R(YH]*DvF>w'l6v0z/~7V%Q%SJq-}2u:X$~$X<Z)e#gKb+k#l={,X%~>Z$]AhKU/dDc@m&X(uAz's'{L_#z-~Ex5o#bGb$l%UQ#]8}#cGU.Q#uHW$f6VQ#_0i7YJp-|2z:R=`&lK`1_7mKyGk-PM^#{-XQ#jFf9!X]_|%`T]`%q.s?ymlQ^%#Tqzj%[ix|$Iu(Vid{A$PVhX%W}ek$Y%X&{{Uk:%{jTv$ScRY$h2g(P[atu#&m}vn$tutQ$^6X%_jPPT$'icd]$pZbo#S/W'VyRrd#(ewPz#lo}]#n'^)iz]TM)a]mh#hTkK^&[CZn|nc%*]qYV#diW:q#|%Po]T6+XVvD`}s(g(v&Xh[oG,Tkc3!0#TdXf#-!!P2Y)}QrXu#.!Tkc3{3y&kpZ~~#/`}s(XVvDy*k(ZgmhU#"),
(rowData% "w5}<p/{G]6u,[74)x5.2o8<-]7'<S:u#s$p8;.g;{,i1T:t+u>z<m#R+h;v)]$_>,P2{<|7W%r?[&a)`>Y'`)VAx*e+s?j#l1jBS3^'WAy*d+}C~*Y<kBT,x0bEM5~Ck%r'uF-McEN6YH4=vF@0l6Y=a/~7-3SJg=|.X<S%t3k=a6x'gK[3o9~>P'n*b@w']*zLv,4XCP)X6kDp#g$qO^'n8bG3@tHn6W,UQ#R7i+XJf=}.y:P*hAkKg5k4nDV)g?WQ#Q7h+tO{/|5mKY$YLPMw,3uOl*mL!!!ZQ#z$mhZj]'#!Tkc3@*eon`%$`}s(XVvD60XZre$%diW:]qYV#Z#P%cuRP1&hTkKk^g^#V#_NiqSWt&'lo}]#oxyo#Y(_-]{xrb#(pZbo#sd^R$r7w.k|guq$)tutQ$w~pd$f+!]xVyP#*xaXd${jTv$d,W(igg{^#+|{ku$PVhX%Y*r0}aecv#,Qh~W%Tqzj%T#SKPZSZd&-`T]`%X]_|%m$W(}RX]A.dooq%]wq_&B9sdXR&/hZST&muff&R#/TWka'"),
(rowData% "w5X<K{GX*],[7V#-x50a#o8e#%]7Ie#S:T#e$p8d#&g;m$V0T:z3k/z<h$X)h;Q)h#_>~#P.{<h5~-r?Q2q%`>P$~-VAd)Y&s?Y%v0jBI!WA+h*}C91kBJ1bE%/~C6$uF5h#cEP'HYHg@n-vF6i#l6x7a'~7-W#SJV8W&X<e&l.k=R8w&gKf<u)b@]5V-tAw$y.^NS8~9uAw&'XC!2qOv&+lD&0~Ez&9rOw&,uHnHc#q6l&t'iR#]Mc&YJU8X&z:w2~1lK_'w-mKX7l5cNT8P:kR#[Mb&!muff&hZST&aDa+P`jcw%#]wq_&dooq%e#T#sbia*$X]_|%`T]`%<a#mSZv(%Tqzj%[ix|$1i$XURx-&PVhX%|{ku$^1q=yTPdc%'{jTv$xaXd$j+o'cw`{X#(w~pd$tutQ$h7!ktwd_$)sd^R$pZbo#Q0^*sjgns#*oxyo#lo}]#n,Q5]cru`$+a]mh#hTkKS#h*}_[TJ,]qYV#diW:2A}iYi%-XVvD`}s(2-yYTQ$.Tkc3!k&AXQ}P8/!!{@U,q`lue%"),
(rowData% "w5_7m*{G%P3g;U){2T:`7^%z<v*X(h;Y(h)_>v4c-{<Q2[Fr?h*X#`>w&f+VAQ+W*s?k,U'bER#b*~Cg+m&uFm%[/cEg,P0YHaHl#vFl%]/l6^7l*SJ_7m*u:a7_%TJ`7^%Y<a/b+l=y:T@hKYHp6P?P0z#c@Q$}%_N|-Q$vAg+m&lDf+l&PFh-l'sOi-m'vH[Hb1jR#]Hc1yA5k%uOh-l'cN}-R$[J$^'nKZHq6lR#[Hb1!iTy}%dooq%Z7m;}TYwn%&}ubp$xaXd$f>m/sw`^f%'yZ~^$tutQ$Q1`#]}mYo#(uok{#pZbo#xDx:y~pXq&)qTXj#lo}]#p%^*m^byO*mitW#hTkKi#^/iQxkf#-Tkc3~UY'i,t%af{dZ#.!!T0DZTpak#/~UY'Tkc3sDo-awhVP&"),
(rowData% "w5ppy(Wnr%{GkSLreQ)T:qTd+~Qk$z<yob6hzk$VA#!jBXb}%R{r#WA^cn%]]z,}Cc[c#cyv&kBvxo%Y]CbEat]#w}n'~Czhi(bmj$uF`Uq*y}n'cE`t]#v}n'YHjgy%oRb#vF~bt$WX^'l6qpy(Xnr%SJppy(Wnr%VC`h/vnP#iDavb#]k.]N~^T#kSD`GoRa(YX[$rHPd}$Tco'SQ#nf_+xYd%VJ{mj)snR$w:pTd+PRk$gR#ufx#rpm&n=xob6izk$|LiZZ+^os,hR#aeW-usW*}LhZZ+_os,wAacn%[]z,aNXwk'}l(dGqeU'iby#WQ#pbb&]Vj#tO~RDthd%oDXfs%[wi$uOPSDuhd%cNWig&hpJ[JY|@e~o#lR#U{P/QSj%YQ#axp/mSy#!oxyo#lo}]#Um}'zSt,T}Rusx_#&Tkc3!qTd+~Qk$inkotaR#'!!yob6hzk$gs{yoq]$*diW:]qYV##!Wl],+hTkKk^g^#y}0_Xn.qyvzRha#,lo}]#oxyo#dm]$XmT&orfkmX9-pZbo#sd^R$js['eaT%mu{{cW@.tutQ$w~pd$py}+$_Php_`S#/xaXd${jTv$jyn(hU{%cYixeWH"),
(rowData% "w5`*l:{GT+|$S:#!g;c%j$T:TM}'z<]7{$h;a#Z%jB]$a2WA`2R+}C`(_.kBW+U%bEp$o.~Cl6n.uFU0{'cEq$n.YHS+}$vFo%r.W<r&?fKs&@sAa2Q+yL`2R+WC{(Y/jDs0P'^Nn7Z*o6a*m:VJd6W9TQ#T.d#WJe6X9x:QM|'jKm8Y3o=[7z$}LP4Q'kK]%})dGg,w(WQ#S.e#tOm#[*oDZ.n&uOl#]*cNl,l%nKl@m*QMn#~%dN]Bl&!k^g^#hTkKDj=syQ`}$%Tkc3!#!Wl],&!!gP#c%cgksX''!Tkc3m8V(avhRi$+lo}]#oxyo#S0c;Vx_lU%,pZbo#sd^R$h1X+klpU|#-tutQ$w~pd$^9!sda[h$.xaXd${jTv$d-r(]lRnd#/|{ku$PVhX%d't+XW]`Y#")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo432
