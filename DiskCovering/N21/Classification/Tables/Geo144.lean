import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo144
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "-,~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6S&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+g1") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ",,~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6q%!#$%&'d#f#h#j#l#()d#*d#]8]8]8]8]8+x2m#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "$,mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6D!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "!,!TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8TiSRY)!#$%&'()*d#f#h#j#l#n#p#+]8]8]8]8]8]8]8") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "*,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8}$!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+Z4l#o#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% ",1TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$|[`xT$a%q%!#$%d#f#h#&'d#(d#)d#*+,q2e#g#-j#V-V-mCcCcC./0") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "'3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6h#x#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#.d#/d#0h#kGkG12zDo#r#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% ")/eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8fiSRY)_xxTf6l$!#$d#f#%&d#'d#(d#)d#*d#+d#,]8-j#q@m@.c?n#q#t#w#z#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "!,!TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8TiSRY)aw^hx:!#$%&'()d#f#h#j#l#n#*g5g5g5g5g5+") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "*-~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$}$!#$%d#f#h#&'d#{/{/()*q2e#g#+j#V-V-R>,b;") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "--~X`xT$aY`xT$YjSRY)pkSRY)p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$S&!#$%d#f#h#&'d#{/{/()*q2e#g#+j#V-V-R>,b;") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "!-!TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$!#$%&'d#f#h#j#({/)*+V-e#g#,j#V-V-R>w=w=") (by decide +kernel)
def path12 := DiskCover.AngleDag.certify (routeData% "&-TiSRY)TZ`xT$|jSRY)|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$g#!#$d#%d#&d#'d#()*d#f#+i#s+s+,S>q#t#w#") (by decide +kernel)
def path13 := DiskCover.AngleDag.certify (routeData% ")-TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$l$!#$%d#f#h#&'d#()*V-e#g#+j#V-V-R>w=w=,b;") (by decide +kernel)
def fs : List Pattern := [[[2,3,14],[6,7,16],[8,9,16],[11,12,18],[0,14,18],[0,18,12]],
[[2,3,14],[6,7,16],[8,9,16],[11,12,18],[12,13,0],[0,14,18]],
[[3,4,15],[5,6,15],[8,9,17],[11,12,13],[13,0,18],[17,11,18]],
[[0,1,14],[2,3,14],[7,8,17],[10,11,12],[12,13,18],[17,10,18]],
[[7,8,16],[9,10,17],[0,14,20],[14,3,15],[5,16,15],[15,17,20]],
[[0,1,14],[2,3,14],[4,5,15],[8,9,10],[12,13,19],[15,16,19]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,16],[16,9,20],[14,15,20]],
[[0,1,14],[2,3,15],[3,4,15],[10,11,19],[12,13,0],[14,15,19]],
[[0,1,14],[3,4,14],[7,8,17],[10,11,18],[12,13,0],[9,18,17]],
[[0,1,14],[3,4,14],[5,6,16],[8,9,17],[12,13,0],[16,7,17]],
[[0,1,14],[12,13,18],[14,3,15],[15,6,16],[16,9,17],[17,11,18]],
[[0,1,14],[5,6,15],[8,9,17],[10,11,17],[12,13,0],[14,3,15]],
[[0,1,14],[5,6,15],[7,8,17],[9,10,17],[12,13,0],[14,3,15]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,17],[11,12,13],[16,8,17]],
[[2,3,14],[5,6,16],[7,8,16],[10,11,12],[12,13,18],[0,14,18]],
[[0,1,14],[4,5,15],[7,8,17],[9,10,17],[14,3,15],[11,19,13]]]
def ts : List Trace := [path0,
path1,
path2,
path3,
DiskCover.Shared.path13,
path4,
path5,
path6,
path7,
path7,
path8,
path9,
path10,
path11,
path12,
path13]
def db : List (List Row) := [(rowData% "[7<&x5/c$o82>]7;%S:':p85%g;!w#T:S&f#z<Ge#h;!v#_>|#-{<Hd#}C+CkB}#.bER%h$~C,DuFV#7cE6R#b9&9t:Z&NSJ^&5}>}#.yL|#-WC|#-zL}#.}Ef%g#qOg%f#p6Gz#WJ_&6rOf%g#q6V#7cGU#8#Tqzj%~[q^%.g$V~pj.$PVhX%zp^{$+:eilw$%{jTv$vUzi$;6ig`k%&w~pd$rjgW$S&2gr|p6'sd^R$n~Su#G3}iVm&(oxyo#jdpc#U#p#eqo],,Tkc3~UY's#7eQf|*-!!]%t#sZis2.~UY'Tkc3k#<V[`c*"),
(rowData% "[782x5f#y#o8!B]771S:14p81/g;Kk#T:t$`%z<d#Fh;Lj#_>j#Y#{<e#E}C6l#kBk#Z#bEy%;~C5m#uFZ#*cE'T#b923t:V%}$SJf%j$}>k#Z#yLj#Y#WCj#Y#zLk#Z#}Er%9qOs%:bGY#)p6Z#*q6.Q$XJg%k$sOr%9#PVhX%zp^{$OZ$u{^].${jTv$vUzi$72c~R~$%w~pd$rjgW$A&_iih%&sd^R$n~Su#p%t#Xcyp6'oxyo#jdpc#9EaTWs&(k^g^#fx]Q#'~#PmRU,,!!P$3}Ul],-~UY'Tkc3e%R#}dg{3.Sql8XVvDT#]#ipUb*"),
(rowData% "w5)S#{GZ#)[75n#x5{%<o8,I]76o#S:X$-p8+Jr?Lk#`>W$.VAt$a%s?Kj#jB10WA13}C72kB!AbEf#x#~C81t:W$.fKX$-}>X$-gKW$.tAV%|$WC24^Nf%k$}EZ#)sHY#*p6r%:rOs%9aNg%j$PF.R$sOr%:!XVvDSql8R#[#V[z[*#Tkc3~UY'g%S#cfjZ4$!!@F{wTa%%~UY'Tkc3}#>}ka[,)jdpc#oxyo#[#w#e`YX-*n~Su#sd^R$p%u#Xcyp6+rjgW$w~pd$A%_iih%,vUzi${jTv$71c~R~$-zp^{$PVhX%OY$u{^]."),
(rowData% "w5{/v,{Gq@w:g;w.Z)T:z/w,z<X*V0h;v.Y)_>'T4{<W*U0r?|Ji0`>(S4VAf&R#s?Q#|&jBt'FWAc%W(}CQ%p9kBu'EYH_&Y,vFV-o&l6z/w,SJ{/v,u:{/v,TJz/w,b@PLj+tAT#V'^NSMe&kDV-o&aGU-n&tH~Dl0rOPEm0aNTMd&mDS*R5sO~Dl0!!!mNP0uUvV~&&fx]Q#k^g^#S#R4VpQZ~#'jdpc#oxyo#n&{(Rw[RL(n~Su#sd^R$^*}%VytdP#)rjgW$w~pd$vJj%}PXxg&*vUzi${jTv$h'z%Z]hVD+zp^{$PVhX%b$b'VqPt?,~[q^%Tqzj%s$f:ur`^q$/hZST&mo]a&e1j'yn`vu#"),
(rowData% "w5rn$dS+{Giz$YJS:!$T:}P+XV#z<k^({q#jBX)Ve'WAlc&VZ$}CUJRX$kBlX$U3bEh<yZ%~Cla'xZ%uF|S$}`$cEi<xZ%YHhz$ZJvF}S$|`$rAmc&UZ$xLlc&VZ$VCeQ$~R'iDsZ(wR#]NW]*XP&n6sn$eS+UJ|y%lb&fR#Z[#vp&VJ}y%mb&w:|P+YV#iKPV'b[%n=j^(zq#|Lmc&UZ$jK}y#R|%kK|P)nAaNX]*WP&iR#Y[#wp&!k^g^#hTkKu-n|+um[}YS#%Tkc3!!$Wl],&!!}P+XV#w}Tk`P#'!Tkc3k^({q#ySmd`B+lo}]#oxyo#d[&]o)k~oU_M,pZbo#sd^R$rR%{u#o}jsj3-tutQ$w~pd$U|'!ZSqqa?.xaXd${jTv$dh#zJyl{ho*/|{ku$PVhX%jGrf#_s}Q`*"),
(rowData% "w5;}#{GU$#g;r#U#T:<|#z<9Gh;DC_>=;{<u$f#r?)=`>><VA6Cs?*>bEJ)~C5DuFi#s$cEI*YH,R#vFI6l6<|#SJ;}#u:;}#TJ<|#Y<P#y#l=[$_$hK]#W&uA5DkD6CbG?W%tH{#OUQ#[#X&kK[#X&VQ#]#W&!{jTv$vUzi$p${#PxWp2&a]mh#[wc[#W#S%{zon2']qYV#W]PJ,j#gV[|)(XVvDSql8X$Q$Zbdl0)Tkc3~UY'6#{TsQ$*!!>'u[wU%-diW:i}aF6<_T[l%.hTkKmitW#@{$q`Wp0/lo}]#qTXj#?g#mjzV*"),
(rowData% "w5IX%[7#&x5#!o8),]7)%S:%&p8%%g;S#.T:d#t#z<7%h;(9_>=M{<BMjB#!kB_&@l6LW%~7,!SJU#X%c9.'u:i#q#TJt#j#Y<N.l=+R#hKC^#P?>N{L=M|L>NYC[&?hR#o%/XJ{$l#kKD_#iR#n%0!_rt`%[ix|$IX%m]QY2#PVhX%W}ek$%&ihr:${jTv$ScRY$1(yeVr#%w~pd$~vnv#)!oa^D&sd^R$pZbo#h$h#Xe|h0'oxyo#lo}]#1=V_ze%(k^g^#hTkK&z#_nVd++Tkc3!#!Wl],,!!_&@ybTU8"),
(rowData% "w5!$[7r(b$x5m&^)o8v&|-]7Z+h#S:X#S)p8u(&g;u%`'T:T+w#h;w:X-}C~8q:bES&o%~CS%h#uFj)](cEW,l,l6}$P#~7f${%SJ7z&c9|#y-u:d(%gKc*t-v:v%a'Y<l>v'hKeB8kDT<W9}E]0}(TQ#`JZ2bGk)[(p6j)](XJ8{&kKvJ_-VQ#aJY2!ewPz#vpwR#!$Wl],#a]mh#fx]Q#U$p+cXURR#$]qYV#b^y?c&f/Pc`lg#%XVvD^rf.})~(qYc]U#&Tkc3!y.h%kkPUe#'!!w:X-et]it$,jdpc#ewPz#~8q:aVk]j%-n~Su#icd]$W)V$XseYF.rjgW$m}vn$r3`&gew`{#"),
(rowData% "w5j1|(x5Y1[)z<W-x,h;cHd6_>Y%v-{<X-y,r?].b3`>Z%w-VAT(p&s?B_)jBq-9WAr'R*}Cg-i&kBQ,q'bEq'R,~Cf+Q#uFl)oDcEn8|-l6cHd6SJbHe6X<bHe6TJcHd6b@|.T,tA1`%^N_/r(kD~#f%}E}2{#qO|0k#bGm)nDp6l)oDZCn#W'sO}0j#aN^/s(!sd^R$~vnv#j1|(_p{cy##sd^R$n~Su#Y1[)qwqTx#'XVvDdiW:Z=^A]PWei&(Tkc3`}s(})MovsqG)!!g1j'c}dhr#*`}s(Tkc3u(m$mPwvF+diW:XVvD}'i)Zw}mR#,hTkK]qYV#e#Z,yQu]V#-lo}]#a]mh#t%P+u|afS#.pZbo#ewPz#[@q8oSyrW&"),
(rowData% "w5^2[)x5W0t(z<b+U4h;}H^5_>En({<s)P&r?Z&b)`>k%T*VAg)n's?#g*jBP+0WA[&s'}Cu5R'kBh3Z-bEe1c1~Ct5Q'uFf*aCcEd1b1l6}H^5SJ|H_5X<|H_5TJ}H^5l=o#V0~>t$d#zLV#p.uAY%%XCi*h-_N^'m-bGg*`Cp6f*aC}LU#q.e@W&S#aN_'l-!sd^R$~vnv#^2[)To^e}##sd^R$n~Su#W0t(TYf^r#'XVvDdiW:k?dG_cit['(Tkc3`}s(}(n${reqG)!!u)B_k~}I*`}s(Tkc3e)w${fp]J+diW:XVvDs&R(y~izH,hTkK]qYV#]$]2V|_Yv#-lo}]#a]mh#`&a,ojRyZ#.pZbo#ewPz#z9}3onTk^%"),
(rowData% "w5XCU1{Gi'y(g;P$:T:U#ZDz<e#g#h;~#9_>bFu9{<d#f#}Cf'P#kBj'zHbES&f&~Cg'OuF^$n%cEw)z#YH4l$vFk$w#l6WCV1SJXCU1_G-w#qHz'[&oOX(e$UJWCV1v:V#YDhKRBT5iKQBS5P?cFt9{L`&yL|La&xLYCk'{H`Nz+}%aN{+|%PFr%c(sOW(d$!!!qH[*R{kt_&&hTkKk^g^#JsDmfdvr%'lo}]#oxyo#;N}qqe'(pZbo#sd^R$vG_8u_pUr&,[ix|$_rt`%Q-zGZkm[[&-`T]`%c^Xr%c#f'wPl|=.dooq%gxkT&i'j'}[xsH/hZST&muff&}$E_TwU1"),
(rowData% "[7^'].x5|AQ%o8p'i+]7t'|.S:f7d)p8q'h+g;d(P#T:e#z/z<b'b'h;e(O_>%^({<k'-r?Q%[,`>sLc&VAa*d(s?R%],uF]6oBcE`*e(l6q-l?~7T-BSJt8{>k=)o'}>nL{#gKwLj)tA`*e(^Na*d(}Ea*d(_N`*e(bG[6nBp6]6oBXJu8z>y:R6a7kKvLk)#w~pd$himb$[GZ+qq^S^&$sd^R$d}YP$f-d%]Vlh`#%oxyo#`cvm#t1|2unw{k$&a]mh#[wc[#~&z.wRSyh#']qYV#W]PJR#b(ugbpB(XVvDSql8g'j(e^hVM)Tkc3tT`1qIx'sncPW&*!!c-w%Viqh]#.[wc[#k^g^#{-TITxjlz%"),
(rowData% "[7P#Jx5W#P%o8DH]7b#*S:^#w#p8CGg;%@T:^#9z<?2h;&?_>='{<(9r?E=`>m#~%bE2U#~CF>uFq%Q#cE1V#l6h$|#~74Q#SJV$P%k=:*}>OV&gK8^&b@F>^NE=kDE=_NF>bGp%R#p6q%Q#XJU$~$y:m$^#kK7_&#_rt`%~[q^%)y%Pbry5$ZWb}$zp^{$?P#im{U(%Vl}k$vUzi$Q$P#}mUp-&w~pd$rjgW$b#(ZzSR)'sd^R$n~Su#;/mtgY%(oxyo#jdpc#7?k{[R&)k^g^#[wc[#Hl&ezpz7-!!V#9a`Uv'.tT`1Tkc3a%&iaTR1"),
(rowData% "w5e#U#{GP#m#g;i#JT:d#V#z<C_&h;h#I_>%.{</%r?'0`>)1VA=#s?(/jB`#&WA#Y$}CIAkBH7bEOl#~Ca%El6d#V#SJe#U#u:e#U#TJd#V#l=R#Y&~>.&zL^#V&XC:4kDf$g#_N}#x#~EP#m#tHOl#}L_#U&wA@]$aN|#y#!!!e$8]Q`h.&[wc[#k^g^#&P$cxRx+'`cvm#oxyo#[$e%y[nq6(n~Su#sd^R$3*aRzV$)rjgW$w~pd$/#RPji#*vUzi${jTv$71c~R~$+zp^{$ZWb}$b#U$icxR/,~[q^%_rt`%#W#yWcQ(-SwTp%c^Xr%a$b$eP^a2"),
(rowData% "w5[k&^S'{Go}$|X$[7`'[$x5P)|)o8Q$`(]7a']$S:T%b'p8V&s$g;qT#SR&T:yv)}^'z<{~(vKh;pT#TR&jBcr$kq&WAz~(wK}Cvs${`(kBbr$jq&YHpT%]U#vFz>zU'b9S$m%t:|y)jX'SJR|)}T'k=z~(wKyL{~(vKtA{~(vKzLz~(wKkDws$z`(aGvs${`(bGsb%~Y#tHR(qS#rOth%_(q6]d&]['XJQ|)|T'sOuh%^(!k^g^#[wc[#ll#[])RXU^YH#]qYV#W]PJo#Y,kw}ZV#$XVvDSql8_%S&{|Xf<%Tkc3~UY'Z)n$aVVtH&!!k{*y[#ocfPxO'tT`1Tkc3Zz']V%VR|i]D+`cvm#oxyo#h]&cm'_{fg|E,d}YP$sd^R$Yg'an#gU`gb?/|{ku$]cow$lr%nP&VYq[V>"),
(rowData% "w5|$Z%{Gb#f#[7+*x5+-o8/*]7$3S:93p80)g;W#?T:X#x#z<1Q#h;N$_>5j#{<]%X#r?c#S#`>6k#bEc#g#~Cb#T#l6X%|$~7*,SJ`%s$X<,>k=z$'gKq$7b@b#T#^Nc#S#kDc#S#_Nb#T#WJa%r$x:?]$jKp$8PFb#f#uHc#g#!w~pd$himb$`&s#qkjq9#icd]$d}YP$5%q|iY$$ewPz#`cvm#-+aucq#%a]mh#[wc[#+;u~gR%&]qYV#|ZVT#!h$ore|.'XVvDxorB>OZhcP((Tkc3tT`1w$3PYai/)!!w#8etgb+-[wc[#k^g^#!k$Vfkt.")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo144
