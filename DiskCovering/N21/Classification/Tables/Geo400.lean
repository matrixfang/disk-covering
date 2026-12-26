import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo400
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "#-mX`xT$~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf63!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "--mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$|wxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "--mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$|wxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "%3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6U#V#!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-d#.d#/d#0h#12nGm#p#s#v#y#|#P$") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "(-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf6Z$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "(0TiSRY)TZ`xT$fZ`xT$_kSRY)uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$Z$p]`xT$R^`xT$^e}ns8_]`xT$!#$d#f#%&d#'()V-e#g#*j#V-V-];R;+}9,-.Z?e#g#/z#V-V-") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "'0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&|wxTf6x#_]`xT$k[`xT$|[`xT$!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#-}(.s#/d#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "&0TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8g#h#wZ`xT$Y[`xT$k[`xT$fZ`xT$!#$d#%d#&d#'d#(d#)d#*+,-.k<l#o#r#u#h#j#l#/}#T4T4") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% ")1~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$l$|[`xT$_]`xT$p]`xT$k[`xT$!#$d#f#%&d#'d#{/{/()*d#f#+i#s+s+,`;s#-./}(e#g#0|#V-V-") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "*1~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$}$|[`xT$_]`xT$p]`xT$k[`xT$!#$%d#f#h#&'d#{/{/()*q2e#g#+j#V-V-R>,-./m?d#f#h#0V-V-") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[4,5,6],[11,13,18],[4,20,15],[2,15,14],[6,16,20],[10,18,17],[8,17,16]],
[[1,2,14],[3,4,16],[6,7,8],[9,10,18],[11,13,20],[8,18,17],[5,17,16],[20,0,14]],
[[1,2,14],[3,4,16],[5,6,7],[9,10,18],[11,13,20],[5,17,16],[17,8,18],[20,0,14]],
[[4,5,15],[7,8,17],[12,13,0],[0,14,19],[14,3,15],[11,19,18],[9,18,17],[15,16,17]],
[[0,1,14],[3,4,15],[7,9,18],[11,13,19],[13,20,19],[10,19,18],[0,14,20],[14,2,15]],
[[3,4,15],[5,6,17],[10,11,12],[12,0,20],[12,20,19],[9,19,18],[7,18,17],[14,15,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,17],[8,9,17],[10,11,19],[19,13,20],[14,15,20]],
[[0,1,14],[4,5,15],[5,6,16],[7,8,17],[9,10,17],[10,11,18],[14,3,15],[15,16,18]],
[[0,1,14],[4,5,15],[7,8,16],[8,9,17],[12,13,18],[14,3,15],[15,6,16],[10,18,17]],
[[1,2,14],[5,6,17],[8,10,18],[11,13,19],[10,19,18],[19,13,20],[7,18,17],[0,14,20]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,18],[10,11,12],[12,13,19],[10,19,18],[14,15,16]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,10],[10,11,18],[8,18,17],[6,17,16],[14,15,16]],
[[0,1,14],[4,5,15],[5,6,16],[7,8,16],[8,9,17],[10,11,18],[14,3,15],[15,17,18]],
[[2,3,14],[3,4,15],[5,6,15],[8,9,17],[10,11,17],[11,12,18],[0,14,18],[0,18,12]],
[[2,3,14],[3,4,15],[5,6,15],[8,9,17],[10,11,17],[11,12,18],[12,13,0],[0,14,18]]]
def ts : List Trace := [path0,
path1,
path2,
path3,
path4,
DiskCover.Shared.path51,
path5,
DiskCover.Shared.path38,
DiskCover.Shared.path52,
path7,
DiskCover.Shared.path23,
DiskCover.Shared.path24,
path8,
path9,
path10]
def db : List (List Row) := [(rowData% "w5|-~o({GTT+]l$[7mS#lr$x5To#gV%o8kt%tY$]7`<up%S:}]&fV#p8|`$}{%g;Tv&T~'T:|]&gV#r?uV#T{&`>hk)|U#VAWb&R{&s?tV#S{&jBYt$Tt$WASHby&}Cll&S;kBZt$St$bElg%YZ%~Cwn%jx$l6Uc#ii%~7[9WNSJcz#`k$X<QR(`v%}>RR(av%|Emg%ZZ%rHST+[l$pOgl'|>Z<}Z#rW$gR#RT$k_#iK~_%XIf9ld#Wr#jKP`%WIWJbz#ak$R?gi#bp$}Lk;}~%iR#QT$j_#nDuMoc%tOfl'}>bNqn&lQ&yA]Y'n#cNpn&mQ&PMj;|~%!Tkc3|yz,Vw*rS&aTcPrS##!!qr$y4RT[pQ0$|yz,Tkc3ZY%Pg#TR|yP4%Qf_>XVvDP|#gu$XoRza3&UQrO]qYV#V:kU)kSezgF)n~Su#uok{#rd(Vu%Rpo[VH*rjgW$yZ~^$|h'#qzVTZ>+vUzi$}ubp$^l%^U$P^df_7,zp^{$RbuR%bw#W_%c]ee`5-~[q^%V|Xe%Z)tS(RqblTA"),
(rowData% "w5y#&{G={#[7s#Hx5p#Lo8Bk#]7d#+S:1_&p8l%~#g;Ci#T:Mh#z<j$Lh;.Y$_>W$-{<F^$jBS#r#WAX%[#}C*h#kBZ#JbER%S%~C]$Z%~7/=b9{$6SJl$*u:_#t$X<8ByLt#T$~>X$.tAW$-XC'JkDd$p#qOk$H~EQ%T%tH>z#hR#e$W#wAOi#sOj$GaNk%Ap=u#c#bNj%B~Lu#S$kR#d$X#s6)OZJm$)!Zhlv%SwTp%]#P$Z[oS.#V|Xe%~[q^%$s#w|Pz*$RbuR%zp^{$Ca#{U]x)%}ubp$vUzi$|%_$krRc9&yZ~^$rjgW$p#!o[qo*'uok{#n~Su#^$^#}reh/(qTXj#jdpc#b#j$kkgz0+XVvDQf_>T$~$kzTp4,Tkc3|yz,c#?qdTx)-!!_'(y|b[="),
(rowData% "w5w#&{G={#[7s#Hx5n#Lo8Bk#]7d#+S:5a&p8l%~#g;Cg#T:Oh#z<d%6h;,^$VAp#n#s?{#^#jBU#p#WAo$7}C*h#kBZ#LbER%S%~C]$_%~7/=b9{$6SJl$*u:e#v$X<:HyL|#P$l={#^#b@z#_#XC%FkDd$t#qOi$P#~EQ%T%tH>z#hR#e$W#o=i#JaNf%V#}L}#~#bNg%U#xAMV$tOh$OkR#d$X#s6)OZJm$)!Zhlv%SwTp%Z#P$uqy|-#V|Xe%~[q^%&s#]U`y*$RbuR%zp^{$Ca#{U]x)%}ubp$vUzi$Q&a${mqy9&yZ~^$rjgW$r##Xpzx*'uok{#n~Su#Y%x#oUeP5*]qYV#UQrO,|$gwQW1+XVvDQf_>i#W$Trmj/,Tkc3|yz,c#=Rl]s)-!!_',y|b[="),
(rowData% "w5$!x5]6x3S:Z@U-g;V1h)T:a.P1z<y*%h;=a)_>T2'{<^,y3r?u-e5`>S2(VALT,s?Q,-jBz/g5WAb2f,}C[(X0kBf8[7bES6B~C](W0uFW,Y%cEe&S4W<h0*j=e#t3fKT/m3a@r#W5sAg14]Nr/u4`GX,Z%n6W,Y%o6U,T7VJW.Q8TQ#_8NWJX.R8x:jLx%jKc@W4PFo1c3VQ#^8MsOo(d2[CcFu#tOn(e2bNr?Y4mKfM<cNgM;!]qYV#njQ0$!Wl],#XVvD^rf.]6x3_vqsw$%!!Z@U-mzYZb%&!Tkc3g=g)ZfnUS%'^rf.XVvD]*])efXYW#(b^y?]qYV#u's3ej]^}#)fx]Q#a]mh#^&k5RfZ}T$*jdpc#ewPz#U+w+u]c{c#+n~Su#icd]$^@P+ur`|_%,rjgW$m}vn$r>S)e]d[U%-vUzi$qiZQ%v/f/}xccQ$.zp^{$uTnc%r'^7aWos_$"),
(rowData% "w5z4Z<{Gp?h>[7W.T,x5W#v4o8~4C]7}-h/S:`1v(p8k2|+g;t'p-T:u.m#z<d(l9h;m@w0_>e(h9{<e(m9r?XLj,`>d(i9}C}0m-kB^0g/bEw'}6~Cf4y#l6g'h&~7,e%SJp'T#u:k$Z'X<v:U%gK]8S$b@WLk,WC_0f/pOy={$}Ev'|6sHq6o;TQ#x0p&tHP+y$hR#8w*UQ#f+p-mDi%f/VQ#a:c2sOx=z$r6m0x$YJU0q-jR#7v*ZJw5t.i9e$q,mK[8T$!icd]$br{U$lR#^$Pawrc'#ewPz#^Wis#`/r*kY[jt#$a]mh#YlUb#Q)[0yhw^t#%]qYV#UQrOZ#t2oaRPy#&XVvDQf_>P)S,{ensa#'Tkc3|yz,X:t*s|Yzv$(!!y.&kkPUe#)|yz,Tkc3sE}.XWi}W&,fx]Q#mitW#@T;oWl]u$-jdpc#qTXj#n.w8{]^cz$"),
(rowData% "[7c2g)x5W5R;o8s,g1]7b2f)S:l*T:p8r,f1g;r.{+T:z(S.z<^BX0h;W(QM_>b06{<}*f/r?b1^/`>P4v'VAU,x-s?P6=jBR)h4WAV,y-}CT.`-kBy4k2uFw6a4vF{+o+t:i1~-W<{4VCfKdDU7k=a9A}>l%c']Nr5p&jDS.a-`GT.`-aGQBa$o6X5Q;gR#y.q8bGt,~4hR#k7j#UQ#t,k6ZCz;}#VQ#u,j6sOV1m4f@l&{/tOU1l4bNs5q&mKeDV7kR#dDU7#uTnc%Qh~W%t$iBRntel%$qiZQ%|{ku$n'P*wYQnS#%m}vn$xaXd$`5m*Xlz^`$&icd]$tutQ$n5W$]shYX$'ewPz#pZbo#fHx>}RUw^'(a]mh#lo}]#d'Q/g{lmj#)]qYV#hTkKm$U5kvzwU$*XVvDdiW:y+f.uqons#+Tkc3`}s(X3n(ec`aQ$,!!}@Z'w{xPf%.^rf.XVvDw6a4iv__{$/njQ0i}aF{+o+uTP|e#"),
(rowData% "w5j$8{Gr$j$[7'!x5!)o8+']7()S:%)p8(#g;/x#T:X$Az<6Oh;N4_>R#G{<o$]$}CR#Z%kBQ#HbE&.~C+$uF$2cE1)YHO2vF#1l6k$/~7!*SJj$(c9&*u:S$JTJP$Q#Y<?g#l=S%[#hKs%+P?Q#H_NR#GYCR#G`NQ#HmDG[%PF.%VQ#<a%WQ#;`%vHs%Z$jR#W%V#ZJ<LmKr%,kR#X%U#!sd^R$fYhy#^'S$}|}R?#ewPz#bnTh#')aW`P#$a]mh#^SqU#%/Xxyj#%]qYV#Yh^D$+qunS#&XVvDzzP=y#j$RQaX2'Tkc3v`m+c#=Rl]s)(!!q%e#RV]~4,^SqU#k^g^#!R&aXXV6-lo}]#oxyo#'0}buk#.pZbo#sd^R$/*]_er#/tutQ$w~pd$Q#!uYbW'"),
(rowData% "w5sc%P_${Gf;u:[7LDx5/$o8{#g#]7U$DS:S(s-p8z#f#g;`r#qS%T:We&Z;z<pV$X^#h;f]#W^#_>YS$aO{<jy#`_%r?Ya%^b#`>VJ`T%bEsm#dw#~Coc&y*uFk'l6cERs(RZ$YHg;t:vFj'm6l6dc%Q_$~7Z#f#SJZb%i`$X<w~$hu#k=}n$ap$gKtn'vJl=_b#W@~>TY#PU$zLbk$ve#c@Za%_b#_NYa%^b#lDYa%^b#`NZa%_b#mDdR#eX#PFta*l3sOZd+vFYJYb%h`$z:]k&|FlKQY#gV%mKww(n[$PMck$we#uOYd+wF!gxkT&dooq%]x$uw$sT~iy5#X]_|%`T]`%>FRbW|%$Tqzj%[ix|$+Z$mzp[,%PVhX%W}ek$~)],Vqys_#&{jTv$xaXd$hW({m%VTT~aE'w~pd$tutQ$Wd%!wgg]z2(sd^R$pZbo#t|%~_$}vPTp8)oxyo#lo}]#Sg$nf&auWP^;-Tkc3!cQ(jn#mxcv}@.!!mx(et#u^rZ[E/!Tkc3{5W&itV]p#"),
(rowData% "w5Pl$kw*{Gr^$_`$[7o&X5x5|4m(o8k'k:]7h?f,S:`[%k:p8j'j:g;U?{?T:rR%fg#z<r8Z(h;q&[9_>WS#|K{<w=fAr?[}#US#`>ky%Uh(VAn3xp#s?Pu#}.jB^(z[#WAZp$P<}Cg~#ULkBV>ia#l6QX$W~*~7y:p*SJXn#yW+X<e:n(k=S'];gK`5l4b@]*XFtAUf$z3zLy]$[4uAk)uh#XCv7l&_N]0Wd#tHs^$^`$rOr^$_`$XJWn#xW+y:T_({MkKzo&}Y*lK]T'`v)S?bv$Td)~Lx]$]4oDf~#VLuOs^$^`$cN[0Xd#!Tqzj%Qh~W%]/yW-wliR]Y##PVhX%|{ku$^0u;_VVvW%${jTv$xaXd$|9T0_d}c~$%w~pd$tutQ$za%!]YXTo2&icd]$fYhy#xp%jHZ`sZr4'ewPz#bnTh#Q4Q3gjjoo$(a]mh#^SqU#`7dl#kQdSZ*)]qYV#Yh^D_{#[k)qrgpmH*XVvDU|y2ac#zc#cZo{v++Tkc3!{i$zAq||jR/,!!ml$c6uh{ca/"),
(rowData% "w5WY&kU&{GtU%^{*[7lS'mb#x5ko%Wa&o8fd&rb#]7_n&th#S:bq%Sm%p8cm'XP#g;~[#jm&T:cq%Tm%z<sV'vQ)h;P]#km&_>Pc$~r#{<g3{P%r?TX'oL`>dX$Tc%VATj%]z$s?`T%mZ%}C$#bE`S#gX'~Chb)f+~7_6X(b9zX#k3SJmDr9k=Yi'{P&}>j+So#]Nur'va$tASj%[z$jDXw&u~#pOS^#gK}EaS#fX'sHeh$wa*TQ#tk%`X%lD_j$[u#UQ#V~%Xg&rOdi(zp$VQ#`4v^#uHa>g;iR#~+aDf@rS$[W&tOiv)eu#bNtr'wa$s6m:m,ZJlDs9kR#P,`D!ewPz#^Wis#|_)ru&y]~QtN#a]mh#YlUb#Qd#j}$XkRQu2$]qYV#UQrOw+hz$aPz`y0%XVvDQf_>P{#zl$]pj{f2&Tkc3|yz,ce$fP#sPane/'!!sc([d$XYaQ{B(|yz,Tkc3gt${]#qPZwl1)Qf_>XVvDo~$s_&cvurx<*UQrO]qYV#s6yU(ssTpcA,jdpc#ewPz#$#t`i0-n~Su#uok{#xe*P~&_yptVT#"),
(rowData% "w5{HY3{Gq)],[7e#;x5JZ#o8w$!]7'a$S:g#Lp8C_#g;Z*a%T:Y+i.z<s#}.h;Y*`%_>f%_){<r(d$r?l%q1`>|<`4VAv/c*s?m%p1jB^(JWAk%|(}Cn(~'kBu)t%YHFW(vF}(c%l6tIP2~7^#t#SJTKY0c9S$^#u:s)d/TJn's0l=P'h,~>e@R-zLdE9uA],d#XCf#{$qOt*f#lD}(c%bG|(b%uHf*S&VQ#g*T&nD/m$WQ#f*S&tOu*g#ZJdE9PMeE:!!!mP#|(u[cdY'#!Tkc3_$@y[hw-$^rf.XVvDq$a$qRU]3%b^y?]qYV#DZ$eV^^-&fx]Q#k^g^#Oy1wTW[s#'jdpc#oxyo#f(m+cvgg]#(n~Su#sd^R$Y,y&RoPV[#)rjgW$w~pd$j@n$iymwa%*vUzi${jTv$Y,^)oqobb#+zp^{$PVhX%r$S(gUsoC,~[q^%Tqzj%V#t+{QrpS#/hZST&mo]a&s)t$a^ehK"),
(rowData% "w5qH^3{Ge$}*[7m#?x5P#a#o8Z%$]7'q$S:o#T#p8Gg#g;]+s%T:`,X0z<m$m/h;[+r%_>|'g,{<[*p%r?f$o-`>Q;S0VA`0X%s?g$n-bE|(d&~Cu*r(uF`)W)cE_0W#YHd$|*vFa)X)l6pI}1~7f#Q$SJXKz/c9b$h#u:q*[1TJ^(u2l=o'z+~>a0a(zL~5k%uAu*r(kDt*s(~E`)m'rOa)l'wAk'k%sO`)m'aNu#W+S?o2r$bNt#X+~Lx0d(ZJxDx$PMyDy$!!!VK`*a|z]l&#!Tkc3m$Bsnka/$^rf.XVvDT%s$Zx{|5%b^y?]qYV#Hk$cXVQ/&fx]Q#k^g^#S#{3PaWk}#'jdpc#oxyo#n(y+wwYS_#(n~Su#sd^R$Y0u(aUchr#)rjgW$w~pd$h=d$keYeQ%*vUzi${jTv$x-f*{cdml#-`T]`%eifl%w#W-cPaV[#.dooq%iTy}%}(`*X`^wX#/hZST&mo]a&{&t#Rh}a<"),
(rowData% "w5~*U0{Ge+j%g;a/^'T:i@i&z<{1$h;Z&c'_>:){<*Br?B(`>5:VA6Bs?9*jB{$}+WAt-R(}CY+s3kBQ-t'bEd(V'~Cn(U'uFn(k*cEn/h6YHd+k%vFo(j*l6P+V0SJ~*U0X<j3%k=Y&f'gKu7k'l=x-s&~>%1zL}-b&c@)/uAV.S&{L|-c&vAEn$YCV*W&`N`)w(mDy1l.PFT6c1sO|Et$YJP+V0z:h@h&lKi7l+mK^MR&cNa)v(uO}Eu$!k^g^#hTkK6p3]W`hz#&!!yMEkTWaz&'!Tkc3V6e'cxg][$(`}s(XVvDB:sdXR&)diW:]qYV#.@iZa[%*hTkKa]mh#%JiuXQ&+lo}]#oxyo#x*P2wU^f}#,pZbo#sd^R$[6}-sz^_i$-tutQ$w~pd$S/!TVSrc#.xaXd${jTv$^6|-RwZii$/|{ku$PVhX%t$~&TTX^>"),
(rowData% "[7Mk#x5~#f$o8z#<]7Nj#S:[$r$p8c#W#g;5-T:@Q#z<-7h;<&_>*5{<2.r?>^$`>X%}$VAy%As?=_$jB,#WA#0}C0(kB-*bE&@~C/!uF2P%cEn%Z#b9:>t:|#o#SJe#[$u:k%V$X<'*gKd%^$l=%,~>`%h$hKe%_$uAv%4XC$'_Nu%-lD!'~Eu%'`Nt%.PF+r#sO,s#r6o#9YJd#]$tO+r#s62P%eG1~$#sd^R$d}YP$|$K]~iy1$oxyo#`cvm#MOX`nT)%k^g^#[wc[#Iz%_ink6&]qYV#W]PJ,^#qUuo('XVvDSql803cUag$(Tkc3~UY':)m}St$)!!u%@__vd5*tT`1Tkc3]%m#]{wm4+Sql8XVvD*.c~|i#,W]PJ]qYV#$0gaUj#-[wc[#a]mh#+@_w{d%.`cvm#oxyo#^%Z&aYi`="),
(rowData% "[7#w#x5|$S#o8`#e#]7$v#S:`%Y#p8>r#g;9!T:$Y#z<7-h;:+_>%5{<6$r??f$`>]&LVA{$f$s?@g$jB*)WA&.}C2#kB'0bE2:~C-*uFw#c$cEd$w$b9D0t:Gc$SJ&p$u:V&$X<!,gKU&-l=$,~>W&7hKV&.uA~$Z$XC#'_NR%S$lD%'~EV%|#`NQ%T$PFQ#b#sOR#c#dGv#b$r6w#c$s6V#^#ZJ%q$uOQ#b##w~pd$himb$~$DmYqx1$sd^R$d}YP$^#3{tl~(%oxyo#`cvm#r$|$P_wp6&a]mh#[wc[#7Y#eZil(']qYV#W]PJ$7issb$(XVvDSql823{^rm$)Tkc3tT`1m%j#_}eR6*!!k%!oae_4+~UY'Tkc3.&_~ib#,Sql8XVvD,.cuvq#-W]PJ]qYV#&BPdjh%.[wc[#k^g^#=Z'Tccs<")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo400
