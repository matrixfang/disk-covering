import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo464
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "'3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$VVZfo3x#_xxTf6_]`xT$p]`xT$!#d#$%d#&d#'d#(d#)d#*d#+,-R;e#g#.n#V-V-V-/x+u#x#{#~#0T41{#2d#PV#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "-3TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$|[`xT$Y[`xT$k[`xT$S&!#$%&'d#f#h#j#l#()d#*d#+,-{/e#g#.j#V-V-cFXFXFXF/XF0f#1d#oN2fI}#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "/2mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)R^`xT$f&v&!#$%&'()d#f#h#j#l#n#p#*]8]8]8+,-q2e#g#.m#V-V-cFXFXFXF/01") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% ")3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)[$l$!#$%d#f#h#&'d#(d#)d#*d#+d#,d#w=w=w=-./d#f#0l#s+12yGt#w#z#}#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% ",5TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$a%q%r%!#$%d#f#h#&'d#(d#)d#*+,q2e#g#-j#V-V-mCcC./0XFe#g#1j#V-V-234gP#Q$") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[1,2,14],[8,9,17],[9,10,17],[12,13,19],[13,0,19],[14,3,20],[15,6,20],[14,17,19]],
[[0,1,14],[2,3,14],[5,6,16],[6,7,16],[12,13,0],[0,14,19],[11,19,20],[9,18,20],[14,15,16]],
[[2,3,14],[3,4,15],[10,11,12],[12,13,0],[0,14,19],[12,19,18],[9,18,17],[7,17,16],[5,16,15]],
[[0,1,14],[6,7,16],[8,9,18],[11,12,13],[18,11,19],[14,3,15],[19,0,20],[15,5,16],[14,15,20]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,17],[11,12,13],[13,20,19],[10,19,18],[8,18,17],[14,15,20]],
[[0,1,14],[3,4,15],[7,8,9],[9,10,17],[13,0,20],[14,3,15],[7,17,16],[5,16,15],[14,15,20]],
[[3,4,15],[5,6,15],[7,8,16],[9,10,18],[10,11,12],[0,14,19],[12,19,18],[14,3,20],[15,16,20]],
[[0,1,14],[4,5,15],[5,6,15],[11,12,19],[12,13,20],[13,0,20],[14,3,15],[17,10,19],[20,15,19]],
[[0,1,14],[4,5,15],[7,8,17],[12,13,0],[10,12,18],[0,14,19],[12,19,18],[14,3,15],[9,18,17]],
[[1,2,14],[5,6,15],[8,9,17],[9,10,17],[13,0,20],[0,14,20],[14,3,15],[18,12,20],[20,15,17]],
[[0,1,14],[3,4,15],[5,6,15],[8,9,17],[9,10,17],[12,13,19],[13,0,19],[14,3,15],[19,15,17]],
[[0,1,14],[3,4,15],[7,8,16],[12,13,19],[14,3,15],[5,16,15],[10,18,20],[14,15,19],[15,16,20]],
[[0,1,14],[2,3,14],[4,5,15],[5,6,16],[7,8,16],[12,13,19],[0,14,19],[10,18,20],[14,15,20]],
[[2,3,14],[4,5,15],[5,6,16],[9,10,17],[12,13,19],[0,14,19],[16,8,17],[14,15,19],[18,19,17]],
[[0,1,14],[4,5,15],[6,7,17],[10,11,12],[12,13,19],[13,0,20],[14,3,15],[10,19,18],[8,18,17],[14,15,20]]]
def ts : List Trace := [DiskCover.Shared.path53,
DiskCover.Shared.path54,
path0,
DiskCover.Shared.path42,
DiskCover.Shared.path4,
path2,
path3,
path4,
DiskCover.Shared.path2,
DiskCover.Shared.path55,
DiskCover.Shared.path55,
path5,
path5,
DiskCover.Shared.path59,
DiskCover.Shared.path50]
def db : List (List Row) := [(rowData% "w5Qn$af%{Gtd$Qf#[7zn#RP#x5~t#ri#o8|X#o-]7pIb|#S:tp#lh#p8y0zY$T:z1Yo$r?`&~1`>Vu$Q2VAwR'v~#s?a&P2jBVe$U0WAyN{Z#}Cwa#4kBe(sT#bE{V$h+~C~Okz$uF{v#}^$cEzV$i+YHR,cs#vF|i#S$l6iu%r^$~7]b#gX#SJtW']U#P8aV#U-c9TJ]}#TJdP$Ur#tApQ({DWCf>QF^NXo(V#XCS}#;kDv2|z$_N{_$i{$bG|.x[$tHm|#m$UQ#no#]Y$uHV.|1q6i>V3VQ#nJW#YJeDxh&z:qQ$wW&jR#Uu$R2T?Uu$R2kR#Vu$Q2[Jud(sU'dNS~*n|$YQ#_j$SX$!{jTv$ScRY$vR'_P$uea~d;#w~pd$~vnv#zd%p:wd|lZ2$sd^R$z[[e#nR$rp#kh`Se.%oxyo#vpwR#za#hr%s_~gj4&a]mh#hTkKz1Yo$qQwph.)Tkc3!up$QBqnRer/*!!XW'vn#g_~_g<+!Tkc3Pd%uLal[fi3,`}s(XVvD]h#VU#T``Us*-diW:]qYV#{V#Rq$upR~p/.hTkKa]mh#~0gh$cRTPw-/lo}]#ewPz#z_#_q#qundS,"),
(rowData% "w5!#[7W)P,x5[C!o8p-Z']7d&~+S:W)Kp8&p(g;r-2T:c)W6z<U*h,h;s-1_>$S*{<Z*Fr?w%Y(`>]+o$VAg#b's?{?{1jB_+d%WAf#c'}Cy&d#kBr#X&bET+g-~Cx&e#uFq&q.cEY*X%l6g%t&~7m-!SJS1u&c9m-g#u:+T7TJb-j8l=%s+~>l';zLq'W+P?p%P(c@rCp+{LeGq%bGp&p.p6q&q.q6T;x)XJn2]9VQ#d*b1QFIn0WQ#e*c1jR#j)C]Cj)CkR#k)D[JVMf'QMUMg'!{jTv$ScRY$!#Wl],#m}vn$rjgW$dJP,Zj^lb&$icd]$n~Su#U2t&yRpbt#%ewPz#jdpc#S)l)wsR_T#&a]mh#fx]Q#`&v5u}[ZV$']qYV#b^y?m%x,kyl`Y#(XVvD^rf.]*^)aQXaW#)Tkc3!T/j%VSXZf#*!!cAi,Vwl[h%+!Tkc3w)}#wiTsI,^rf.XVvDV%s$}vuT6-b^y?]qYV#Z&{.]ngsd#.fx]Q#a]mh#h%y1Puwmq#"),
(rowData% "w5Y%n#{GR#h#[7r1m$x5^#fMo8|/W,]7s1l$S:f#U2p8X/_#g;S%n4T:gH}&z<X4r9h;c)Z5_>u/h0{<{$P7r?g?_'`>t/i0VAV9q&s?v5X5jBk-cBWAU9p&}Cb&gGkB[F~(uF$!YHQ#i#vFpG~5b9Fy*t:fI|%SJqHz&u:g$V1X<^&;gKw#j0jDc&fG`Gb&gGaGm6W@o6l6X@p6V;}0WJpH{&UQ#k/x5cGe7q.VQ#j/y5sOx)jB[Cq:b;tOy)kBbNjBW)g@n+f:cNkBX)PMz8_3r=S7s$QM{8^3nKv#k0!oxyo#jdpc#W$W%TPTc5#a]mh#lo}]#Q3xJgT{ey&$]qYV#hTkKu#t._Ymcd#%XVvDdiW:q-v0a~^qS$&Tkc3`}s(cEp/a{_aX&'!!k;h&ou{_x$(`}s(Tkc3q2g(el^t}#)diW:XVvDq1w5}ssWu$*hTkK]qYV#_%y9mj]Vo$+lo}]#a]mh#j-q=w]zU_%,pZbo#ewPz#nJg@irSjl'.rjgW$m}vn$$!Wl],/xaXd$}ubp$rHf4T~bnq&"),
(rowData% "w5Y6SG{Gq2j6[7t%l%x5R*h+o8r$r%]7g(6S:}%j'p8s$s%g;w#t(T:o7w+z<s3[%h;v#u(_>T3~${<b%g5r?]/y(`>W-R(VAa0RKs?hAR%jBLm*WAU,`#}C`#{,kBY*l+bErAt#~Ca#z,l6c7e6~7p$X%SJp4l9}>z'Q%a@]4z+yL`.}.tAY&pIWC_)P#pOS%qH}Eq2j6sHp2k6rOT%pH~ER1a8UQ#U4a2XJ}4{8y:l;[&kKo(n4WQ#V4`2r6Y+X<jR#z*v+mKP$X?q=`0Y2PMa.|.[J-BnKn*h,lR#{*w+!k^g^#fx]Q#h%n[#Re{h`(#]qYV#b^y?]&U/qSete#$XVvD^rf.s%^%XTpV:%Tkc3!q(v#RwVcD&!!g9R%cgulm$'~UY'Tkc3{1i%{[cmr#(Sql8XVvDq/g2eVsVa$)W]PJ]qYV#T${.enxPe#*[wc[#a]mh#W3TNooovX'+`cvm#ewPz#Y+])m~eZ^#,d}YP$icd]$j+_#un`rR#-himb$m}vn$b@p.ywkYm%"),
(rowData% "w5}2l+{G}Ji0[7,'x5(,o8:!]7%4S:20p8+,g;R,i0T:n-a.z<F].h;U+&_>`&c>{<[@z-r?t'T,`>l'S-VAd3y&s?_%~0jBf/Z$WAs)S1}Cd-f1kBg/Y$bE`&z/~C_5~'l6S3c+~7'-SJZ3U+c9/+u:_-n.TJ~,y.Y<Kl0l=g?1hKj>}0P?}+^3c@g${&_Nd.c.~Ea&{/tH`&z/uHlF=iR#a8p4VQ#]0_5nDx)g7WQ#[0^5tOV8W$yAq+Z,uOU8X$cNe.b.[JY(r%nKk>|0lR#`8q4!!!{[#{&qljgf(#!Tkc32&ie[t#$^rf.XVvD64Vftv$%b^y?]qYV#(:Vzdi$&fx]Q#k^g^#l#y<}}}v|$'jdpc#oxyo#`*a.sY`Zn#(n~Su#sd^R$lDg2iyefY&)rjgW$w~pd$b-OTlQr[#*vUzi${jTv$U0U,_xVrz#+zp^{$PVhX%r'x.winUj#,~[q^%Tqzj%R$p3aWny|#-SwTp%X]_|%}0z5_Zdpr$"),
(rowData% "w5ZT&ox'{Gnj$ck%[7R$R%x5W%}#o8]$c&]7h'IS:l)_)p8[$b&g;fu#gd$T:U~'zT%z<lT'h+h;{5tU%_>j`%VM{<},`z)r?lu$vv%`>k`%UMjB!$}Cq0Yj$kB}T%e_#bE_Gt}$~Cw|$y{%uFVj$[g$cE^Gu}$YHXc)_a%vFUj$]g$l6WS&pw'~7g%W$SJq~%yy'u:P#b#X<ka#_BgKjb#z@b@}T%g_#WC|T%f_#kDh]%nb#_Ni]%ob#tHhw&p{(p6V$z$hR#cu&m~(XJbP&vx'y:sU(P~$kK`U$wy$f@`0ah$bNh]%nb#~Lyk%pU#q=ox&yT*PMxk%qU#mKt]#jZ+[JBQ#nKqt&oP)lR#bu&l~(!eifl%`T]`%ki#Re+{mri[R##V|Xe%[ix|$U#P'}X|s:$RbuR%W}ek$[%i%o_~Y9%}ubp$ScRY$x+{$gwssS#&yZ~^$tutQ$lt)dA}|x{bI'uok{#pZbo#po&^`%wabg|>(qTXj#lo}]#lT%Y}(VwfafH)mitW#hTkK}:|s&Tfe^X:+XVvD`}s(!$Wl],,Tkc3~UY'od%tZ#Vhnub4-!!Vt%TNajw``5.~UY'Tkc3wr#i8sVXR}*/Sql8XVvDRx&kw'gxkW_H"),
(rowData% "w5cB8{Gz#R)[7w)`%x5N}/o8i*X#]7v)a%S:S%TAp8h*W#g;_&q+T:W7]1z<U#V-h;x*b(_>v'T({<~$x(r?z5V)`>[#Y8VA[.f%s?s'W-jBd8n1WAX=n;}Cz&Y.kBe1v#uF$!YH{#Q)vFw3o,t:h)p2W<k&^%fK}$P6k=V&[&}>T)V2gKY-x-b@X0R&tAz0V?zLDWCXCP)g3qO~(f3lD{&Z.bGz&Y.q6`Cd0XJ_Il&VQ#|'R5dG|.k#WQ#}'Q5tOP)g3ZJ^Im&{:uAn?kR#i)R;nK]*U*QMCXClR#h)Q;!mo]a&hZST&g@i)RXqha%#iTy}%dooq%u*m,qX{gh#$eifl%`T]`%Bi&y|kR9%a}RZ%[ix|$l-{?e]o{h%&RbuR%|{ku$x2}:yriQ_%'}ubp$xaXd$~+s&XdawY#(yZ~^$tutQ$v*Eg]}qN)uok{#pZbo#W7S1wT^Zx$*qTXj#lo}]#h(n0}Pq|s#+mitW#hTkKs&^KV^cvj&,i}aFdiW:i,Q0wrqi{#.Tkc3!$!mZx*/!!s5m%Xt[cY$"),
(rowData% "w5xi%uk#{Gto#Yc$[7QS#a2x5fCQw#o8[U#k(]7ZBj]#S:~8^Z%p8]U#j(g;[7YY#T:az#rW$z<R'W?h;Z@X%_>eBhC{<kY#i+`>T{)mY$jB$!}CuQ#Re$kB#!bEm>kR$~CrM_8uFjBwf$cEdY#EYHt^#Tg$vF`r$pJl6P`%~T#~7w2ZLSJvp%u*X<|*RV#k=pG~%gKoP#QR#l=z8o9~>hm*Sg#hKeU+eN}Ew<tQ$aGqk$o#TQ#hW%VP$bGZItm#tHVm#R:hR#`f$sT#uHea#z=q6aM]a#iR#t^$`DYJwp%t*z:`c#Rc'lKf^$[Y'oDQ&`{$XQ#R&a{$lR#Vt&b2nKlw)y]'YQ#gS%f{&!w~pd$~vnv#nY'dGybzUn:#sd^R$z[[e#hu#pf#]d}mw,$oxyo#vpwR#Q5~U#wfynm'%k^g^#rUeA]>xa%VXqc~1&]qYV#diW:Te#|a%yTR~T3'XVvD`}s(]E~;wl~ne&(Tkc3!P{#~9}r|Qw+)!!T{)mY$Z{y[oJ+`}s(XVvD$!mZ~&,diW:]qYV#sQ#Re$XXWza.-hTkKa]mh#U1yi$ipge}-.lo}]#ewPz#~z#Rf$}XrYj0/pZbo#icd]$UQ&cl#meZ_Z6"),
(rowData% "w5db%v0{GR+QY#[7rW$mKx5ti%hX'o8~W$}-]7mg#Yz#S:Qs#ly$p8PX$|-g;lm#|u$T:T_'[x#z<q4`Y$h;]z#__#_>iW#^]&{<kw&Rw'r?]n'vq$`>hW#_]&VAmj$Q0s?rS#wW$jB{n%in$WAbT%sb#}CXi#{~'kBr[&R;YHQ+TY#vFpd(d>l6Vy#QF~7VAmOSJ[j$j+X<n.og#k=[['pm%gK{h'RV$b@hj&P;tAu:pS#^NsP&q:aGZMWs'sH!#o6YMZs'lDWi#z~'bGmU%oV(rOdl#r(q6_~'X;XJpi(cv$VQ#c;ja%dGya$}+WQ#b;ka%tOfv#hk%ZJ}S+vl${:Qk%yr&mKzh'QV$^Cw=jX%vO{c%]r%dNrP&p:!sd^R$n~Su#bX%xh#mrsqu3#ewPz#pZbo#hq'z]&Pg^dWF$a]mh#lo}]#bA[n#y[}`~*%]qYV#hTkK}5jV%_[ZrS2&XVvDdiW:gp%Yo&ZZ|jT@'Tkc3`}s(}^$QKqsh}h.(!!TP(sj#ZX|Yw@)`}s(Tkc3sf&gj#Tiz~w9*diW:XVvDyf#ux#cqqeR.+hTkK]qYV#i;]Q&ol]|l6,lo}]#a]mh#jr$}i(uVW~{E/tutQ$yZ~^$rm(o<cR{RkC"),
(rowData% "w5Y/u0{GQ,h'[7S'X)x5f4x,o8`&u#]7,W'S:|.W2p8k&t(g;[$)T:,f1z<El%h;]$*_>$;{<X#1`>ZJ|,VAa-W(jBP+Y#WAm$a&}C_(2kB(c&bEV-/~Cz'g.uFe*_6cEU-0YH]#_1vFp0}#~7y&~#b9+P'SJn&~$k=3}%}>[Ji-gKoJf1tA|/w#WCn#r$^Nm1LXCf)5kD3v._Ny)]/tHu*t+p6s)Z&hR#h2k'q6}9U*XJ~+u1iR#|/n)YJo0t.z:s.oAlKb=x4eG]([8kR#[(]8lR#sFW6nK[/aDdNf9W0!{jTv$ScRY$[9]+ZQeyi$#w~pd$~vnv#j9p%_yecd$$sd^R$z[[e#U&b%PT^}:%oxyo#vpwR#b*|8q]|Ug$&a]mh#hTkKQ$n1TgTrl#']qYV#diW:g#d%u_ae3(XVvD`}s(Z#KksvS))Tkc3!ZJ|,wSkkg&*!!a-W(P|d^]#+!Tkc3m-V%XZRj^#,`}s(XVvDe(s&i|u_G-diW:]qYV#Z'X.if{v`#.hTkKa]mh#p$m6oXlRU$/lo}]#ewPz#d/]3Vt_XZ$"),
(rowData% "w5d-k2{G|2^'[7l&T(x5Y/x*o8l'k&]7%[+S:v.~0p8m'j&g;l%j$T:s#t-z<`#z&h;_&~#_>$E{<s#9`>RHb,VAc,z'jBk*W#WAc$V&}CV(2kB$Z&bEP-)~C|'}-uFa*V6cE~,*YH^#{/vFb,V#l6e+f.~7q&X%SJU0_+u:P%T$X<Ak&gK^$n(l=3e'~>SHX-hKgHl2uAt.u#XCf#l$_N]0HYCU)5lD)^.`N_)s.cGR$[7uHa/f#VQ#b1s8vH{&U)r6Z1u&WQ#U6a$ZJV0^+{:T*q:mKY8b1YQ#iES;nK|/oHdNj7j/!{jTv$ScRY$b>]-aSuoT%#w~pd$~vnv#v3t$ZtV^w#$sd^R$z[[e#p'p&axkeD%oxyo#vpwR#Y)j5Rvp`U$&a]mh#hTkKx#`0ezskf#']qYV#diW:}$z(gS~TE(XVvD`}s(u#^#eow^,)Tkc3!RHb,TSgd[&*!!c,z'V}cbW#+!Tkc3},}$sjcYZ#,`}s(XVvDX(k&kvYxE-diW:]qYV#R'u-V]jw^#.hTkKa]mh#n$_6iR{mS$/lo}]#ewPz#p-R1_]RP|#"),
(rowData% "w5e(oE{GY6g-[7&Bx5C(o8&L]7Q#9S:f#@p8%Kg;U4a%T:p?fAz<j>z=h;o#p6_>7${<(h$r?-3`>8#VA#'s?.#jBQ#r%WAoAU&}C_/l+kBR#s%bEo,~.~C})T4uFiDT-cEn,P/YHo+w(vFf'g+l6p'tE~7N)SJs&}Eu:@'X<g2a3gKU3Y3b@!6tAlA]&zLmAp&aGQ?j6sHk,^4TQ#g4yHWJv,tDx:i@}@jKp5w%o=e>e@}L|@Y$kKi$Y>nD[7f*jR#]7g*ZJT(W#mKc.RJXQ#f4xHnK{7k#QM?{(lR#[7f*!_rt`%[ix|$t/VQ#agxu]'#PVhX%W}ek$?H}wez&${jTv$ScRY$M4]V}u&%w~pd$~vnv#j#-sqbb)&sd^R$pZbo#vQ#U>mf^a}''oxyo#lo}]#z<lR#{noq}'(a]mh#hTkK1f$TlZn-)]qYV#diW:,5afbY$*XVvD`}s(,)Vnq]#+Tkc3!m@x)g]}~b%,!!a0x'Pn_ql#-!Tkc3m4T'udVlS$.U|y2XVvDy9T:o}Rpn%/Yh^D]qYV#X&_2ss|Wv#"),
(rowData% "w59o={Gp)<[7&w#x5v#4o8n#R%]7Y%U#S:OBp8W#Q#g;S,V%T:[;z9z<`'z$h;h#d+_>9!{<&n%r?/+`>:-VA##s?.#jB';WA]&:}CZBz+kB(<bE{&t)~CZ-X.uF],b$cEz&u)YHm']#vF`&q%l6;S/~7V%ASJj$u/c9w$~#u:]<Z9TJS?Y7Y<m-_(l=T#m(hKp.z.m=X&#P?!.{LW&+d@$.vAY&7|LX&,cGz'^#uHT$v#VQ#w%V%r6{$|0YJLT4WQ#v%U%oDdM[$kR#eM]$[Js@n,nKq.{.lR#dM[$!_rt`%[ix|$Y*Z>wPg_W%#PVhX%W}ek$r#Z$qyiV/${jTv$ScRY$x&{#wcuc:%w~pd$~vnv#W$1_j^],&sd^R$pZbo#`Et6alUsc&'oxyo#lo}]#x(`.XzYxh#(a]mh#hTkK5n%m]hT3)]qYV#diW:,7]znd$*XVvD`}s(,%]qyL+Tkc3!V&#oqZc4,!!aB`+PvmWm%-!Tkc3V2c&gd{wu#.U|y2XVvDa'c'][~iG/Yh^D]qYV#]#}&q`V^;"),
(rowData% "w5[>f8{GZ$d:[7?$x56~#o85;]7@#S:!/p86!g;Z'j.T:iEg#z<wHx,h;u,T*_>w#U#{<V$X$r?X$Y#`>;c$VAq&m&s?W$Z#jBR/g0WA~-w<}Cm$V-kBb+T#bEa&R6~Cl9p*uFx=P6cE`&Q6YHx,q$vFr&z-b9!<t:hEW#SJiE>X<~1g&k=Y.[+gKZ>u&l=r>}3~>[#[#zLP@p2XCn%j1kDP7d$_N`3P4bGmBS*tHo*s7UQ#[Kn/q6w=g:XJrD~$VQ#{(f7~L~?q2xA_)dAbNq8s0ZJEc$mKY>t&XQ#P?c$YQ#a'sBdN`'rB!oxyo#lo}]#Q<zP#alz_t'#a]mh#hTkK+|#TccU+$]qYV#diW:,=}lw{$%XVvD`}s(6/XZre$&Tkc3!sJS-m[eZj&'!!mS#t$u|]wi'(!Tkc3}%R#]YrZ6)`}s(XVvDm#X#Z{|]+*diW:]qYV#i$w'X~xk?+hTkKk^g^#R#_Kwjr^e&,lo}]#oxyo#t(Z._hgTh#-pZbo#sd^R$[5a-aUUjc$.tutQ$w~pd$YB#exV]f%/xaXd${jTv$l1Y+wUXm|#"),
(rowData% "w5o#]${GW#}#g;Y#NT:W$d#z<M$h;%I_>Q$({<8S&r?G1`>P#9VA9Ks?V#*jB)AWAP#:}C]#W#kB*BYHX%w#vFAg#l6n#[$SJo#]$X<_#%k=8R&gKt#|%~>R#4b@/*^NC;kDAg#aGBf#tH0?UQ#/@uH^$U%iR#_$V%YJn#[$z:X$e#lK9HoD;/XQ#0?uO.NzA74vO-MdND<oK_$V%mR#^$U%!Tqzj%~[q^%8Z&}igd7&icd]$d}YP$b%7Pbf]3'ewPz#`cvm#Q#G{nyq((a]mh#[wc[#j#|%X|{e7)]qYV#W]PJ*Ig}`e&*XVvDSql8>Cs~Vw&+Tkc3~UY'H)ykRU&,!!e#7]fQb)/diW:i}aFg$_%iorw6")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo464
