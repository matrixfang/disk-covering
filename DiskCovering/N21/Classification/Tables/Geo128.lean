import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo128
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "$1~X`xT$4DEaY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6rY`xT$!#$%&'()*+,-./g5e#g#i#k#m#o#q#s#0v#w=w=w=w=w=w=w=w=") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "#034~X`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6aY`xT$!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?Z?Z?Z?Z?Z?Z?Z?Z?") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "%4mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6EU#V#!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-d#.d#/d#0h#123RIn#q#t#w#z#}#Q$") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "',x#y#fZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8TiSRY)TZ`xT$wZ`xT$!#$%&'()*d#f#h#j#l#+o#T4T4T4") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% ",,eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3kjSRY)TiSRY)q%!#$%&'d#f#h#j#l#()s+*f#a8]8]8]8]8+") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "-,eiSRY)fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8fiSRY)WVZfo3S&!#$%d#f#h#&'d#(d#)V-*|6y6y6+]4n#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "+,eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8kjSRY)TiSRY)`%!#$%&d#f#h#j#'(d#)i.*f#a8]8]8]8+_4") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "+,YjSRY)Y[`xT$k[`xT$dlSRY)[WZfo3V#TZ`xT$fZ`xT$wZ`xT$`%!#$d#f#%&d#'d#()*{/e#g#i*a*a*R;+o*") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ",,TiSRY)TZ`xT$fZ`xT$_kSRY)uUZfo3_]`xT$p]`xT$R^`xT$[WZfo3q%!#$%d#f#h#&'(d#)d#*d#g5g5+X4j#m#") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "*,YjSRY)Y[`xT$RlSRY)R^`xT$[WZfo3V#TZ`xT$fZ`xT$wZ`xT$}$!#d#$%d#&d#'d#()*q2e#g#i*a*a*+[)s#") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "!,!TZ`xT$fZ`xT$okSRY)p]`xT$R^`xT$^e}ns8TiSRY)uUZfo3r%!#$%&'(d#f#h#j#l#)q2q2*U4+d#{6y6") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "',TiSRY)TZ`xT$|jSRY)|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$VVZfo3x#!#d#$%d#&d#'(){/e#g#*l#V-V-V-+x+s#") (by decide +kernel)
def path12 := DiskCover.AngleDag.certify (routeData% "%0U#V#rY`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6~X`xT$aY`xT$TZ`xT$!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?Z?Z?Z?Z?Z?") (by decide +kernel)
def fs : List Pattern := [[[2,3,15],[6,7,17],[10,11,19],[12,13,0],[15,17,19]],
[[2,3,15],[4,5,16],[10,11,19],[12,13,0],[15,16,19]],
[[1,2,14],[6,7,17],[8,9,18],[12,13,0],[14,17,18]],
[[0,1,14],[4,5,16],[9,10,19],[11,12,13],[14,16,19]],
[[7,8,17],[8,9,17],[12,0,19],[14,3,20],[17,19,20]],
[[2,3,15],[3,4,15],[10,11,19],[12,0,20],[20,15,19]],
[[0,1,14],[2,3,14],[5,6,16],[11,12,19],[17,9,19],[17,19,16]],
[[0,1,14],[3,4,14],[4,5,15],[6,7,15],[10,11,17],[12,13,17]],
[[0,1,14],[3,4,14],[7,8,16],[9,10,16],[11,12,18],[13,0,18]],
[[0,1,14],[3,4,14],[4,5,15],[6,7,15],[9,10,17],[11,12,17]],
[[3,4,15],[5,6,15],[9,10,17],[11,12,17],[13,0,19],[14,3,19]],
[[6,7,16],[8,9,16],[10,11,18],[12,13,18],[13,0,19],[14,3,19]],
[[3,4,15],[5,6,15],[8,9,17],[10,11,17],[13,0,19],[14,3,19]],
[[0,1,14],[2,3,14],[6,7,16],[10,11,18],[12,13,18],[17,10,16]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,16],[13,0,19],[10,18,19]],
[[3,4,15],[4,5,15],[6,7,16],[9,10,17],[12,13,0],[16,17,15]]]
def ts : List Trace := [path0,
DiskCover.Shared.path8,
path1,
DiskCover.Shared.path11,
path2,
DiskCover.Shared.path12,
path3,
path4,
path5,
path6,
path7,
path8,
path9,
path10,
path11,
path12]
def db : List (List Row) := [(rowData% "[7#%x5(&o8g$U#]7$&S:P#+p84<g;X#AT:0R$z<e#$h;W#B_>La${<d##r?%R#`>Q#(VA(e#s?b$CjB?Z#WA'd#}CW$-kB@Y#bE5+~C(IuF'%cELp$b9x$<t:^#v#fKX&]#}>(f$a@g$/]Nl$u$jDR$V#|E7{$SQ#j#Q&aG(&o6'%jKW&[#`Nm$t$UQ#k#R&#Tkc3!&!Zfq3$!!i$Q#iYy|.%!Tkc3c#2Tu~R)&^rf.XVvDg#a#Vism+'b^y?]qYV#.Dw_Pt%(fx]Q#a]mh#9_$Xgyc-)jdpc#ewPz#U#X#cjgw)*n~Su#icd]$[$B{nRd-+rjgW$m}vn$E+qi{y%,vUzi$qiZQ%h#f#mit[,-zp^{$uTnc%/S#]Sie'.~[q^%yoQu%Ft$e]W}/"),
(rowData% "[7J<x5S#2o8+o#]7I;S:5<p8?1g;[#@T:M^#z<1$h;)=_>)${<)r#r?'#`>*#VA%%s?($jB!#WA&&}Ci$MkB!$bEH)~C48uFT#1cE8s#b9J^#t:c#DfK[$<X<e##k=:q#yL|#n#jDz$8|E^#j#SQ#Z&T#aGS#2o6T#1jK]$;|L}#o#UQ#Y&S##uTnc%zp^{$+L{Xmg&$qiZQ%vUzi$S#T#{]zc)%m}vn$rjgW$S#,_um]'&icd]$n~Su#Y$?wTzW-'ewPz#jdpc#9;TUSr%(a]mh#fx]Q#1p#khd`*)]qYV#b^y?$%yp]6*XVvD^rf.$#oia/+Tkc3!&$aog.,!!i$KiYy|.-!Tkc3Z#0wRbX(.^rf.XVvDk#c#{pnU,"),
(rowData% "[7o;r+x5DZ#o8T*d#]7w%o&S:X*l'p8o&{2g;y+1T:W*m'z<q*T'h;x+2_>[#u1{<p*S'r?n%T(`>b(S%VAf.V)s?z+n.jBn%0WAU$|'}C|#BkBr$~3bEn#1~C}#AuFCY#cEo#2~7f?T'b9r.f1SJZLc,}>o)p.a@k/k(]NY7V(tAm0W#WCc(q3pO~6h2aGDZ#o6CY#WJYLb,`NZ7U(rOP7i2#!!c<h*VPVk|$$!Tkc3{-Z%TeeU`#%^rf.XVvDw._-oT}ru#&b^y?]qYV#q#]'wh|q<'fx]Q#a]mh#W#e'{h_y<(jdpc#ewPz#|+q,TVbqi#)n~Su#icd]$Q,P%eRkrT#*rjgW$m}vn$b8h'uW~ld$+vUzi$qiZQ%t'n'RfUVI,zp^{$uTnc%p&^3grRty#-~[q^%yoQu%0Q#ZjmZ'.SwTp%}ZeW&LIo}sS("),
(rowData% "w5{)V:{Gf1u%[7U#o,x5p,Lo8BZ0]7S:d*S:t(}-p8AY0g;U7d%T:u(|-z<S&f$h;s#^*_>b#1{<{+v;r?GG`>c#2VA-Ms?HHjBm:[-WA.N}Cq+z#kBP&o'bEg1t%~C]%_6l6u$Q;~7Z;Y$SJ~=]=X<c5s-k=v'_>yLj/QJWCl>m'jD|.b4SQ#kKu.}Ef1u%sHg1t%WJP>[=|Lk/RJUQ#jKt.!uTnc%zp^{$j){=a_P}Q%#qiZQ%vUzi$v-k-}|pRs#$m}vn$rjgW$b9u'uxlmi$%icd]$n~Su#f)[$RPZtG&ewPz#jdpc#`0b1T{UuY$'a]mh#fx]Q#`$t,_YYbW#(]qYV#b^y?i*W<PylXz$)XVvD^rf.<7ZPmj%*Tkc3!<'ccrw$+!!y:^,kajst$,!Tkc3q/s%RuYai#-^rf.XVvDs4i2Z]uzm$"),
(rowData% "w5$$[711x5s5t2o8'3]722S:m5j(p8(4g;k&l(T:}*_,z<w)r%h;j&m(_>e+T#{<v)s%r?u&_8`>d+S#VAY$k-s?W+BjBn&X*WAQ-h%}CU&k+kB|.t/bEY*m'~CV&j+uFS/d.cEZ*l'`@c&~8rAT+A[Nf/q9sAX&`)VCm3m']Nt7s#`GT/e.n6t5s2SQ#q(W?w:j>r%gR#k>s%`N]Ed;UQ#p(X?hR#j>r%!]qYV#njQ0$$t`i0#XVvD^rf.c5U3mZgYr$$Tkc3!,#y|fS#%!!s5W(Xt[cY$&!Tkc3i/q%idUfh#'^rf.XVvD]%y$g`qP7(b^y?]qYV#m#w&]oYk:)fx]Q#a]mh#n&Z7ywZU^$*jdpc#ewPz#b-].q^[Pt#+n~Su#icd]$p1o&iijXr#,rjgW$m}vn$S3Y&q}[Xx#-vUzi$qiZQ%S&|%ZqVg=.zp^{$uTnc%x&Q4TRZe}#"),
(rowData% "[7E#x5:S#o87Q#]7F$S:(Ap8@!g;49T:J*z<!#h;q$X#_>$#{<!$r?$!`>#$VA$!s?#!jB$$WA#!}CQ$_$kB##bE34~C/)uFY#:cEGQ#b9)R#t:=!fKFQ#u:3:X<S%?gKg%(jDa$U$|EZ#@SQ#j%g#aGZ#9o69T#gR#A;hR#B<jK[&LUQ#k%f##a]mh#fx]Q#-U#au`l'$]qYV#b^y?0OcaPQ'%XVvD^rf.FA}wvR'&Tkc3!]#1sT|f('!!q$V#Rk}w/(!Tkc3$!mZx*)^rf.XVvD!$izv%+fx]Q#a]mh#!$Z{q*,jdpc#ewPz#S$]$ge]y0-n~Su#icd]$A,sqhh%.rjgW$m}vn$Q$9_^]X,"),
(rowData% "z<q$W#_>8){<.2r?<1`>.X#VA@!s?;2jB$R$WA?!vFr%Y$l=|$H~>COzLq%*aGs%Z$TQ#r%Y$YC#Q$UQ#$R$VQ#q%*}Lp%)'!!q$W#Rk}w/(!Tkc3D*oUar%)U|y2XVvDHHakbt'*Yh^D]qYV#&2_agt#+^SqU#a]mh#=R$RU^i,/xaXd${jTv$r%Y$gYRg7"),
(rowData% "w5a#P&{Gn#]#g;G/z<d#Z#h;b$~#_>U$0{<V#f#r?n#M`>m#?VAp#l#s?a&'jB7t#WAq#m#}Co#[#kB8u#l6`#~%SJa#P&X<a#P&TJ`#~%Y<y#p#l=0.hKW$e#P?:2c@p$T#iKX$d#lDn#]#`No#[#uHo#[#aNn#]#!PVhX%Qh~W%/]'Zypk<&sd^R$fYhy#G/yPzf&'ewPz#fYhy#v%EcTRY5(a]mh#bnTh#OW#_yiv))]qYV#^SqU##l#qpY]**XVvDYh^Do$r#oPad0+Tkc3U|y2Z#)aorw',!!V$:azc|,"),
(rowData% "w5@_%{Gr#@x5%Dz<Km#h;|$Y%_>f#H{<Ll#r?x#d#`>g#GbE]$p%~Cy#e#uF_#Q#cE$y#YHw#-vF^#o#l6|$Y%SJ}$Z%X<}$Z%TJ|$Y%b@y#e#zLx#d#kDx#d#{Ly#e#~E^$w#bG!=rO_$Y#uH%3q6c$GsO^$Z#!_rt`%`T]`%S#}%e]eb6#_rt`%Qh~W%%DwQau%'sd^R$tutQ$x%l#i_U`7(oxyo#pZbo#;Eukbz&)k^g^#lo}]#3[$Phks--!!V&[$aQPZ7.U|y2Tkc3a#Hsf`U*/Yh^DXVvD:c#VYei)"),
(rowData% "w5IX&{Gd#Gg;;?z<v#0h;Q#~$_>~#G{<q#Ar?Kn#`>q#.VA;Q$s?w%T$jBw#b#WA<R$YHe#HvFv#c#l6JW&SJIX&X<IX&TJJW&Y<g$9l=(4hKl$(P?0<c@z$5iKm$'YCv#c#`Nw#b#cGw#b#aNv#c#!{jTv$|{ku$^$a%cR]j6&oxyo#bnTh#;?Xf{a&'a]mh#bnTh#x$p$iuhf5(]qYV#^SqU#/h#yR^w))XVvDYh^DFb#yaXY**Tkc3U|y2]%$wgs_0+!!c$@VeR^./lo}]#k^g^#3Z$}bmi-"),
(rowData% "S:?/g;d#Z#T:j$U$z<U$2h;V#f#_>n#M{<m#?r?p#n#`>a&'VA9v#s?q#o#jBo#^#WA:w#YHa#T&vFn#_#t:y#n#W<0.fKW$c#k=:0}>p$T#gKX$b#WCn#_#^No#^#aGo#^#_Nn#_#tH`#S&UQ#a#T&y:a#T&VQ#`#S&%sd^R$fYhy#?/Zman%&ewPz#fYhy#~%Kqhx^6'a]mh#bnTh#OU#iSsm)(]qYV#^SqU##l#qpY]*)XVvDYh^Do$t#Z^`m0*Tkc3U|y2X#)sdyn'+!!X$:ggpW-/lo}]#k^g^#/c'aYkZ="),
(rowData% "{G%Jg;Km#T:|$Y%z<h#Jh;Ll#_>x#f#{<i#I}C]$r%kBy#g#bE_#Q#~C$y#uFy#-cE^#o#YH@Z%vFt#@|>y#g#xLx#f#VCx#f#yLy#g#jD^$y#|E!=pO_$[#aG%3sHc$IqO^$]#tH|$Y%UQ#}$Z%y:}$Z%VQ#|$Y%!_rt`%Qh~W%%J}aZe&&sd^R$tutQ$x%l#i_U`7'oxyo#pZbo#=C]Z_z&(k^g^#lo}]#1`${m}U.,!!V&[$aQPZ7-U|y2Tkc3a#Hsf`U*.Yh^DXVvD<c#Tzjn)/^SqU#]qYV#U#y%{y~{5"),
(rowData% "S:5;g;x#0T:U#W%z<~#Gh;s#A_>Kn#{<q#.r?;S$`>w%T$VAy#d#s?<T$uFg#JcEx#e#YHK]&vFf#It:g$9W<(4fKl$(k=0<}>z$5gKm$'tAx#e#^Ny#d#}Ey#d#_Nx#e#tHL[&UQ#K]&y:K]&VQ#L[&%oxyo#bnTh#5;qyXn%&a]mh#bnTh#~$x$anmk6']qYV#^SqU#-h#a_Xw)(XVvDYh^DFb#yaXY*)Tkc3U|y2]%!o^}d0*!!e$@]Q`h..lo}]#k^g^#3_$Rmi}-/pZbo#oxyo#b$c%ZyPQ7"),
(rowData% "w5y#f#{GZ$o%g;i#JT:x#g#z<Lm#h;h#I_>|$Z%{<Kl#}C%=bEt#?~CBd%uF^#n#cEy#.YH$v#vF_#R#l6x#g#SJy#f#u:y#f#TJx#g#~>}$Y%zL|$Z%kDa$H}E%4qO[$Y#bG!>tH[$v#rO]$Z#mD|$Z%}L}$Y%!!!T&X$Zer~6&lo}]#k^g^#1a${m}U.'pZbo#oxyo#=D]Z_z&(tutQ$sd^R$x%m#i_U`7,Qh~W%_rt`%%=idQV%-`T]`%_rt`%S#S&i}[R7.dooq%c^Xr%<b#Tzjn)/hZST&gxkT&a#EiT]P*"),
(rowData% "w5;A[7v#0x5Q#|$o8~#G]7q#AS:Kn#p8q#.g;;Q$T:w%T$z<w#d#h;<R$jBe#HWAv#e#}CIX&kBd#Gl6g$9~7(4SJl$(c90<u:z$5TJm$'l=v#e#zLw#d#uAw#d#{Lv#e#p6IX&UQ#JW&mDJW&VQ#IX&!oxyo#bnTh#;A}[rj&#a]mh#bnTh#x$n$s~q]5$]qYV#^SqU#/h#yR^w)%XVvDYh^DFb#yaXY*&Tkc3U|y2]%$wgs_0'!!c$>VeR^.+lo}]#k^g^#3]$Phks-,pZbo#oxyo#^$a%cR]j6"),
(rowData% "S:w<Q.g;o*x#T:u%_'z<k(-h;R#}(_>]+a${<~&u,r?o%o%`>x&T$VA]&q(s?b+W#jBd*g,WA[&p(}Cx$o#kBU&b%~CS;h:t:l@s(W<v%^'fKeDd#X<x',k=j#h,gKe)_,~>b&d&b@s'f$zL`#{(XCk.S)kD}=y8_NhJt1}La#z(aNiJu1kKxKx*%!!w<Q.ezxu~$&!Tkc3e.e%]p]yb#'^rf.XVvDm)q(wenQS#(b^y?]qYV#]&V/qSete#)fx]Q#a]mh#Y#s'cWt_>*jdpc#ewPz#U'i'TcWgF+n~Su#icd]$p.u%_]SUc#,rjgW$m}vn$~(r#etXzD-vUzi$qiZQ%S;h:oTptp%")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo128
