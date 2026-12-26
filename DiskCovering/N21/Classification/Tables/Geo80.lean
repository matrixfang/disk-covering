import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo80
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% ")-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6l$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "..TiSRY)TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$e&!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "--~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "-0mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.h#PBPBPBPBPBPBPB/x9") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "(-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3Z$!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "'.eiSRY)fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8x#Y[`xT$k[`xT$|[`xT$wZ`xT$!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,}(e#g#-z#V-V-") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ")-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&_xxTf6l$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% ",-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$_xxTf6q%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "$-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "*-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6}$!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "$-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf6D!#d#$%d#&d#'d#(d#)d#*d#+d#R;,U;i#l#o#r#u#x#") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "*-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$|wxTf6}$!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#") (by decide +kernel)
def path12 := DiskCover.AngleDag.certify (routeData% ",4TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$Y[`xT$k[`xT$|[`xT$wZ`xT$a%q%!#$%d#f#h#&'d#(d#)d#*+,q2e#g#-j#V-V-mCcCcC./0d#f#1i#s+23") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[4,5,15],[8,9,10],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[10,11,17],[7,9,17],[14,3,15]],
[[0,1,14],[4,5,15],[7,8,9],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[6,7,8],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[5,6,7],[12,13,0],[14,3,15]],
[[2,3,14],[3,4,5],[11,12,18],[12,13,0],[0,14,18]],
[[2,3,14],[7,8,17],[12,13,20],[0,14,20],[18,11,17]],
[[1,2,14],[4,5,16],[10,12,20],[0,14,20],[14,15,16]],
[[0,1,14],[5,6,15],[6,7,16],[8,9,16],[14,4,15]],
[[2,3,14],[12,13,0],[9,11,18],[0,14,19],[18,12,19]],
[[2,3,15],[12,13,0],[7,9,17],[6,17,16],[4,16,15]],
[[4,5,16],[12,13,0],[9,11,18],[8,18,17],[6,17,16]],
[[1,2,14],[12,13,0],[8,10,18],[18,12,19],[0,14,19]],
[[2,3,15],[11,12,13],[7,9,17],[6,17,16],[4,16,15]],
[[0,1,14],[11,12,13],[5,7,16],[4,16,15],[2,15,14]],
[[0,1,14],[2,3,14],[6,7,16],[8,9,16],[14,15,16]]]
def ts : List Trace := [path0,
path1,
DiskCover.Shared.path35,
DiskCover.Shared.path58,
path2,
path3,
DiskCover.Shared.path61,
path4,
path5,
path6,
path7,
path8,
path9,
path10,
path11,
path12]
def db : List (List Row) := [(rowData% "[7Y*},x5p@v.o8b+V*]7&Y0S:W2n'p8c+U*g;~0p)T:s2Y2z<p&Q.h;e.L_>n&h2{<]F_0r?e%n.`>o&i2VAs2t*s?d%o.bEm4s(~Cr2u*uF]+gLcEl4r(l6e7n?~7V*]%SJj?c<X<k$u(k=jA[$gKP?h&tAr2u*jDs2t*aG[+fLo6]+gLWJk?b<x:;y7jK~>i&#icd]$br{U$zHx#wRPV`&$ewPz#^Wis#^+S(u^WwZ#%a]mh#YlUb#t(t/VSchq#&]qYV#UQrOs#z9mPRjo$'XVvDQf_>s)U-m{}]h#(Tkc3|yz,mAY$}gypW%)!!T*y%ZqziK*|yz,Tkc3_/y%Pw{}g#-fx]Q#mitW#y#i1_`avq#.jdpc#qTXj#`+sEkbZ]y%"),
(rowData% "w5s%q#{GQ#P#[70*x5+4o80.]77(S:-Dp8/-g;5R$T:p#9z<b#V#h;/f#_>d#H{<D^&r?Y#M`>e#GuF0W#cEZ#NYHR#OvF/X#l6h%S$~7*/SJa%c$X<D;k=@X%gKb#l$|EY#M^NZ#Nc@Z#N_NY#MWJ`%b$x:}#+jKc#m$!c^Xr%dooq%q$q$}Z~v4#Tqzj%`T]`%&<P^~y$$PVhX%[ix|$)4qceW$%{jTv$W}ek$;8PVpq%&w~pd$xaXd$U$i#mWjk.'sd^R$tutQ$p#1ei}x*(oxyo#pZbo#Af%kjrY1)k^g^#lo}]#,t#wQql*.!!i#+inkv)/U|y2Tkc3D*oUar%"),
(rowData% "[7Y*},x5p@v.o8b+V*]7&Y0S:W2n'p8c+U*g;~0p)T:s2Y2z<p&S.h;e.L_>l&h2{<]Fa0r?}*b0`>m&i2}Cu2[%kB|*c0bE{4y(~Ct2]%uF]+gLcEz4x(l6e7n?~7V*]%SJj?c<X<k$u(k=jA[$gKP?h&b@|*c0WC}*b0aG[+fLo6]+gLWJk?b<x:;y7jK~>i&#icd]$br{U$zHx#wRPV`&$ewPz#^Wis#^+S(u^WwZ#%a]mh#YlUb#t(t/VSchq#&]qYV#UQrOs#z9mPRjo$'XVvDQf_>s)W-VY}fh#(Tkc3|yz,oAW$s{htW%)!!k/V$oPcph#,b^y?i}aFw)V-gRPSh#-fx]Q#mitW#V$V,qY`TU#.jdpc#qTXj#n+mE_]wly%"),
(rowData% "[7%a#x5[%>o81X#]7EW#S:n#4p82W#g;p#*T::[$z<Q#Ch;T#=_>Q#n#{<w%EjB2`#WAR#o#}CX#U#kB1a#bE{#5~CW#V#uFT%R%cEz#6l6*n%~7J)SJQ#w%X<>6k=t$i#gKX$|#~>R#o#tAQ#n#aGS%Q%o6T%R%WJR#v%x:V#y#jKW$}##}ubp$vUzi$`%}#Zfev5$yZ~^$rjgW$U#!ewut'%uok{#n~Su#^#E{dat)&qTXj#jdpc#W#S$euoZ.'mitW#fx]Q#$`#XPyy((i}aFb^y?u$d$eX~i3+!!c#0VysV),|yz,Tkc3H,qb]Z&-Qf_>XVvDDBe^f}&.UQrO]qYV#X#g%e}fq3"),
(rowData% "[7V#@x5Q#}$o8JJ]7`#!S:1k#p8IIg;?P$T:U$~#z<p$6h;(z#VA^$;s?w$b$jBf#d#WA_$<}C9z#kBg#e#bE>W$~C:{#uFV&^#cE=X$l6S%n#~7,?SJy$_$X<:%k='}#gK3x#l=w$b$b@v$c$aGU&_#o6V&^#WJx$^$x:g$6jK4y##V|Xe%~[q^%&m%ylme4$RbuR%zp^{$7JeR]S'%}ubp$vUzi$Y#BsiZW)&yZ~^$rjgW$t$!Rw]Z0'uok{#n~Su#j$f#RdfU1*]qYV#UQrO:|$waYU1+XVvDQf_>HIywa}',Tkc3|yz,N7ZSke'-!!V#-a`Uv'.|yz,Tkc3i%Jyp`x3"),
(rowData% "w5$![7e#2x5b#q$o8Fk#]7d#1S:S$s$p8f#?_>j#q#{<S#Y&r?|#<`>k#p#VAx#5s?}#;jB^#[#WAy#6}C5n#kB_#]#bE{$W%~C6o#uFy#EcE6w#b9BKt:X%g#SJx%;u:S#Y&k=T#Z&|E`%a#pOa%`#aGx#Fo6y#Ep69z#WJy%<rO`%a#!Zhlv%`T]`%$!Wl],#V|Xe%~[q^%$R%a}vi1$RbuR%zp^{$?Z#oeZR)%}ubp$vUzi$j%T$TqTU7(ewPz#^Wis#n$h$VQYS4)a]mh#YlUb#3U#ytj~'*]qYV#UQrO&OXmpU'+XVvDQf_><GRPZU',Tkc3|yz,J3mv}x&-!!a%h#PdSY3.|yz,Tkc3_$R#Ve_{."),
(rowData% "w5[#a#{Gb#j#[7'4x5;7o87(]7(3S:3+p8*/g;f#1T:c$d%z<OMh;g#2_>1Y#{<P#Nr?Z#K`>2Z#uFu$_%cEY#LYH8e#vFr#+b90*t:~#o%SJq#v%a@Y#L]NZ#K`GQ#S%rHL(fR#(}$o6w#IVJp#w%gR#'|$~EZ#K`NY#L!w~pd$xaXd$n$+Zsdv.#icd]$tutQ$A%crTj%$ewPz#pZbo#1-gbbY$%a]mh#lo}]#+9iSux$&]qYV#^SqU#Lt%mQ}^5'XVvDYh^D8=ial{%(Tkc3U|y2@-T]Sk%)!!k#0oZxQ*.lo}]#k^g^#k#Z&}bWQ5/pZbo#oxyo#[#Z#gsw~*"),
(rowData% "[7tv$e>x5Wp&Q[(o8nh#n9]7eDv_#S:^n$`Op8{S%U]$g;lMnU%T:_n$aOz<}<Ys#h;wq#]I_>q:~}#{<ok&e_&r?om#rk#`>p:P~#VAZd$[=s?nm#sk#jB_o$PGWAYd$]=}CjDcd+kB^o$~F~7aS$cBb9[k#ut$SJS9Wg%X<YEc]$k=lW'Yk$yLw{'w/jDkDbd+fR#jDcd+o6Xp&R[(VJrd'aX%gR#kDbd+WJw{'w/|Lv{'v/#ewPz#pZbo#|g)lm']T`ahQ#$a]mh#lo}]#YEfw#Xj`{S,%]qYV#hTkKm6f[%kkuxm2&XVvDdiW:qp#^V$u}[Uv/'Tkc3`}s(u^$|JV^o~g.(!!aU'e`$Pjg|]<)`}s(Tkc3}S#]4][crw'*diW:XVvDkFgOyjccd(+hTkK]qYV#T-]c#yv~hV),lo}]#a]mh#xc%cm*u^jQwP#"),
(rowData% "w5[%x${G]$Y#z<Bx#h;T%y#_>q%({<1y#r?&#`>!*VA&$s?%&jB$(WA%!}C_#Z$kBz%8bE!k$~C^#Y$uF^#Z$cE!j$YH[$Z#vF_#Y$l6]%y$SJ[%x$k=1!}>*OgK*P#~>x%Bb@!#zLy%?uA!#XCy%={Lx%@WJ]%y$[<S%x#jK)O!k^g^#lo}]#OS&]aXm7'!!u%!__vd5(U|y2Tkc3a%P$uV]Q6)diW:XVvD&(yh|E*hTkK]qYV#!(Xke?+lo}]#a]mh##(e}kA,pZbo#oxyo#l$q$Pt`]5-tutQ$sd^R$^#2Pw|{(.xaXd$w~pd$^#1Pw|{(/|{ku${jTv$MOcY|T)"),
(rowData% "[71T#x5Q%[#o8S#<]72S#S:O-p88Cg;p$?T:T%Q%z<v#t#h;q$@_>=Y${<w#u#r?>Y$`>>Z$VAw#r#s?=Z$jBs%FWAv#s#uF:o%cEp$0b9>*t:S$_%SJg#f%_GQ#U%m6R#V%WCr%E|Eq$/pOR#T#o6P$x#VJf#g%TQ#9l#rOQ#S#bG:9UQ#:m##icd]$br{U$b%)yrWa3$ewPz#^Wis#C9uuxl&%a]mh#YlUb#9OPpjs'&]qYV#UQrO4p%_[l{4'XVvDQf_>JU#qq[[)(Tkc3|yz,Z#5_fPi()!!Z#!mho[(*|yz,Tkc3Z#8V]Zn(+Qf_>XVvD{#i$V~`T2.jdpc#qTXj#W$}%Z^RS9"),
(rowData% "[7w#V$x5|$'o8Ao%]7v#U$S:=V#p8AU#g;U$>T:.r#z<h#2h;Bv#_>f#^#{<i#1r?;~#`>T$5}C:z#kBV%R%bEk#h#~C9{#uF}$(cEj#i#b9c#h$t:2>fKr#{#_G|$'m6}$(b@<P$WCU%Q%^Nk$R#P?=s#_Nj$Q#{LX%A[<e#Z#|LW%BjKs#z##RbuR%zp^{$U#P$wrrr-$}ubp$vUzi$h$i#mmsQ1%yZ~^$rjgW$^#!wypo(&uok{#n~Su#x#U#ocSW-'qTXj#jdpc#Gf#k[Ro*(mitW#fx]Q#$n#TYle*)i}aFb^y?i#d$]VSp0,!!o%V#{i~s4-|yz,Tkc3R#4Rsbn'.Qf_>XVvDc#o#usxy,"),
(rowData% "[79|#x5o$c#o8>W$]7:}#S:}#z#p8=X$g;m%6T:|#{#z<X#:h;Q#F_>FR${<r#'r?8g#`>x#;VAW#k#s?7f#jBz#BWA=Q$uFn$b#cEu$^%W<j$Y#j=<3xLP$m#_Go$c#m6n$b#WC{#A|Et$_%pOJl$uAu#8qOIm$_NKS%Q?T#f#`NLT%|L~#l##Tkc3|yz,V$;kqjz,$!!V#+a`Uv'%|yz,Tkc3a#.w|qn(&Qf_>XVvDo#a$Vhho0'UQrO]qYV#(_#mf_p((YlUb#a]mh#M{#wUo{,)^Wis#ewPz#b#Li~[h**br{U$icd]$n#&ozve*+f^`h$m}vn$h$`#X_yl0.~[q^%V|Xe%(p&wq^P:"),
(rowData% "[74R$x5Y%9o8=a#]7?d#S:d#k#p8!r$g;x#<T:e#j#z<t#5h;y#;_>Y#W#{<u#6r?5j#`>Z#X#VAa%r$s?6k#bEH+~C)]#uFLu$cEG,~7.=b9>c#SJIE_Gv$Km6w$LtA`%s$jD*[#pOX%f#qOW%g#aG{#x#TQ#]#4p643WJJFUQ#[#3#m}vn$f^`h$v$i#s^}b2$icd]$br{U$[#%T[ge(%ewPz#^Wis#d#W#XTy_+&a]mh#YlUb#5OuZxi'']qYV#UQrO&OXmpU'(XVvDQf_><Ccnhr&)Tkc3|yz,F3adPf&*!!u%W#__vd5-b^y?i}aF@R#cg_^(.fx]Q#mitW#&P%_Yf`1"),
(rowData% "w5h#f#{Gy$'[77r#x5i#g#o8V$~$]78s#S:R#Cp8(_#g;X$2T:Me#z<i#0h;b#a#_>Fw#{<h#/r?1R$`>Q$7}Ct#V$kBh#S&bEx$(~Cu#U$b9[$q#t:%AfKa$O{Ey$'qHx$(b@2Q$WCi#T&^Nx#Q$P?]#`#_Ny#R${LU%A[<Ep#|LV%BjK`$P#!XVvDQf_>a#l#m[zk,#Tkc3|yz,R#-k`s^'$!!m$[#ubdc/%|yz,Tkc3X#<e[wn(&Qf_>XVvDZ#u#T_ZQ-'UQrO]qYV#(o#}{ff*(YlUb#a]mh#Ci#qrhn*)^Wis#ewPz#b$k#u[~l0,vUzi$}ubp$^%|#eSrm5-zp^{$RbuR%S#~#icsm-"),
(rowData% "w5Ao%{Gl$p#[7=V#x5AU#o8U$>]7.r#S:h#2p8Bv#g;f#^#T:i#1z<;~#h;T$5VA<Q$s?V%R%jBm#j#WA;R$}C_$;kBl#k#bEm$q#~C^$<l6c#h$~72>SJr#{#{El$p#qHm$q#l=<P$b@U%Q%zLk$R#Z<=s#{Lj$Q#iKX%Af9e#Z#jKW%BWJs#z#!}ubp$vUzi$^%}#eSrm5#yZ~^$rjgW$^#!wypo($uok{#n~Su#x#U#ocSW-%qTXj#jdpc#Gf#k[Ro*&mitW#fx]Q#$n#TYle*'i}aFb^y?i#d$]VSp0*!!q%P#RV]~4+|yz,Tkc3R#8q`vx',Qf_>XVvDBP#i}aZ(-UQrO]qYV#0]$}^Yk-"),
(rowData% "w5Oo%[7%*x5%!o8/6]71'S:)&p8))g;=>T:l#z#z<G*h;>=_>E[${<H)r?%+`>,'VA$3s?<#jB,+WA0&kB_%R#l6T#n%~76#SJh#q%c98-u:u#w#TJ[$j#~><c$b@7.zL%n$uA10XCh%G{Ly%:WJu%U$|Lt%V$!_rt`%[ix|$Oo%iPZn4#PVhX%W}ek$)*TQfS#${jTv$ScRY$?0cSY]%%w~pd$~vnv#1%mQkl#&sd^R$pZbo#Y$^#akVr.'oxyo#lo}]#+5qzVb$(k^g^#hTkK$d$mvqP.)]qYV#diW:(1o[Vq#*XVvD`}s(>5a}lf%+Tkc3!:'uWyn$,!!_%R#yvu}2")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo80
