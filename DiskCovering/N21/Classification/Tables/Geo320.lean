import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo320
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "-5TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$k[`xT$|[`xT$_]`xT$Y[`xT$r%S&T&!#$%&d#f#h#j#'(d#)d#*V-+f#,d#-d#u@m@m@m@./0d#f#1i#s+234yJ") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ",3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)q%r%!#$%&'(d#f#h#j#l#n#)*d#+d#,d#w=w=w=-./R;e#g#0m#V-V-}K12tCw#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "!4!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TiSRY)p]`xT$R^`xT$^e}ns8_]`xT$!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<e<e<012d#f#3i#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% ".0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$e&!#$%&'(d#f#h#j#l#n#)*d#+,-V-e#g#.j#V-V-cFXFXFXFXFXF/m?") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)~$`%!#$%&'d#f#h#j#l#()d#*d#+d#,d#w=w=w=-./w=e#g#0m#V-V-}K12jFw#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "!3!YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8mX`xT$~X`xT$aY`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)aw^hx:!#$%&'()*d#f#h#j#l#n#p#+,d#-d#./0{/e#g#1s+s+jJaJaJaJaJaJ2") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "+2TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$k[`xT$~$`%a%!#$d#f#%&d#'d#(d#)d#*+,g5e#g#-j#V-V-mCcC./01jFw#z#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% ")1~X`xT$aY`xT$YjSRY)pkSRY)p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$l$k[`xT$|[`xT$_]`xT$Y[`xT$!#$d#f#%&d#'d#{/{/()*d#f#+i#s+s+,-./k?v#e#g#i#0i.i.") (by decide +kernel)
def fs : List Pattern := [[[9,10,17],[12,13,19],[0,14,19],[14,3,15],[5,16,15],[16,8,17],[17,18,19]],
[[4,5,15],[7,8,17],[12,13,20],[0,14,20],[14,3,15],[10,19,17],[16,17,15]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[10,11,18],[12,20,18],[14,15,18]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[11,12,19],[17,10,19],[14,15,19]],
[[0,1,14],[2,3,14],[4,5,15],[9,10,18],[10,11,19],[12,13,19],[14,15,18]],
[[9,11,18],[11,13,19],[8,18,17],[6,17,16],[4,16,15],[2,15,14],[0,14,19]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,11],[12,13,20],[0,14,20],[14,15,16]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[8,9,17],[10,11,12],[15,16,17]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,18],[9,10,18],[10,11,12],[14,15,16]],
[[1,2,14],[7,8,16],[12,13,19],[0,14,19],[14,3,20],[20,6,16],[14,16,19]],
[[4,5,15],[7,8,16],[10,11,18],[0,14,20],[3,15,20],[15,6,16],[20,16,18]],
[[2,3,14],[3,4,15],[5,6,16],[12,13,19],[0,14,19],[16,8,20],[19,15,20]],
[[0,1,14],[2,3,14],[7,8,17],[12,13,19],[13,0,19],[8,10,17],[18,19,17]],
[[3,4,15],[5,6,15],[6,7,16],[9,10,17],[12,13,0],[14,3,20],[16,17,20]],
[[0,1,14],[2,3,14],[3,4,15],[10,11,17],[11,12,13],[8,17,16],[15,6,16]],
[[0,1,14],[2,3,14],[3,4,15],[9,10,17],[12,13,0],[15,6,16],[7,17,16]]]
def ts : List Trace := [DiskCover.Shared.path21,
path0,
path1,
path1,
path2,
DiskCover.Shared.path39,
path3,
DiskCover.Shared.path40,
DiskCover.Shared.path23,
path4,
path5,
path6,
DiskCover.Shared.path41,
DiskCover.Shared.path25,
DiskCover.Shared.path17,
path7]
def db : List (List Row) := [(rowData% "w5h@~?{GV&l3g;%-T:RIb,z<uGb,h;&._>(){<..r?*%`>'*VA8:s?)&jBc.X/WAQ-TJ}Ce$]+kBf*m#bEZ&k1~Cr6v'uFS1k1cEY&j1YHU*}$vFh$Y+UCz%t0hD_4d%[Nb0Z4_Gm3`(qHP&o0RQ#l7^*n6i@P@UJWM~&SQ#o.~:VJXMP'w:QIc,iKU&b1n=QHV,|L{Ch;jKV&c1}LzCi;wAk,lJaNa9T1bN|*^CWQ#}*_C!oxyo#lo}]#b<lQ#s_PXx'&Tkc3!}Hn,weZUa&'!!yGU,kqbiZ&(!Tkc34&VpT}#)`}s(XVvD$&Ti]0*diW:]qYV#0>Tx{S%+hTkKk^g^#a#]W#_T^er',lo}]#oxyo#Q(y,mb`g`#-pZbo#sd^R$h2s+]q[wR$.tutQ$w~pd$^5!gedfS$/xaXd${jTv$n,[(Z~TT`#"),
(rowData% "w5Z,y:{Gd%P$S:!#g;[-g*T:^Cd*z<Q(X#h;z#x'_>b*w${<e#b1r?v)l4`>c*v$VA#'s?(%jB%'WA2%}C*+kB&(bET#z%~CcK}.uFV*l$cES#{%YHu$)vFEX$W<X/l$j=m&Z0fKt3l-a@q)q4sA/,]Nb)z4`G`)6rH@v#fR#q(c#o6Y,x:VJ{2]<gR#p(b#WJz2[<x:_Cg*jKb2u3mDjKr.aNkKs.bNWDX(lKXDW(!c^Xr%`T]`%u(y<]~fP~$%{jTv$ScRY$!#Wl],&w~pd$tutQ$jN$ZjS`u&'sd^R$pZbo#|)p&_oTpO(oxyo#lo}]#|(j._tfPj#)k^g^#hTkK<d7Xv{P_$*]qYV#diW:&+gSuS#+XVvD`}s(.+aWyi#,Tkc3!.%sin`#-!!gLR+cZcYs&.!Tkc3R)_#gbjkD/U|y2XVvDP$P$TXh}/"),
(rowData% "w5V*c2{Gb,P#[7>o'x5W(i#o8[%i*]7l+d%S:`-e%p8U'~'g;^(Z$T:f*S*z<f)b#h;'`*_>p#^#{<T#`%`>a+x7}CX;f*bEs'Q#~C}$c%uFk,+cEP#u*YHc,OvF~&m/l6|#z3~7P+Y$SJQ)V6c9c*h$u:s)P+TJU2f(v:T.`&Y<e(V(hKh4t#m=c(s&P?n)X9iK]#z=lDU>T'~Er(r)rOyDo$cGj'b/sOk'c/YJX9n/lK]3q?tOdJQ2!Tqzj%[ix|$[$c3Ttj{t##PVhX%W}ek$j'X)e^vbL${jTv$ScRY$x.T'X}omc#%w~pd$~vnv#f2j$y{Szp#&icd]$pZbo#t0x'}o~]m#'ewPz#lo}]#l)r+X]mp[#(a]mh#hTkK=n&ckvz7)]qYV#diW:a+x7wkRSd$,!!X;f*ggf_v$-!Tkc3q*a$gaSmN.`}s(XVvDk-k*yVQXf#/diW:]qYV#c'm.yTkQc#"),
(rowData% "w5Z*}1{Gf,T#[7@m'x5W(i#o8W%g*]7f+d%S:^-c%p8S'|'g;`(Z$T:f*S*z<h)d#h;'d*_>r#^#{<V#d%`>a+|7}CR6U*bE}.Y$~Ck'Z)uFg'>cE.o%YHg,S#vFY&s1l6Q$f3~7w*W$SJt(o5c9]*h$u:o)P+TJz1f(v:V.^&Y<g(Z(hKl4z#m=c(y&P?l)]9iKZ#U>~EY/d#bG[#`2UQ#g0u3mDl;LVQ#m;KYJq8W/lKc3R@WQ#SJx2!Tqzj%[ix|$[$R3kkQZs##PVhX%W}ek$h'V)Vs|SL${jTv$ScRY$n.R'i{^kb#%w~pd$~vnv#b2j$Zdtgp#&icd]$pZbo#v0x'uWXgm#'ewPz#lo}]#n)x+qwk^]#(a]mh#hTkK=r&wSW_8)]qYV#diW:a+|7mW|ed$,!!R6U*TzW}Z$-!Tkc3i4P'k_vPS$.`}s(XVvDs']&Xjz`C/diW:]qYV#](o0s~}cm#"),
(rowData% "w5i$K{G$![7.%x5**o88!]7!2S:.(p8%,g;X#c#T:S#T$z<*Fh;E._>4T#{<|#)r?+T#`>3S#VAEFs?,S#jBp#KWAFE}C/7kB0p#~C:U#l6p$D~7--SJ}$7c93+u:HY$TJ5e$Y<3n#l=u#=hKb#]$XCc#m$kD-m#qOU#Y&lD$!UQ##!uH#!VQ#$!YJh$|#lKc#[$tOV#Z&!!!k$KouVX/#!Tkc36&sz|V$$`}s(XVvD82arps$%diW:]qYV#*2gtTt#&hTkKk^g^#&g%az_Y3'lo}]#oxyo#=R#TaS|'(pZbo#sd^R$j#Lksr|*)tutQ$w~pd$=!yifP%*xaXd${jTv$;/cdaV%+|{ku$PVhX%Kp#a]ig+,Qh~W%Tqzj%!W$}Vuo,-`T]`%X]_|%:U#_Xxr'"),
(rowData% "w5q{%^n&{Gup&ie%[7Tt$W~$x5gIqb&o8uX(Xa#]7St$X~$S:ie&gFp8|s%gX&g;cY$oW(T:he&fFz<au#i]&h;Sc(pG_>^f%ix&{<`u#h]&r?lh$am%`>zo$U|'VA~}&s(s?mh$`m%jBfy&|]&WAkS&rS'bEkJdIcEg_%h{$UCgy&}]&zE~v*jb%nOi|%bK{E}m&iW)qHtp&he%RQ#w$~q%tAeKP|&pOh|%cK^NTR%bw'P?ZV(mS#_NSR%cw'{LUT%~z([<qX&|`'|LVT%P{(jKv])Qk#g9vd$ni'kKw])Rk#XJ~w&m}%r6Wu&m-YJPx&l}%WQ#v$Pr%!!!gm*tX#c_un]N#`}s(Tkc3km%ic#aZvdp5$diW:XVvDqd%a`&w`ycP>%hTkK]qYV#kA}}&gfXjf;&lo}]#a]mh#U[$Xb'ZTVlh?'pZbo#ewPz#rl&we%c}UoW?(tutQ$icd]$n['P=_nwiu<)xaXd$m}vn$hX't_$qXdpu>*|{ku$qiZQ%bf$lf%cfudk7+Qh~W%uTnc%zFpa+Pk~WnQ#-SwTp%}ZeW&kJdIeRdt|'.dooq%_SPY&g_%h{$wwcXc7"),
(rowData% "w5id)Rx'{GWU#ks#[7P2X,x5`)a2o8X3XA]7^={0S:Oa6p8r4Lg;e4Z`$T:lx&d+z<We$sS$h;d4Y`$_>[r#i,{<b2rq#r?[U%yS#`>})np)VAh{$z<s?]U%xS#jBvh#te$WAi{${<uF}P$~v$cEwh#ue$YHaY#pHvFR(u_#l6Yy$Ww#~7_-S;SJ{m$]b$c9k#SBu:my&z,TJW{&PMl=ku$~2~>_j#Vf)zLx`&UT)XCwh#ue$}Evh#te$bG~V$Zh#tHW&xKhR#X[$`=q6|b&Yb&XJVn(yt%iR#W[$a=YJx`&UT)~Ly`&VT)!iTy}%dooq%a_(ml){xZ{xS##Zhlv%`T]`%o*i<]XhP|$$V|Xe%[ix|$U,TP#kx{b}&%RbuR%W}ek$r5]7ullcR%&}ubp$xaXd$Wf&uU$mmdZ|:'yZ~^$tutQ$lw$f-T`ctb0(uok{#pZbo#nS$Yg#en`Qz.)qTXj#lo}]#^|$tl(PeYlgF*mitW#hTkKs*to#TooRg*+i}aFdiW:qc#xx#Zwynu-.!!ui%Y3_XqXX4/~UY'Tkc3c`#T8Zae_W)"),
(rowData% "w5a#l#{G.L[74/x5&8o8B%]71:S:T#u$p8=0g;8FT:=T#z<.P#h;M&_>+>{<9-r?5Z#`>U#`#VAh#4s?6Y#jBI1WA0I}Ch#EkBV$Y%YH-KvFi#Fl6d#V#~7#+SJg#Kc9%+u:k#ATJf#Lv:Q$W%Y<8IhKk#R&m=.CP?a#DiKl#!vAZ#8YC[#k%`N$Q&mDi#FcGh#ElK$Q&bN#R&!!!m#AuvU]*#~UY'Tkc38*]XTk$$Sql8XVvD26qgvu$%W]PJ]qYV#8T%cx_s1&fx]Q#k^g^#'y#szfe+'jdpc#oxyo#AT#u}Wg((n~Su#sd^R$C2ongU&)rjgW$w~pd$j#'Xbc{)*vUzi${jTv$S#GirQx(+zp^{$PVhX%;Y#y}ps(,~[q^%Tqzj%>~%syR]6/hZST&mo]a&]#'VTb{'"),
(rowData% "w5w%t#{G0T#[7*%x5(*o82!]7!0S:,&p8%*g;L4T:Q#]#z<*i#h;K3_>5L{<E1r?d#{#`>h$Y$VA72s?%EjBA&WA6=}C5^#kB>-YH/S#vFT$>l6|%m#~7)+SJV&b#c9-)u:H`#TJ;i#l=>W#~>}$_#zLj%'c@i#U#uA$.qOj#JYC&*lDn#BrOk#ImDT$>cGS$=YJj%'~Lk%(!!!V&AaQPZ7#!Tkc30&yU{j#$^rf.XVvD20yssZ$%b^y?]qYV#(.mSw_#&fx]Q#k^g^#'o#och`*'jdpc#oxyo#CV#X_qu((n~Su#sd^R$Y#<alQt()rjgW$w~pd$|%/y}g~5*vUzi${jTv$;5ig`k%+zp^{$PVhX%-9kuW{$,~[q^%Tqzj%*j#_|g|)/hZST&mo]a&u#7R]_V+"),
(rowData% "w5v(i7{GW,2[7f&y+x5f/r$o8S&P%]7[%W&S:S3x&p8S$v,g;l&y#T:`&`/z<|&Oh;m&x#_>&x.{<}&P#r?X#U-`>{5b&VAi%Y&s?X)]#WAa=s+uFa)X3YH_#i&vFQ$V#~7s)p'b9X(w)SJz/U$a@`*y+sAx@h'yLZI`&`G^'^4rHy*x&SQ#j%X9o6_6t4VJ^-}5TQ#~*W#WJh#[7x:e7Z4hR#z5R%iR#{5Q%R?~5]3}L&Y0YJs<e%~L^Ik4WQ#k.~7!PVhX%W}ek$~2y7P[Ybv$#{jTv$ScRY$|3V)oVnZ}#$w~pd$~vnv#`)W#{ffqD%sd^R$z[[e#W5p1kS_qh$&ewPz#lo}]#|*f-Zly}f#'a]mh#hTkK1x$k_se/(]qYV#diW:R'x-VqxY_#)XVvD`}s(T7h1Vh[]o$*Tkc3!q,|$RT`|X#+!!a=s+P~VgR%.diW:]qYV#a)X3}tQZz#/hTkKa]mh#Co'{Pgm<"),
(rowData% "w5P^+rt#{G$$S:Pc#R]%g;]V#w;T:S4ch%z<c5c@h;fBZ'_>fZ#Rj${<dZ#d:r?p{#Ph$`>d~%hk#VAr`#w9s?hKtc#jB`j#TNWAzZ#~i&}Cdw#|Z#kBaj#SNbEY,r2~Cq@WAuF%%cETU$bj#YH##vF&&W<t5QAj=RG|'fK[3PGa@Zw$YT#sAok$XQ&yLxc'|{$jDsW#V{#|Exy#V{#pOVC[w%o6~]+st#gR#P^+rt#x:zOdt(jKaQ&oIhR#dQ%uz'kKSo%no#R?{Y'hN}Lvj#Xn$jR#j[(QV&~Lq}(u/tOUC]w%!!!R^+pt#T|XopQ#%diW:]qYV#Pc#R]%agYQk2&rUeAk^g^#XDZS&]c{Q`5'vpwR#oxyo#S/mEuX^Xx%(z[[e#sd^R$ze$mP$gxcXw0)~vnv#w~pd$U{'gLPayp}=*ScRY${jTv$[[$|JP{Zz]-+W}ek$PVhX%[u$zk%w|uyY7,[ix|$Tqzj%S/QY${ba{`,-`T]`%X]_|%g6zQ#_nY`^'.dooq%]wq_&PU$fj#aYrtZ./hZST&muff&$$sdn%"),
(rowData% "w5[/g;{Gh1q#[7,a#x5d$7o8[#V#]7+`#S:b##p8!U#g;b1W(T:^&`?z<h,d1h;e-r6VA!#jBNf%WAsLP*}Cc%^%kBMg%bEc'^#~Cb%_%uFq.m=cEb'_#YHu#q(vFj&u$b9]#!t:/}<SJM|<u:P(e$X<}%{<gK|+`?l=i,e1zLh,d1aGU*b@sHs/b*TQ#l'uHp6q1~:WJN}<UQ#n2|#}Li,e1wArL|)iR#ZBf)WQ#]8vFlK}+a?jR#YBg)!ZWb}$W}ek$t>X=R^dn[&#{jTv$ScRY$Y$Je^PU-$w~pd$~vnv#f#+axt|(%sd^R$z[[e#b#W#VQqe*&oxyo#lo}]#p5hEiuYxa&'k^g^#hTkKLWFy[b{y%*Tkc3!!#Wl],+!!qMi&RsRfy&,!Tkc3e$*cUmZ--U|y2XVvDP$P$TXh}/.Yh^D]qYV#_){>sggeY%/^SqU#a]mh#t$g+mdWwR#"),
(rowData% "w5l+p2{Gq)z0[7x$h#x5i*t1o8b#`$]7e%8S:<x#p8q#]#g;s$U,T:i.k-z<X,z+h;r$V,_>_1r%{<W,{+r?T7}A`>^1s%VAq%V1s?x-w'bEt#},~CS1f+uFt-Z(cEu#|,YHx*r#vF]$S*l6}/k)~7;R#SJb/l*c9/T#u:S/p+TJc/m*b@Y+tG^NZ+uGaGi+y#sHt$w+TQ#r(p-tH}%w(p6x.{:UQ#{*rAwAp%U1mDT1g+aNb-o'WQ#W$eMbNX$dM!k^g^#fx]Q#z#lAuiWvf%#]qYV#b^y?o'^3q|TU{#$XVvD^rf.R$x#]ll_/%Tkc3!]$=ZY`l-&!!]1e#sPScq#'~UY'Tkc3e),]ezfC(Sql8XVvDV'X(i~thJ)W]PJ]qYV#u'qEPd{h}%*[wc[#a]mh#W*}6X}dif$-tutQ$yZ~^$x2g#eg|fx#.xaXd$}ubp$~+r&XdawY#/|{ku$RbuR%l(v+ghps^#"),
(rowData% "[7~&x&x5e+5o8n#S(]7P'y&S:cLj+p8o#T(g;g#p#T:Z%}$z<g$Ih;MX$_>s$u#{<r#a#r?Z'V(`>~'](VAk'P*s?j,;jB~,y1WAj'~)}C^(R&kBv'S'bE`(g)~CU1t8uFd+6cEa(f)t:x&o'W<97fKc'W'k=C7}>V(p&gKb'X'~>x$`%b@a'j'zLf${*XCw2t,kDe7s4_N[H|)bGe+5p6d+6y:rJNiR#sJM~Lg$z*bN]H})jR#rJN#XVvDSql8e&^'kwayD$Tkc3~UY'a%Y#{[n}3%!!RNf%Tf[[{&&!Tkc3q&]#sU^S:'^rf.XVvDi#_#i]|n+(b^y?]qYV#P#V%V|}x1)fx]Q#k^g^#Ec.usSoa#*jdpc#oxyo#~&e)}ypYO+n~Su#sd^R$j2y)R_YjP$,rjgW$w~pd$U.Q#R^Xe`#-vUzi${jTv$f7^1eeVUz$.zp^{$PVhX%S%Q)PcjtH"),
(rowData% "w5{#Y${G{$R%[7:1x5(>o8L%]75@S:]#q$p8E2g;DJT:Kc#z<@P#h;Y#'_>h#R${<?Or?Au#`>S$~#VA~$&s?Bt#jBf#2WA6n$}C^#OkBg#1bEHY%~Cm#%l6Q$m#~7%/SJV$^#c9'-u:]$Q#TJU$_#v:l$Q%Y<8ChKV$u%kD/T#}Er%*_NR&[#~E{$R%tHz$Q%wAk$k$aNQ&]#}Lg#v%lKU$t%S?m%#~Lf#w%!!!w&Hefbu:#~UY'Tkc3@.w_{h%$Sql8XVvD8<PTmr%%W]PJ]qYV#8R%choi1&fx]Q#k^g^#)]$cS|c-'jdpc#oxyo#;Jq]~Y'(n~Su#sd^R$W$R#XhmW.)rjgW$w~pd$t$+]WzR0*vUzi${jTv$^$p#{pac0+zp^{$PVhX%Q#^$yjos.,~[q^%Tqzj%*`#Xylw(-SwTp%X]_|%e$^%u_Vp6"),
(rowData% "[7S,w/x5[0S7o8v2a)]7c*b2S:S9W=p8P1h+g;W%d$T:e&f'z<h$Y%h;w&4_>q$S'{<i$Z%r?XAU4`>g=k5VA27s?:FjBB#WA18}C:8kB32bEP:c/~CrBm>uFw&PDcE~9b/l6e+z.~7q#k$SJU-a,c9w#X$u:|.X*TJV-`,v:mAg:Y<n#R$hK|?h<XC//kDZBS?_NzAc?bGv&~Cp6w&PDkK}?i<R?W@f0}L,Q.f@pAa3bN{Ab?~L+R.#sd^R$d}YP$`:[)T[lew$$oxyo#`cvm#d*Q+RWggb#%k^g^#[wc[#S*pFP]f{X&&]qYV#W]PJ]#z)XTidJ'XVvDSql8_$v$RxYb4(Tkc3~UY'Z'x#oTh}=)!!o]#e#{mY^j(*~UY'Tkc3J0}Yjn&+Sql8XVvD26qgvu$,W]PJ]qYV#(HebQZ&-[wc[#k^g^#r*PLTujWu&.`cvm#oxyo#W5m6Zr{hV%")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo320
