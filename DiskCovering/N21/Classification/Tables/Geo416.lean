import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo416
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "&2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3rY`xT$V#g#h#p]`xT$R^`xT$^e}ns8pkSRY)!#$d#%d#&d#'d#(d#)d#*+,-W;k#n#q#t#./0XFe#g#1{#V-V-") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "%4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6U#V#rY`xT$fZ`xT$wZ`xT$TZ`xT$!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-h#Z?./012|Dq#t#w#z#}#i#k#3n#q2") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "!1!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?0Z?Z?Z?Z?Z?Z?Z?") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "!3!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</01i.e#g#2s+s+WI}H}H}H}H") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "(3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$WVZfo3y#Z$!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-./w=e#g#0p#V-V-V-12]-x#{#zNw#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "(1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6y#Z$[$!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#m@m@m@./0~=m#p#s#v#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ")4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$^e}ns8_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$l$|[`xT$_]`xT$p]`xT$k[`xT$!#$%d#f#h#&'d#(d#)d#*h#y6y6+,-d#f#.i#s+s+/^Bw#012}(e#g#3Q$V-V-zQ#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "!0!~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8mX`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)!#$%&'()*d#f#h#j#l#n#p#+]8]8,-.{/e#g#/s+s+~DuDuDuDuD") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "#03aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$p]`xT$_xxTf6pkSRY)!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;-.d#/j#}(") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[4,5,15],[5,6,16],[7,8,17],[12,13,19],[14,3,15],[7,17,16],[17,10,19]],
[[1,2,14],[3,4,15],[5,6,15],[8,9,17],[11,12,19],[12,13,0],[0,14,19],[15,16,17]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,9],[10,11,18],[9,18,17],[6,17,16],[14,15,16]],
[[0,1,14],[1,2,14],[5,6,15],[6,7,16],[7,8,16],[9,10,17],[14,3,15],[14,16,17]],
[[0,1,14],[1,2,14],[5,6,15],[8,9,17],[11,12,18],[14,3,15],[10,18,17],[18,14,17]],
[[1,2,14],[4,5,15],[9,10,18],[11,12,19],[0,14,19],[11,19,18],[14,3,15],[19,15,18]],
[[2,3,14],[3,4,15],[7,8,16],[9,10,18],[11,12,13],[0,14,19],[11,19,18],[15,6,16]],
[[0,1,14],[7,8,17],[10,11,12],[12,0,20],[14,3,15],[6,17,16],[4,16,15],[14,15,20]],
[[2,3,14],[5,6,16],[6,7,16],[9,10,18],[12,0,19],[0,14,19],[11,19,18],[16,17,18]],
[[0,1,14],[2,3,14],[7,8,17],[12,0,19],[11,19,18],[9,18,17],[5,16,20],[19,14,20]],
[[3,4,15],[5,6,15],[8,9,17],[10,11,17],[11,12,18],[12,13,0],[0,19,18],[14,3,19]],
[[2,3,14],[3,4,15],[9,11,17],[0,14,19],[15,6,16],[11,18,17],[8,17,16],[18,13,19]],
[[0,1,14],[4,5,15],[5,6,16],[9,10,17],[10,11,18],[12,0,18],[14,3,15],[7,17,16]],
[[1,2,14],[5,6,15],[12,13,19],[0,14,19],[14,3,15],[10,18,20],[8,17,20],[19,15,20]]]
def ts : List Trace := [path0,
path1,
path2,
path3,
DiskCover.Shared.path53,
path4,
DiskCover.Shared.path15,
DiskCover.Shared.path45,
DiskCover.Shared.path12,
path5,
path6,
path7,
path8,
DiskCover.Shared.path55]
def db : List (List Row) := [(rowData% "w5n,z,{G}-bJS:$!g;q$t'T:V+T&z<q,h$h;9_'_>m*h#{<~#X*r?o4eA`>d+w&VAs#o$s?^%q$jBo#T%WAd&7}C`/g(kBn#S%bE;g$~Cb1f$uF~$T#cE<f$YHz#AvF8|#l6o,{,SJn,z,X<W$8k=B^)gKg#w(l=b+o#~>H^%zLk*o#c@r)z-uAq$W$_NR'T0bGi$JtHQ,TKUQ#i)|KXJo,{,y:W+S&kKf#v(f@l)Y8bNX2y9~Lj*n#cNY7|GoDs>~%XQ#h)}K!k^g^#hTkK_#^U#aQjth'%Tkc3!$!mZx*&!!w-p#edes_#'!Tkc3X,u$gPR]V#(U|y2XVvDm(o(cxQaP#)Yh^D]qYV#Z+]Fcd_~P&*^SqU#a]mh#j#a'cn_j=+bnTh#ewPz#t$m$ud_x4,fYhy#icd]$~0c%oy^Ro#-tutQ$w~pd$|1!k}wzq#.xaXd${jTv$d$b#_giv//|{ku$PVhX%d#n$isyx0"),
(rowData% "w5$![7n%f'x5{+U$o8:d&]7{%y$S:{H[3p8e)],g;e#;T:JZ#z<w$$h;'a$_>g#L{<C_#r?Z*a%`>Y+i.VAs#P/s?Y*`%jBf%])WAr(d$}Cl%q1kB|<`4bE~/_*~Cm%p1uFl*9cEe&x*~7-m$b9|)v'SJZ*Z%u:tIR2X<^#t#gKTK[0l=S$`#~>s)d/hKn'u0uAP'j,XCe@T-_NdE9~Ek+<UQ#j+;cGm*:q6l*9r6`#o$YJY*Y%WQ#k+<mKdE9cNeE:!]qYV#diW:$!Wl],#XVvDSql8](l)Pq{pS#$Tkc3~UY'e&j#y`oq9%!!aP#~(PrsSX'&!Tkc3_$@y[hw-'^rf.XVvDq$c$s{hd3(b^y?]qYV#DZ$eV^^-)fx]Q#k^g^#Oy1wTW[s#*jdpc#oxyo#f(o+aoun]#+n~Su#sd^R$Y,w&{o|~Z#,rjgW$w~pd$j@n$iymwa%-vUzi${jTv$b,b)epXac#.zp^{$PVhX%W&b+Z|xxU#"),
(rowData% "w5mH`3{Ge$R+[7s#Ax5R#e#o8g%$]7'y$S:u#V#p8Kk#g;k+{%T:p,e0z<u$}/h;j+z%_>t(c-{<p*Q&r?S)m,`>f:`/}CQ+P#kBV%S2bEU'W%~CV(t$uFd)[)cE]0MYHd$Q+vFe)])l6nI{1~7l#W$SJ]Kr/c9j$l#u:{*j1TJ`(X3l={'z+~>m.y'zLh4R&c@T)l,XCS)m,lD{$u#~EU+V&rOZ(z'ZC}%g'sOY({'aN]$b-S?o4z%bN[$c-~Lb2f)ZJzDd%PM{De%!!!RK^*Ttawk&#!Tkc3u$DRbY[0$^rf.XVvDa%{$_Sod7%b^y?]qYV#Jq$c`vp/&fx]Q#k^g^#U#a4gi]uP$'jdpc#oxyo#t(R,RayW`#(n~Su#sd^R$f1a)TSUfy#)rjgW$w~pd$jAr$Vwozf%,[ix|$a}RZ%z'S1]~|st#-`T]`%eifl%P#|'k`|e@.dooq%iTy}%w(Y*mvb{W#/hZST&mo]a&P't#}`vt<"),
(rowData% "w5{})YZ$[7TY#h+x5ZB]Co8R@Y%]7}&T?S:{y#aW$p8[7oX#g;eU#o(T:U9]Z%z<_Bw]#h;dU#n(_>QD{w#{<[S#h2r?tP$mh$`>pn%~m#VAhj#kCs?zY#Qw#jBYk$U(WA`7Wt%}CQ6h,kB_.bS#~CgX#tt$l6Up*}g#~7v8j9SJ}W+bOP8YGP&c9t*dU#TJPP#eQ#l=}2^L~>s_%ZU#hKpp%z*P?PS#U`#c@mKm4{Ll}#iLd@T`$WT#vAyP$mQ%|L|`&d|#ZC{^$iY#mDdD_P%aNfj#vY&YJz^$qX'z:tb#lb'lKqp%{*ZJQy)rZ'PMk_({P#cNgj#wY&!!!{})YZ$q[pt}J#!Tkc3_z#s9oZw_s+$`}s(XVvDPEy;gVzZd&%diW:]qYV#od#Pa%wv}RP3&rUeAk^g^#_>{a%Tqno~1'vpwR#oxyo#U5XV#iwiln'(z[[e#sd^R$^v#cg#ucre|,)~vnv#w~pd$fo'mJVh|et<*ScRY${jTv$dt$fT#sbs^{/+W}ek$PVhX%jQ%^z%VXweS9,[ix|$Tqzj%r)z^#_d`VV(-`T]`%X]_|%gX#tt$PPP|T0"),
(rowData% "w5bV%R}%{Ghe#bV$[7~n#mKx5Yi#hc#o8|]#Z-]7SM|R$S:ju#rn#p8q1l_$T:x4[W%r?z&Q4`>a~$d3VAo~&r|#s?{&R4jB]Z#|-WAg=wD}Cun$e&kB]&i{#bEo^$_I~CjLqa$uFeKXY#cEnV#XAYHie#cV$vF[]%Z+l6mo&hj$~7kg#}a#SJWW(kX#P8iT#l+c9]McS$TJtQ$tx#~>`~$e3hKa~$d3uAUl'{X#XCh_#jo#_Noz(o7~E~V#fi#bGwa$bc#rOvY#y{$XJ{EdX'y:eY$Pv&kK`~$e3nDYr#Uf$tOyi#T:bNa*R|#uOQ1|e%ZJRd)ox'cN~S)pc$!{jTv$ScRY$zk&ov#mikxQ9#w~pd$~vnv#YX%z8{V`[Q1$sd^R$z[[e#QZ$rv#ZzPoc/%oxyo#vpwR#xe#`}%]yU`r5&a]mh#hTkKx4[W%Paz^y0)Tkc3!ey$fE]ulps0*!!kT'pj#o{j{X<+!Tkc3sv#y8X|UWa+,`}s(XVvDRs$}P$ibsmz1-diW:]qYV#Tb#PZ%uYSk`2.hTkKa]mh#Y-ay#Xjetw*/lo}]#ewPz#rv#m`$Rnv~w/"),
(rowData% "w5~l%[^#{Gu8W]#[7Wg#u'x5^_#xq%o8^Fd4]7s@t:S:n+bx$p8Th#~)g;c*^g$T:oh&UOz<PEbMh;gk#V0{<y|'o[$jBgj#in%}C}/kT#kBQ8y-bEv^$cU(~Cvi$s&uFr?q_#cEYR$j-YHt8X]#vFjl#Yl#~7eGP5b9tBe<SJn&dOX<xs#XX$k=xq([_#gKsf*zIWCdS#bz%jDyZ$^Y#pOdW#qT'}EPu#rn%aG_[$i.TQ#^Q&Zb%p6_{&VP'WJp^&k_#UQ#l>p_(PFRk$SZ$VQ#UY#ea$sOza#`(YJac&U1z:~^&iw%lK`&bh%XQ#Rx'R=mKbb*_b&uOai$`}&!sd^R$z[[e#YU%dj$u|aVv4#ewPz#lo}]#fu$Sl%X]V][7$a]mh#hTkKj'YMgUkfd&%]qYV#diW:e^#bQ%y`W{b1&XVvD`}s(Rq&df%eTj[]='Tkc3!g`$[?a{lPP.(!!y|'o[$kT~vk@+diW:]qYV#gj#in%wt`ug4,hTkKa]mh#S*ea#wbaSc(-lo}]#ewPz#nw&VZ(oR^rvF.pZbo#icd]$|p$VS#_ljzi//tutQ$m}vn$`T$Q1Pwyjz+"),
(rowData% "w5R%Z?{G[3w$[7o&q-x5S7!o8t(o.]7n&p-S:S>f#p8n$W/g;v,}%T:p1v:z<[,e#h;w([,_>U*h-{<],d#r?l(r-`>m7^(VA{#Q+s?})g'jBs4Q:WAX9a<}CP+Y(kBg#R,bEcA{0~C~)X/b9e+:t:y)cISJ^3zIu:{ES/X<P&_(gKzIu(b@`#](tAS;^3zLe<R-XCY6P0kDO|(qOZ7Q)~E[3w$tH]3v$q6R4Y?XJ_3{IVQ#`Ep,QFU0r3WQ#aEq,tOY7R)mK{It(T?f/w3PMd<Q-!PVhX%zp^{$Y0RBebdzw%#{jTv$vUzi$d2q-w[tuY$$w~pd$rjgW$d-NyTby[#%sd^R$n~Su#r@n0kxpyr%&ewPz#`cvm#h<x6mSZ`q%'a]mh#[wc[#d%v*uU~uQ#(]qYV#W]PJV$|.]jk[e#)XVvDSql8P1Q4{yodk$*Tkc3~UY'y+j%VnS}V#+!!{K_$qjw^p&,~UY'Tkc3g,w%}_x[Z#-Sql8XVvDc9T>TgueP&"),
(rowData% "w5TBud#{Gl9_+[7X|#Va#x5bg$TQ'o8sb#Xx#]7xb$^6S:pQ#R|$p8rb#Wx#g;px&ws%T:dY%[o&z<[l$]d$h;[j#Ui'_>Sx%f={<]l$[d$r?|v$z^#`>Xa%lh$VAQNz~#s?T`$Z.jBQV#YW&WA]c'Zh$}Civ'j|'kBRV#ZW&YHm9^+vFVn%yq'l6UW%nX$~7q6vKSJeq$gT%a@y8qQ#sAYe&^9]Na|%b:jDhv'k|'`Giv'j|'aGne+q,o6e|&Y]&gR#Zh&iQ&WJt{$^z$x:V[&Zr#jK`_#TX#R?{8TU%aN`|%c:}Lee%fn%^<}c(_t#~Lde%gn%lKh}$tc'ZJa,W+mKy]&qZ&kR#Yh&hQ&!Tqzj%~[q^%g*Tn#c[Zb^*#uTnc%Qh~W%Y;Zb(P~zqdB$qiZQ%|{ku$UP#yc#Z|xet*%m}vn$xaXd$dd$yS#TfPwe/&icd]$tutQ$US*dK]dw{VK'ewPz#pZbo#hV&xT%R]`U[<(a]mh#lo}]#v[#rP%_jzxj2)]qYV#hTkKZ:hv%akrUi5*XVvDdiW:Rb#pr#gytSY-+Tkc3`}s(Z]&~n#VR~lX9,!!k|(`u#o}mjpE/diW:i}aFsV&kh'oxtgvD"),
(rowData% "[7t$2x5p%x?o8|#W$]7u$1S:'b#p8w#'g;z#~(T:g@9z<w@`3h;{#P)_>e+|${<u%k(r?y*Q#`>1k*VAy.Ds?[+a,jBu*_5WAx.C}C&i+kBl*1bEW5e6~C^1W,uFt.s*cEv8h3b9(_$t:`@{#SJZ@Y&k=lDu,}>n%[(yL]Hh&~>d'@b@4^+zLR'o*XC)|4kDZ1@qOQ1_4bGu.r*p6t+k.UQ#~$v%q6g/_3XJY@Z&VQ#s2h7QFPLz$WQ#r/a;tO[>d8PM^MU&uO_MV&#a]mh#fx]Q#f(h?XWb]X%$]qYV#b^y?Hh${vnw.%XVvD^rf.q#h#{^r~,&Tkc3!k>h)]QXRX%'!!sB`,XUTXo%(!Tkc3Z/m%m^Yzf#)^rf.XVvDi*i)w`hPY#*b^y?]qYV#m%T-]hPdZ#+fx]Q#a]mh#S&k4ydXPP$,jdpc#ewPz#h*X+sftl_#-n~Su#icd]$fD],sY_Su%.rjgW$m}vn$lEt*wvqgx%"),
(rowData% "[7n)e#x5t,^7o8Y)~$]7V'b(S:^$|%p8]&|#g;v&x(T:k0r#z<w*j,h;w&y(_>Fx${<sC].r?u&z#`>Ey$VAT$-s??g#jB{%X%WAh$Z#}Cg%Z%kB`&DbEh0o8~Cf%Y%uF^2c/cE~,['l6q)d#~7i$}&SJY,h%c9}$}&u:[.q'TJ_+n,b@U&6tA6M^Nq%:aG_2b/o6T%s8TQ#b5`+~Ei;b3UQ#[8w7rO[%d&ZC6z%sO]%e&aNp%9p=jLp#jR#kLq#XQ#oKf.ZJLX0kR#jLp##ewPz#jdpc#d4x5qS_Wx$$a]mh#fx]Q#S$b+ci^iP#%]qYV#b^y?}#z'iTxT@&XVvD^rf.s+l*}nTza#'Tkc3!o/p%ifzRi#(!!iDc+i^_`x%)!Tkc3P&NZwVY6*^rf.XVvDe#Z#X]PR++b^y?]qYV#c#c&kl`Z8,fx]Q#a]mh#I}%_vzl5-jdpc#ewPz#~3e5okqVu$.n~Su#icd]$^=V*kfxx~$"),
(rowData% "w5$![7l~#]^%x5rv%SQ'o8la%av#]7m~#[^%S:z['tv(p8ma%`v#g;j;Y2T:wFYW#z<S0S>h;uCc&_>o+x:{<c5c0r?oa#j~&`>kn(_n'VA}^+QX#s?na#k~&jBT*GWAOg+}C_,g&kBn*V(bEk$s2~Cf+FuFsFX~'cEfP+_x$vF!#t:sV){i&W<Y*w-fKh}(ru&k=^'q/}>Yx(dT'gKi}(su&tA|]+kNWC<^'^Nc]+[IkDG['}EZ^+~C_Nb]+]I~E^1Qg$bG$#rO]1Tg$cGtFS~'q6uFT~'r6{P%~MWQ#np$Te%tO[1Sg${:np$Te%XQ#op$Se%!w~pd$tutQ$$!Wl],#sd^R$d}YP$`v'vr#qP]hVA$oxyo#`cvm#~a#zf#y_jl`,%k^g^#[wc[#^z#Un*PTXobO&]qYV#W]PJ]-dh#kqoRr)'XVvDSql8q5p9m^vhb%(Tkc3~UY'R?f,{nZwb%)!!ZP*s?m|yfUK*tT`1Tkc3_|)iv%}sogTO+Sql8XVvDT)o*iRhbZ#,W]PJ]qYV#o#m,q}zUX#-[wc[#a]mh#z(i3V[z~R$.`cvm#oxyo#rY*gw*V]}}{`#/pZbo#sd^R$!#Wl],"),
(rowData% "w5u3p3{G]0i4[7k'[(x5o$Z+o8P,K]7j'](S:o/}>p8Y*s&g;_)})T:l*{/z<X(T+h;h-U#_>x.V4{<W(S+r?~'m2`>x6|4VAU;}$s?P(l2jBS6x'WA]'^=uFU-r-cEVD|1YH]$j2vFV-s-b9t#v%t:a8z.SJj6s2u:b=|?X<Z&v(gKX9uFWCT6y'|Er;{$^No't*o6d6g*VJk6r2TQ#']*jKW9tFQ?sCH|Lj,}EPFb*R/sOb2Y,aNu:v$xAy5a:bNd@m-~Lk,|EuOc2Z,wHh2|#XQ#([*!!!RBHTpqlk%#~UY'Tkc3Z*}$aQpSN$Sql8XVvDe&a'of{RE%W]PJ]qYV#e'qCVQl[s%&fx]Q#k^g^#^#y7{sQjc$'jdpc#oxyo#`'})y|UbR#(n~Su#sd^R$Q5R+P|mb_$)rjgW$w~pd$x<`$kqfV}$*vUzi${jTv$U5n/u|rmk$+zp^{$PVhX%v0WCipSb~%.dooq%iTy}%P9p=g|Sr|%/hZST&mo]a&c/v&eZ{wj#"),
(rowData% "[7k'Q+x5mJm,o8g)l)]72m,S:V2a%p8f)m)g;{5Z)T:r2u1z<g)g=h;`4f#_>{%e3{<h9p$r?f2Z7`>z,Y4VAf(Z+s?b)b1jBx-o#WAg(Y+}Cl,b4kBc*l)bEQ+f'~C_.b9uFE^1cER-o#l6W1o:~7z'j#SJT7S9X<j#r'k=R8u#gKf6}%l=~'j<~>P)FzLOu;XCg%}'kD`>o;_Ny:lAlDo<V2~E~#w%rOn:|5cGF_1q6d;[EsOo:}5YJS7T9z:>U5lKg6|%g@y9v'cNx:mAPMP#t;#!!XP#k#gaoXW'$`}s(Tkc3w)P%qsYfL%diW:XVvDo*},q[zsi#&hTkK]qYV#X%P9Vdopj$'lo}]#a]mh#x,P<TQVwT%(pZbo#ewPz#l5s0a|r_q$)tutQ$icd]$b=P%wSxmQ%*xaXd$m}vn$x/W(wYp{o#+|{ku$qiZQ%b'j)k|jSQ#,Qh~W%uTnc%Y$~;PRV]y$-~[q^%Tqzj%]%x>]zUnX%.SwTp%X]_|%],n/VXyXy#"),
(rowData% "w5p/y3{Gv1W([7^&}'x5|.n*o8p%g#]7*`&S:[-d0p8y%x'g;Q$)T:'p2z<EW%h;R$*_>$9{<T#/`>eJQ-VAq.x&jBu#`$WAy$m%}Cy)V$kBt#a$bEq+*~CQ'q,uFm(T:cEp+)YH1}*vFl)_#~7V&l#b9)c&SJ|%t$k=/g%}>fJk-gKuJQ1`GP#b;rHX2t$SQ#W3X>o6o<Y+VJf-X3TQ#W1|)WJe1b0x:c-VAjKv<r2mDv$v.iR#w$w.xAj1]#jR#k1[#XQ#aBY6mK|/uAkR#b4j-!{jTv$ScRY$h?q-qul`Z%#w~pd$~vnv#[3p$kY[mt#$sd^R$z[[e#h%x$eTsX7%oxyo#vpwR#b)^6ac`wX$&a]mh#hTkKW$x2y}mdr#']qYV#diW:]#~$VVoW1(XVvD`}s(V#GyX]i()Tkc3!eJQ-]hiqh&*!!q.x&RZ{Yd#+!Tkc3o&]#Vzdy9,`}s(XVvDT(g&XfQ^E-diW:]qYV#o&y,ir[YY#.hTkKa]mh#S%{9]Zule$/lo}]#ewPz#|)],uqTm_#")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo416
