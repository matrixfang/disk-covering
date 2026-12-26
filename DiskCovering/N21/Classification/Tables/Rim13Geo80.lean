import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo80
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "..mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)]e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)e&!#$%&'d#f#h#j#l#(q2q2q2)*+q2e#g#,m#V-V-w@m@-") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ".-TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8e&!#$%&'()*d#f#h#j#l#n#p#r#+R;R;R;R;R;R;R;R;,") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "$.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+d#,d#-]?h#k#n#q#t#w#z#}#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "!.!~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$]e}ns8mX`xT$!#$%&'()*+,d#f#h#j#l#n#p#r#t#-w=w=w=w=w=w=w=w=w=") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "'1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$x#!#d#$%d#&d#'d#(d#)d#*d#+d#,-.w=e#g#/j#V-V-XI0[Is#v#y#|#P$S$") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "'2mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8h#x#y#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#.d#cCcCcC/01t@m#p#s#v#y#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ")1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$l$!#$%d#f#h#&'d#(d#)d#*d#+d#,-.]8e#g#/j#V-V-XI}H}H0hFu#x#{#~#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "*.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT${wxTf6}$!#$%&'()d#f#h#j#l#n#p#*+d#,d#w=w=w=w=w=w=w=-p5o#") (by decide +kernel)
def fs : List Pattern := [[[0,1,13],[2,3,13],[3,4,14],[5,6,14],[8,9,16],[11,18,16]],
[[2,3,13],[4,5,15],[7,8,16],[0,13,20],[15,6,16],[14,15,20]],
[[2,3,14],[5,6,15],[8,9,18],[11,0,19],[14,4,15],[18,10,19]],
[[0,1,13],[3,4,14],[5,6,16],[8,10,17],[13,2,14],[16,7,17]],
[[2,3,13],[0,13,18],[11,18,17],[9,17,16],[7,16,19],[5,15,19]],
[[5,6,16],[0,20,19],[11,19,18],[9,18,17],[7,17,16],[13,3,20]],
[[0,1,13],[1,2,13],[10,11,18],[11,12,18],[14,4,20],[13,20,18]],
[[0,1,13],[2,3,13],[3,4,14],[12,0,19],[15,6,20],[19,14,20]],
[[0,1,13],[2,3,13],[9,10,17],[6,16,20],[16,8,17],[13,14,20]],
[[2,3,13],[3,4,14],[7,8,15],[11,12,18],[0,13,18],[14,6,15]],
[[4,5,14],[7,8,16],[0,13,18],[11,18,17],[9,17,16],[3,14,13]],
[[6,7,15],[9,10,17],[0,13,18],[11,18,17],[5,15,14],[3,14,13]],
[[2,3,14],[5,6,15],[8,9,17],[10,11,12],[12,0,18],[10,18,17],[4,15,14]]]
def ts : List Trace := [path0,
path1,
path2,
path3,
DiskCover.Shared.path68,
path4,
path5,
DiskCover.Shared.path67,
DiskCover.Shared.path64,
DiskCover.Shared.path76,
path6,
DiskCover.Shared.path73,
path7]
def db : List (List Row) := [(rowData% "e4}%v#VE5k#x5]#'f4?e#]7]#>y5f#>p8/m#^7`#+T::]#q8f#Bh;-m#U:IS#{<Y#Ni;)[#`>f#J|<F[&s?Y#Ma>g#IcE6j#PDZ#NX5^%4k6,7]GT%&~7&3b9P%8^GS%%c9Y#t$u:2)qHJ}$Y<61l=6_%rHI|$c@Z#NiKY#MlDY#MjKZ#N!gxkT&hZST&i%-ayuz0#c^Xr%dooq%>_#}`ya)$_rt`%`T]`%+Z#klW](%ZWb}$[ix|$n#c#}TSh,&{jTv$|{ku$M}#iwjl,'w~pd$xaXd$U#:yWs^((sd^R$tutQ$b#/wz|^))oxyo#pZbo#Ab%mxUz0*k^g^#lo}]#.v#sRVt*.!!o#={ccg*"),
(rowData% "e4uLo)VES$m)T:Z#i0q8S1}&h;v#o'U:Y'f${<W-q)i;j(n+`>^*{'|<Y)j3s?z(3a>X&U(WA[.~$t?V0W,kB[*Q*XA].P%~Ct$W,lB]*R*cET$l)PDu$X,a9T1|&]GS1}&t:P&Q.W<c*P&SJb.R*}>V&,a@Y)k,gKT%t,[5tLn)`GT1|&SQ#q=m.VJ^1n6m=c4y+iKS%u,WJq=m.UQ#p=l.!]wq_&hZST&qJ]1eyQ{t&&qiZQ%|{ku$x/g5RjhXn$'m}vn$xaXd$Q)X%sZpVI(icd]$tutQ$r3|#w{de}#)ewPz#pZbo#h1n-m}WbV$*a]mh#lo}]#r$h(oyqwE+]qYV#hTkKy#W/oshcf#,XVvDdiW:P&Q'{ymmB-Tkc3`}s(g'U${f[u?.!!y&k$kRoP;"),
(rowData% "x5?`$f4Z&V#]7P$~$y5@a$p8R#G^7&c#T:y#%q8Oc#h;q#BU:l#L{<Dc#i;b#)`>N]%|<d%p#s?U$_%a>M[%WAQ#Jt?)h#kBx#$XAP#f#~Ch#`#lBi#O}7S$m#a9#;oHV$Q#W</9j=q$0SJb$,a@_$t#sA$>]N`$X#jDi#a#[5Y&U#pOq$+sHU$R#w:-GVJc$+`Na$W#YC2NrOp$,#Tkc3^rf.k%Y#T`z|4$!!o$?{}pm/%^rf.Tkc3V#<gYnf(&b^y?XVvDJ_#uuXQ*'fx]Q#]qYV#&m#Ppf[*(jdpc#a]mh#?Z#V|WS))n~Su#ewPz#f$k#cn[P1*rjgW$icd]$S%$_hxu1+vUzi$m}vn$Y#?ca}R),zp^{$qiZQ%Id#y`wk*-~[q^%uTnc%!`$RpUQ."),
(rowData% "e4P$~$VE<V$x5R#Gf4&c#]7y#%y5Oc#p8s#B^7l#LT:Dc#q8d#)h;'}%U:d%p#{<9]#i;KY#`>j#N|<(t#s?|#5a>Fl#~Ct#r#lBX&U#cE;U$PDu#s#X5S$m#k6#;]GV$Q#b9/9t:q$0pHb$,X<R#r$k=4:gKd#Z$b@}#6WCW&V#zLZ$j#aGU$R#R8-GsHc$+jKe#Y$Q?F@|LY$k#!!!k$IouVX/#^rf.Tkc3V#<gYnf($b^y?XVvDJ_#uuXQ*%fx]Q#]qYV#(m#RhY[*&jdpc#a]mh#AZ#qS[W)'n~Su#ewPz#j%]$uu~l7(rjgW$icd]$d#$udRa))vUzi$m}vn$d#Guonf**zp^{$qiZQ%W#Q$VRzR.-dooq%Zhlv%c$x$iqQx4.hZST&_SPY&Z#3gouc("),
(rowData% "e4d#j$VEX#;x5'#f4,/]7#'y5($p8&%^7&$T:6l#q8s%X$h;_$OU:5m#{<X#1i;9V#`>c#Z#|<W#2s?P#La>j#2WA7R$t?OKkB-i#XAl#^#~CW$@lB.h#cEW#<PD!Y$}7#&a9v%S$]Gy%P$Y5Z#y$^Gx%~#[No$IiDX$k#]Nn$JyL8d$tAT$CzL7e$hKl#p#P?*j#iKm#q#qOt#'[<t#'rOu#(!k^g^#vpwR#-U%adX{1#]qYV#rUeA&1qRWr#$XVvDnjQ0&%osZ=%Tkc3!*#]rmJ&!!X&<gm]e7'`}s(Tkc3y#>sUox+(diW:XVvD@FZbfV')hTkK]qYV#,k#ZrcP**lo}]#a]mh#;]#Xxp}(+pZbo#ewPz#f#V#kmZd+,tutQ$icd]$x#,cqii+-xaXd$m}vn$z#IoZin,.|{ku$qiZQ%W#n#}gk],"),
(rowData% "e4l$n#VEDQ#x5#!f4!)]7#!y5$!p8!#^7$!T:/W#q8a&'h;g#~#U:0X#{<D9i;&J`>o#.|<AP#s?]#.a>S#P#WA>}#t?[#-kB:a#XA|#/~Cf#m#lB9`#cECR#PDS#x#V<j#V#i=#7eKm#?Y5m$w#QQ#`&*nOs#~#iDk$.oOr#P$]NG[$tAa#n#^NH]$zLW$=P?;[#{LX$>iKl#@f9`&*UQ#a&)!oxyo#z[[e#x#p$sffl2#a]mh#vpwR##)kZXJ%XVvDnjQ0$#_bm/&Tkc3`}s(R&^#efq^7'!!u#G_XZW+(`}s(Tkc3H2RQ{h&)diW:XVvDN]#olr~)*hTkK]qYV#*]#sxte(+lo}]#a]mh#?q#c~gW+,pZbo#ewPz#d#R#w_n}*-tutQ$icd]$~#.q[uX,.xaXd$m}vn$v#GcqQW,"),
(rowData% "e4Q#*VE!^#x5=-f447]7/5y5</p85=^7T#!T:HMq86>h;$'U:_%V#{<('i;#(`>,#|<'(s?.&a>+$WA,.t?-%kBz#e$XA+-~C?<lB7-cE?4PD9AX5@0k6+0]G5=l6..~7E6^G:AVCc$W$iDB4]NS%u#jD8-|E@L^NU#?w:U&)TQ#V&*bG%_#UQ#U&)`NZ&U#!ewPz#z[[e#Q#U#ZZVe)#a]mh#vpwR#+CVmWq%$]qYV#rUeA.Cw_Pt%%XVvDnjQ0@=oP~`&&Tkc3!]#1sT|f('!!a%P#PdSY3(!Tkc3&!Zfq3)njQ0XVvD&&osZ=*rUeA]qYV#$(uUj@+vpwR#a]mh##*kZXJ,z[[e#ewPz#U$X$yPnw0-~vnv#icd]$U#0uQiq'.ScRY$m}vn$W#/ebTz'"),
(rowData% "e4V#s#VEAg#x5**f4-,]7&,y5-%p8',^7''T:KHq8`#S#h;OHU:#l#{<v#S#i;P#G`>O-|<g#h$s???a>P#.WA+Gt?@@kB,GXA,H~CDAlB+HcEs$o#PDCBX5^#Q#k6&%]GZ#V#~7$%b9X#Z#^GY#U#c901u:NFqH[#5|EQ$U%[56KpOm#R&m=2m%TQ#1l%rOl#Q&tH]#6UQ#2m%!Tqzj%`T]`%6Z%]~pe2#uTnc%[ix|$%4qp_|#$qiZQ%W}ek$)(iWsO%m}vn$ScRY$-&kTh_#&icd]$tutQ$[$-cQai-'ewPz#pZbo#Q#EeVVm((a]mh#lo}]#Gz#q]xi,)]qYV#hTkK8t$VvbZ0*XVvDdiW:23{^rm$+Tkc3`}s(6)o]~a$,!!6!]zrZ$-`}s(Tkc3:(uWyn$.diW:XVvDP$a$aabi1"),
(rowData% "e4u%t#VE0V#x5,%f4(,]78!y5!4p8.*^7',T:X#8q8`#s#h;DR#U:W#7{<b#}#i;CQ#`>/X#|<Y$d#s?W#:a>0W#WAM(t?:Y#kB=3XAB/~CKIlBs#'cE/U#PDLJX5z%k#k6+/]GV&[#~71+b9T#z#^GCV$sA.*VCU#:yLJAl=m%9hK+c#SQ#b%IiK,b#c@@B{LIBbGb%IUQ#c%J!!!T&?Zer~6#!Tkc32(PrXu#$njQ0XVvD84y~o|$%rUeA]qYV#(4abn~#&vpwR#k^g^#)Z$_|~[-'z[[e#oxyo#5<s_Ul%(~vnv#sd^R$U$L{Z}q-)ScRY$w~pd$h$-gY`w.*W}ek${jTv$I?qeeh'+[ix|$PVhX%5S#_S^{',`T]`%Tqzj%&AidUj%-dooq%X]_|%HOeo_j(.hZST&]wq_&>-qbd`%"),
(rowData% "e4e'Z9VEQ1)x5}%_,f4b1p#]7z'c-y5|%^,p8Y?Q$^7~#|-T:d-T&q8~1n:h;|,i#U:T)r,{<|*l.i;},h#`>f)U/|<}8f(s?V$d,a>{*X(WA_'j5t?_;e?kBu3^3XA^'k5~CPHy)lBt3_3cEq+u&PDS*}(}7{)<a9q(cJ]Gl0|Jb9iHp/t:a&o(pHxLR)}>d#}(a@d=~4TJy>R.jDz?v0|Ea'l&^Nk:e5]5}+h7aGm0}J_Nj:d5tHyLQ)n=~/T5WJx>Q.!PVhX%[ix|$l+R9{dbjs$#{jTv$W}ek$d-m*_haik#$w~pd$ScRY$x+T#mwn_T#%sd^R$~vnv#YA~/V}rct%&ewPz#pZbo#d=j6a^lut%'a]mh#lo}]#x%Y+_TToT#(]qYV#hTkKP$U0}so^k#)XVvDdiW:g1l5ibUms$*Tkc3`}s(R-[&sQh~^#+!!m@y+uYpZd%,`}s(Tkc3g.]$uvwU`#-diW:XVvDZ6X;a`Sfj%.hTkK]qYV#m#s-usfR_#"),
(rowData% "e4U%e#VE5Q#x5#&f4)']7%$y5$%p8%%^7&#T:E7q8]#|$h;+=U:@${<1[#i;{#B`>X#l#|<2]#s?>5a>&BWAc#,t?;HkBR#,XAKH~C6q#lBQ#+cE6R#PDn#'s:(6V<p#%oHk#1|>[#L`@#3fK_#9Z5_%^#_Gr$c%]N;S$jDZ#j#^N<T$zLt#9uA7Q#{Lu#:iK^#:f9W#R%tHj#2bGs$b%!w~pd$ScRY$j%4s}QX4#icd]$~vnv#+#]WiR#$ewPz#z[[e###}Ws/%a]mh#vpwR#!'ssV<&]qYV#hTkK8d%y^ek3'XVvDdiW:6;yQzl%(Tkc3`}s(k#;oqfc*)!!i#1inkv)*`}s(Tkc3B.qg{s%+diW:XVvDHR#}{^s(,hTkK]qYV#(R#]Vp_'-lo}]#a]mh#=g#cXgT*.pZbo#ewPz#Y#LXwvq)"),
(rowData% "e4z7i=VEv(|'x5!@f4[#1]71<y5!?p8Y#3^72;T:z*o#q8|&vDh;h)^*U:{*n#{<|&l)i;a/~$`>D[(|<c'{%s?a%[.a>m,i0WAk2U)t?`%].kBm(?XAj$u'~C}+c+lBU*R&cEw(}'PDp,a%i=5q%{>`-[*RJu-k&rA~/a#UCi#b%xLg.R$Z5X9W=_Gd-}K]Nr-t0jDDr.^Ns-u0zLf.Q$Z<v'_-VJt-j&sHm3r(f9X(ZEtHl3s(bGe-|K!{jTv$W}ek$r>k7ZdiU}%#m}vn$ScRY$[#0uR[]($icd]$~vnv#1%Xnzr#%ewPz#z[[e#IMPQqZ(&a]mh#lo}]#x/WC]`P[}%']qYV#hTkKc#|+_md|T#(XVvDdiW:c*l,PV{jg#)Tkc3`}s(V(`$iss[C*!!}/]$w_xpj#+`}s(Tkc3Z/V'ybixj#,diW:XVvDR&V'TprTC-hTkK]qYV#w#e/iueqg#.lo}]#a]mh#x%_+g`[SU#"),
(rowData% "e4P#Z$VEb$(x5Lo%f4v%Q$]7b$m%y5Kn%p8^#L^7#t#T:S$$q8]#l#h;r#CU:w#O{<Ab#i;g#*`>Cr$|<q%u#s?]$`%a>Ds$WA]#Mt?(m#kBs$>XAW#u#}7e$v#a9$BoHf$V#W<.<j=~$3SJs$)a@b$s#sA%GyLg$KWCb$(|Ec$']5w$)_Nv$*YC1C`Nw$)|Lf$Ly:.NXJr$*uHg$U#!qiZQ%zp^{$b#a$mXv}/#m}vn$vUzi$z$m#gnxQ3$icd]$rjgW$^%#sv}z2%ewPz#n~Su#`#IZecY*&a]mh#jdpc#Gj#mW{R+']qYV#fx]Q#&r#s}]{*(XVvDb^y?FY#c|qc))Tkc3^rf.}$Mm^pk1*!!P%=}pyc1+^rf.Tkc3c#@ybgx),b^y?XVvDk#c$Rs^n0")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo80
