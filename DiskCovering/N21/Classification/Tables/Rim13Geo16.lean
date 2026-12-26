import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo16
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "(2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3~X`xT$aY`xT$rY`xT$mX`xT$Z$_]`xT$p]`xT$]e}ns8|[`xT$!#$d#f#%&d#'d#(d#)*+q2e#g#,j#V-V-w@m@-i?t#w#./0kGe#g#1|#V-V-") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ",2mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8a%q%r%!#$%&'()*+d#f#h#j#l#n#p#r#t#,-d#.d#cCcCcCcCcCcCcCcC/01{9") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% ",1mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8q%r%!#$%&'()*+d#f#h#j#l#n#p#r#t#,-d#.d#cCcCcCcCcC/0]4") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "!-!TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8TiSRY)!#$%&'()*+d#f#h#j#l#n#p#r#,R;R;R;R;R;R;R;R;") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% ",-TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8q%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "&.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3g#_]`xT$p]`xT$]e}ns8|[`xT$!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,Z?e#g#-r#V-V-") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "%-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3U#!#d#$%d#&d#'d#(d#)d#*d#+d#R;,U;i#l#o#r#u#x#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "#-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$]e}ns83!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#") (by decide +kernel)
def fs : List Pattern := [[[2,3,13],[6,7,15],[0,13,19],[14,15,19]],
[[2,3,13],[9,10,18],[0,13,19],[18,12,19]],
[[0,1,13],[4,5,15],[10,11,18],[13,15,18]],
[[1,2,13],[5,6,15],[12,0,19],[13,15,19]],
[[0,1,13],[3,4,14],[10,11,18],[13,14,18]],
[[10,11,18],[11,12,18],[13,2,20],[14,4,20],[19,20,18]],
[[0,1,13],[2,3,13],[10,11,17],[5,15,20],[16,17,20]],
[[0,1,13],[2,3,13],[4,5,15],[18,12,20],[14,15,20]],
[[0,1,13],[2,3,13],[9,10,17],[4,15,20],[16,17,20]],
[[6,7,15],[8,9,15],[11,12,17],[0,18,17],[13,3,18]],
[[2,3,13],[6,7,15],[8,9,15],[0,13,19],[11,17,19]],
[[0,1,13],[2,3,13],[11,12,17],[9,17,19],[7,16,19]],
[[1,2,13],[9,10,18],[10,11,19],[0,13,19],[19,13,18]],
[[4,5,15],[6,7,16],[9,10,18],[17,9,16],[15,16,18]]]
def ts : List Trace := [DiskCover.Shared.path64,
path0,
DiskCover.Shared.path71,
DiskCover.Shared.path70,
path1,
path2,
path3,
path4,
path3,
DiskCover.Shared.path72,
DiskCover.Shared.path72,
path5,
path6,
path7]
def db : List (List Row) := [(rowData% "e4T&Q#VE(:x5$%f4((]7(!y5#&p8&$^7#$T:N6q8U#a#h;>LU:M5{<Oo#i;=K`>=4|<=;s?=Ba>Q#~#WAE,t?>AkBC)XAF+~C77lBD*cE'9PD88}7%#a9R#b#]GMe#j=m#S#|>o#m#SJ[%9Z5Y&L_GNd#oO]%:UJ]%:pO[%9!!!Z&9mYjo7#!Tkc3*$]rmJ$njQ0XVvD&&osZ=%rUeA]qYV#$&yp]6&vpwR#k^g^#)u#_cuR+'z[[e#oxyo#18u}m~$(~vnv#sd^R$l#DirU}*)ScRY$w~pd$Y#)qlWY(*W}ek${jTv$n#^#uvom,+[ix|$PVhX%)7k|mj$,`T]`%Tqzj%$3wZb~#-dooq%X]_|%./k^uP$.hZST&]wq_&2#qnQo#"),
(rowData% "e4f%P#VEh$n$x5#$f4#']7%!y5$#p8##^7$#T:v#t#q8{%z#h;?b$U:w#u#{<@d$i;@c$`>u#r#|<?e$s?g$=a>t#s#WAe$m%t?f$>kB$&XA%$~C$$lB%#cE%&PD##}7$$a9x%}#]Gw%~#rA`$n%UC$#[N_$q%Z5i%I_Gv%P$oO0U#^N^$p%|Em$k$pO/V#!sd^R$tutQ$~'n#_Rf}A#ewPz#pZbo#%%mTr=$a]mh#lo}]###ssa.%]qYV#hTkK!%TRn5&XVvDYh^DT$p%wTxu7'Tkc3U|y2X#=PePu((!!_##ypYq()U|y2Tkc3V#B]mev(*Yh^DXVvDBV#Tu_v(+^SqU#]qYV##Z&{Wgo7,lo}]#a]mh##(e}kA-pZbo#ewPz##!yWU).tutQ$icd]$'$]j[@"),
(rowData% "e4h#DVE$W#x5E!f4!E]7W#!y5Ff#p8M=^7X#!T:2v#q8N>h;4;U:J*{<$'i;m$X#`>('|<#(s?,#a>'(WA.&t?+$kB1i$XA-%~C+DlB7!cE#X#PDn#AX5i#$k6!g#]Gh#h#t:Y#o#W<~$=SJZ&Q#VCHh$iDy##]Np$k$`Gi#i#UJY&R#^Nq$j$!icd]$~vnv#f#5Tajf)#ewPz#z[[e#EEeUbb'$a]mh#vpwR#3f#oqUd)%]qYV#rUeA,=PYfT%&XVvDnjQ0_#Y#_Q}p*'Tkc3!]#3sT|f((!!o$R#{}pm/)!Tkc3&!Zfq3*njQ0XVvD&&osZ=+rUeA]qYV#$(uUj@,vpwR#a]mh#=e$PZhZ.-z[[e#ewPz#AD__h{&.~vnv#icd]$p#8}v_k*"),
(rowData% "e456VE3+x5O@f4IW#]7;$y5$;p8I!^7@IT:C7q8J!h;.d#U:D8{<25i;B*`>$%|<P%Z#s?&%a>#&WA*#t?%&kB,$XA)$~C*,lB+#cEr#X$PD)+k6N%}7%H]GICW<M]#j=`%ESJ_&7{EV$|#Z5_#DoOd%Z#`GJDUJ^&8pOe%Y#!m}vn$ScRY$G,]sXW&#icd]$~vnv#x#9k`we+$ewPz#z[[e#99mS{k%%a]mh#vpwR#+IwVza&&]qYV#rUeA(7PT_c$'XVvDnjQ0P#MaQ{q((Tkc3!R#-k`s^')!!R%V#T^Wn1*!Tkc3$!mZx*+njQ0XVvD&$ur|4,rUeA]qYV#$&yp]6-vpwR#a]mh##*kZXJ.z[[e#ewPz#z#}#RW{`/"),
(rowData% "e4u,]&VE~)P'x5s%m&f4d'c$]7u&V*y5j-W#p8U,X.^7t&U*T:x%R$q8x&b&h;`#g#U:t7Y;{<l#8i;a#f#`>`#1|<m#7s?GGa>a#2WA+It?HHkBo?n.XA,J~CZ)r#lBg%o&cEP*~&PDu$R1X5`'n(k6w)d%]Gf$T,b9P1t)t:o;X9pHnJb1VCUCP*iD~+^/]NVM_'`Gg$S,rHoJc1^NUM^'!yoQu%`T]`%u$]+yVnXQ##uTnc%[ix|$p#P)gUaUE$qiZQ%W}ek$t(}(uVvcQ#%m}vn$ScRY$z0R&iU~an#&icd]$~vnv#r*`$yPxTN'ewPz#z[[e#U9r9muzrh%(a]mh#vpwR#-OXYwP')]qYV#rUeA.GoXjY&*XVvDnjQ0:7ktme%+Tkc3!>#aQWv$,!!y?t-kXQe`%-!Tkc3q,{$ZbS|X#.njQ0XVvDu,R,ql_wj#"),
(rowData% "e4J#VE;Z#x5F4f4I$]7'_#y5E3p8$8^7K+T:?0q8#7U:f$j$kBi$Y#~CN)lB4<cED!PD(FTCz$@gD5=ZNa%#hD?!zE)Y#[NHZ#P8R#S#RQ#Q#T#v:V%]$SQ#U%[$TQ#X&X#_NW&W#!yoQu%`T]`%0X#eYmw'#uTnc%[ix|$%6}lQV$$qiZQ%W}ek$KLanl](%m}vn$ScRY$I.aZQc&&icd]$~vnv#A)a]vf%'ewPz#z[[e#f$j$]bhb3,!!i$Y#iYy|.-!Tkc3a#4P^g{(.njQ0XVvDJFgibp'"),
(rowData% "e4P#EVE.JT:N<q8OFh;Gg%U:M;{<,c#i;`$7`>;_#|<+b#s?W#Ja><^#WAf#(t?X#IkBW#~#XAg#'~C#S#lBT#-cE-IPD_%2X5OF]GP#Eb9P#E^GOFVC&]$iD[%DyLX%~$Y<X%~$SQ#W%P%{LW%P%TQ#X%~$!!!]#&sT|f(&vpwR#k^g^##a#Zg[t('z[[e#oxyo#t#{$qrhS3(~vnv#sd^R$U$L{Z}q-)ScRY$w~pd$E%VUl~%*W}ek${jTv$=5Vpqt%+[ix|$PVhX%/CXT[R&,`T]`%Tqzj%0U$ZPcz,-dooq%X]_|%R#`#uwsm*.hZST&]wq_&R%9is[w0"),
(rowData% "e4Z0o0VEv+Z3T:z1_-q8Y0n0h;~+JU:x#t+{<p2P'i;{$QH`>f1t%|<q2~&s?d,W,a>g1u%WAh%x.t?e,X,kBw%~/XAi%y.~Cc-S-lBv%P0cEqDe4PDb-T-X5Y0n0]GZ0o0b9Z0o0^GY0n0u:u3h#X<T)XGTJx:nE|Ex:nESQ#y:oEVJy:oETQ#x:nE!Tqzj%`T]`%c&yAyq]Sj%&icd]$tutQ$U@`%TwXo`%'ewPz#pZbo#x-z*}fqZn#(a]mh#lo}]#t/QCc|Vg|%)]qYV#hTkKZ#t*cmX|N*XVvDdiW:R'b(gmR]K+Tkc3`}s({(p$uyflG,!!a)U#Pp[sG-`}s(Tkc3k){$ctoSK.diW:XVvD_9i?weomV&"),
(rowData% "e4LAVE,FT:R#c%q8KBh;LT#U:[$F{<*e#i;KS#`>;a#|<)d#s?Y#Ja><`#WAQ$S#t?Z#IkB;KXAHE~CGElBP%b#cE+EPDHFX5KB]GLAb9LA^GKBsAZ#y#VCd$_$yLZ#W&v:Z#W&SQ#Y#X&{LY#X&TQ#Z#W&!!!V#&a`Uv'&vpwR#k^g^#(T&PQkX6'z[[e#oxyo#`#y#Zrto-(~vnv#sd^R$C2gVxU&)ScRY$w~pd$C%qpat%*W}ek${jTv$?7_yZT&+[ix|$PVhX%G|#RWxs,,`T]`%Tqzj%.p#Px|o*-dooq%X]_|%X$W$wXbX1.hZST&]wq_&>!iZ|p$"),
(rowData% "e4v#6VE5U$x5-,f4/=]71$y5.+p8-5^72#T:S#Q#q8u%z#h;1Y#U:T#R#{<_#Oi;2Z#kBi#JXA^#P#~CD]&lBh#IcE/i#PDb#U#i=^#P#RJ_#OrA_#OSJ^#P#iD@U%{ED>yLb#i$[5V$*^Nh%a$zLc#h$e9h%a$_Ni%`$!sd^R$tutQ$[$p#]pwe/#ewPz#pZbo#;3}fXf%$a]mh#lo}]#%)X]rN%]qYV#hTkK&7Vdee$&XVvDYh^Dq$|$Tyy~5'Tkc3U|y2D)oUar%(!!o#,{ccg*,lo}]#k^g^#,y#{[mQ+-pZbo#oxyo#Ec%gwkY1.tutQ$sd^R$p#4kbs{*"),
(rowData% "e4S$<VE![#x510f4/E]79%y52/p8-5^72+T:W#S#q8}%t#h;1[#U:X#T#{<a#Q#i;2]#kBi#JXA`#R#~CDZ&lBh#IcE!]#PDx#f#}7*0a9p%Z$]Gi%h$j=`#R#SJa#Q#sAa#Q#TJ`#R#[5c$,`Gh%i$pOV#r$kDV#r$qOU#s$!sd^R$tutQ$S$APWt]-#ewPz#pZbo#?7_yZT&$a]mh#lo}]#)3qceW$%]qYV#hTkK&?ez^`%&XVvDYh^Du$x$auyv5'Tkc3U|y2H)ykRU&(!!q#,RPpq*,lo}]#k^g^#*{#TfT_+-pZbo#oxyo#Ea%i~]R1.tutQ$sd^R$x#+a`c|*"),
(rowData% "e4Y#MVEo#Q&T:2[#q8Z#Nh;X#U#U:1]#{<{#5i;W#V#`>e%k$|<z#6s?JLa>b$,WAU#w#t?IKkB#6XAC1~C50lB$5cE7'PD&3X5Z#N]GY#Mb9Y#M^GZ#NiD2&{EW#X&yLH[&tAy#f#zLG]&pOQ#t$P?Q#t$qOR#u$!k^g^#lo}]#6~&ypQa:&!!k#/oZxQ*'U|y2Tkc3H(Ruw~%(Yh^DXVvDDBe^f}&)^SqU#]qYV#i#P%ovbY1*bnTh#a]mh#h#V#koaP++fYhy#ewPz#~#Lc|^]-,tutQ$icd]$E&VUl~%-xaXd$m}vn$3'sdVR$.|{ku$qiZQ%39sVb^%"),
(rowData% "x5'd#f4T$O]74Ey5D0p8.M^7_%a$T:FCq8-Nh;V#-U:ED{<]#4i;U#.`>NR#|<[#3s?2i#a>MQ#WAW%P$t?1h#kBd$,XAEn#k6=V#}7p%j#]G_&6rA}%1[N|%2VCe$+oOd$,[5S$P#`G1EpOe$+aG|%2_N}%1#XVvDdiW:}#d$soav1$Tkc3`}s(V#7{qmX(%!!k%c#oae_4&`}s(Tkc3:,X`Yx$'diW:XVvD28uux}$(hTkK]qYV#(@y}[`%)lo}]#a]mh#/@}^im%*pZbo#ewPz#=8wWuz%+tutQ$icd]$h%8y[[|3,xaXd$m}vn$Y%d#kYZx3"),
(rowData% "e41Y#VER#P#x54b#f42Z#]7V#S#y53c#p8q#3^7U#T#T:]$Z%q8p#4h;2JU:I6{<CP$i;r#)kBl#GXA.[$~Ch#3lBT$[%cEQ#OPDi#4s:b#n%V<c#ARJ!a&j=D~#fKCP$VC7T&]N8S&tA-]$hK.[$VJ!`&iK8._N7T&!Tkc3`}s(B+ypqn%#!!D)XQou%$`}s(Tkc3D0i}pQ&%diW:XVvD<Byaii&&hTkK]qYV#<m%op~e4'lo}]#a]mh#9_#PTsT)(pZbo#ewPz#f$w#R|tk1,[ix|$PVhX%`#S%wgXQ3-`T]`%Tqzj%<n%kU]p4.dooq%X]_|%8=eoc{%")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo16
