import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo96
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "(.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&]e}ns8Z$!#$%&'d#f#h#j#l#()d#*d#+d#,d#w=w=w=w=w=-d8m#p#s#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "-1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$S&!#$%&'()d#f#h#j#l#n#p#*+d#,-.V-e#g#/j#V-V-XI}H}H}H}H}H}H0QA") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% ")1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$VVZfo3l$!#$%d#f#h#&'d#(d#)d#*d#+d#,-.]8e#g#/p#V-V-V-}H}H0p.y#|#sJx#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$VVZfo3g#!#$d#%d#&d#'d#(d#)d#*d#+d#,-.d#f#/o#s+s+0e*u#x#{#~#R$pQ#w#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "&/TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8rY`xT$V#g#!#$d#%d#&d#'d#(d#)d#*d#+d#,-._?j#m#p#s#v#y#|#") (by decide +kernel)
def fs : List Pattern := [[[0,1,13],[3,4,14],[7,8,17],[9,10,11],[11,12,18],[9,18,17],[13,2,14]],
[[0,1,13],[3,4,14],[7,8,17],[8,9,10],[11,12,18],[10,18,17],[13,2,14]],
[[0,1,13],[3,4,14],[5,6,16],[8,9,17],[10,11,12],[13,2,14],[16,7,17]],
[[0,1,13],[1,2,13],[4,5,15],[5,6,15],[9,10,17],[13,14,15],[15,16,17]],
[[0,1,13],[1,2,13],[5,6,15],[6,7,16],[11,12,18],[13,14,15],[16,17,18]],
[[3,4,14],[6,7,16],[9,10,17],[0,13,20],[3,14,20],[16,8,17],[15,16,14]],
[[0,1,13],[4,5,14],[8,9,17],[11,12,18],[0,20,18],[10,18,17],[13,3,14]],
[[0,1,13],[2,3,13],[4,5,15],[0,20,18],[10,18,17],[8,17,16],[6,16,15]],
[[2,3,13],[5,6,15],[7,8,17],[0,13,19],[11,19,18],[9,18,17],[3,14,15]],
[[0,1,13],[2,3,13],[4,15,14],[15,6,16],[16,8,17],[17,10,18],[18,12,19],[13,14,19]],
[[9,10,18],[0,13,20],[13,2,14],[14,4,15],[15,6,16],[16,8,17],[12,20,18],[17,18,20]],
[[0,1,13],[5,6,15],[6,7,16],[9,10,17],[11,12,0],[13,2,14],[14,4,15],[16,8,17]]]
def ts : List Trace := [path0,
DiskCover.Shared.path77,
DiskCover.Shared.path62,
DiskCover.Shared.path69,
DiskCover.Shared.path69,
path1,
path2,
path3,
DiskCover.Shared.path78,
path4,
DiskCover.Shared.path36,
DiskCover.Shared.path66]
def db : List (List Row) := [(rowData% "e4b$m%VE[$p%x5^#Lf4#t#]7S$$y5]#l#p8r#C^7w#OT:Ab#q8g#*h;Cn$U:q%u#{<Dn$i;Do$`>o%t#|<Co$s?k#)a>Ag#WAR${#t?z#LcE-e$PDU$S#X5e$v#k6$B]Gf$V#b9.<t:~$3pHs$)}>|$0a@2CyLm$6tAU$S#jDV$T#}Ei$]#_Nh$[#vA&G`Ni$]#|Ll$5cGg$U#T8.NuHr$*!icd]$rjgW$n&%_vzv9#ewPz#n~Su#`#IZecY*$a]mh#jdpc#Gj#mW{R+%]qYV#fx]Q#&r#s}]{*&XVvDb^y?FY#c|qc)'Tkc3^rf.}$I}p[a1(!!g#!cR_l))^rf.Tkc3{$JafcW1*b^y?XVvDJ_#uuXQ*+fx]Q#]qYV#(w$e`dg0.~vnv#uok{#b$a#PmiR0"),
(rowData% "e4d$m%VEY$p%x5^#Lf4#t#]7S$$y5]#l#p8t#C^7y#OT:?b#q8g#*h;Cn$U:q%u#{<Dn$i;Do$`>s%t#|<Co$s?a$*a>KP$~C]#{#lBp$<cE)y#PD`#Q#X5g$v#k6$B]Gh$V#b90<t:Q%3pHs$)}>v$+yLw$,b@`$)WCa$*kD&I}Ec$w#_Nf$MYC2C`Ng$N|Lv$+cGi$U#T8,NuHr$*!icd]$rjgW$n&%_vzv9#ewPz#n~Su#`#IZecY*$a]mh#jdpc#Gj#mW{R+%]qYV#fx]Q#&r#s}]{*&XVvDb^y?HY#TQ[i)'Tkc3^rf.}$I}p[a1(!!g#!cR_l))^rf.Tkc3P%Jk{Tj1*b^y?XVvDe#X$u[o`/-z[[e#qTXj#d#g$uleo0.~vnv#uok{#h#Hqjmx*"),
(rowData% "e4]$d%VEq#s$x5X#Kf4(k#]7V$%y5U#k#p8{#D^7v#R#T:Jm#q8l#)h;#c&U:z%z#{<;g#i;Q#f#`>p#X#|<*Q$s?z#0a>P#x#WA`#Et?a#?kBp#r$XAT&9X5b$y#k6#?]Ge$Y#b9/;t:R%0pHr$.X<T#z$k=4<gKf#a$b@<2tAr$_#zLX$n#XCq#s$}Ep#r$bGd$Z#S8/MtHs$-kKg#`$R?BB}LW$o#!!!}%Awoz_6#^rf.Tkc3_#@Tjdf)$b^y?XVvDP#g#ykSV+%fx]Q#]qYV#&u#_ugV+&jdpc#a]mh#Ce#XzS]*'n~Su#ewPz#|%g$mqrz9(rjgW$icd]$l#!gr[Z*)vUzi$m}vn$h#I}zl}**zp^{$qiZQ%Kj#m}y]++~[q^%uTnc%!d#}zPa),SwTp%yoQu%c$[%kUSf6"),
(rowData% "e4_?Y5VEo#X(x5k-x%f4P&T*]7i-Q#y5Ow,p8{2g#^7l.{.T:V,]?q8z2f#h;Q%c4U:~0*{<|)R/i;l3S(`>l(y1|<j;n:s?~._+a>m(x1WA^3[*t?P/^+kBr%h'XAa)f(~C`'W'lB}?j3cEn#W(PDa'X'X5^CV-k6v%l)]GVGh%l6r(@~7T#x-^Go'Z-u:y&d?X<]/)TJU4m?Y<c)U.l=iCm-UJzJ:uA}+s0XCY<T9{L]2vGbGtLp)WJuLq)XJ]2vG}L[2wG!!!}@Q/w{xPf%#!Tkc3k1Z&]Z~yr#$njQ0XVvDi,u+o`mRi#%rUeA]qYV#_&c0oxi]l#&vpwR#a]mh#t(u=myvhQ%'z[[e#ewPz#Q4k4Pdv]s$(~vnv#icd]$j;}(qQn]v$)ScRY$m}vn$WBt*aTkri%*W}ek$qiZQ%b(j(mzbqN+[ix|$uTnc%^&j3m~l[{#,`T]`%yoQu%m%~-eVnV`#-dooq%}ZeW&m:r8_f]fj%.hZST&muff&q%OuPc}4"),
(rowData% "e4k@W4VEg>a2x5w+Y%f4u%{(]7k+S#y57g+p8k/J^7Q,y,T:q-c*q8j/Ih;|$g9U:p-b*{<z7{4i;`/`+`>t/e,|<p<d7s?l-u*a>p%f:WAf/]#t?m-t*kBb-p'XAg/[#~C?n1lBc-q'cE_%r'PDR*q$X5`D]-k6v%z(]GXH`&l6h'@~78t+^GR'V+X<_2U0k={<{4TJYMt&l=q7b2~>g3R0hKWIa$kDb)}.}EtAl,_NXI`$bGYMt&WJZMu&kKXI`$aNWIa$!!!R^#v#T|o^l(#!Tkc3m/q%{ZRyh#$njQ0XVvDT+c*g|e`_#%rUeA]qYV#i%s-owvu^#&vpwR#a]mh#x#i)uR|tG'z[[e#ewPz#n0T1_g[kZ$(~vnv#icd]$[Ek+u]RZy%)ScRY$m}vn$fJ~,]Wmne&*W}ek$qiZQ%^1p1usj}_$+[ix|$uTnc%x#h)uR|tG,`T]`%yoQu%T$|(ubUeE-dooq%}ZeW&s,|+{kdej#.hZST&muff&a-Q%yZhW]#"),
(rowData% "e4qFa9VE|+q+x56$f4/8]740y55#p8Y#{#^73/T:n%V3q8~Jy$h;l(s0U:[)^2{<r6V&i;m(r0`>j*Q$|<c&~)s?~,`0a>T0Q*WAr)r-t?c8t(kBLj+XA]*P(~CV%h-lBs0}6cE}+p+PDU%i-a9$/s:{,GoH|,V#j=a2y%|>h'T,fKv,|/sA9s'VCn1b-yLX2o'[5bFv9SQ#cFw9e9XLf&sHt'_>TQ#bFv9jKk=f1d@b-V7|LW2n'kKr2e?uHs2d?!X]_|%dooq%s<RCZaqRp&#yoQu%`T]`%(:Rlrk$$uTnc%[ix|$#.Zrr[#%qiZQ%W}ek$l#m#{cgR-&m}vn$xaXd$nNP6sUUPc''icd]$tutQ$x/j#i{zri#(ewPz#pZbo#U0l,oeoj|#)a]mh#lo}]#W&Q,qdgUY#*]qYV#hTkKT%b8Zqckg$+XVvDdiW:o0h4iQnql$,Tkc3`}s(X+j%w_hyS#-!!y3e+kcgu~#.`}s(Tkc3w(w#aww}D"),
(rowData% "e4ha(yR%VEj`#^Y$x5no#T~#f4^p'xu$]7tw#Rf#y5q(lr$p8pP%Ya#^7uw#Qf#T:Uu$pl#q8gh%So%h;rCpV$U:m^$u){<^a#n}&i;cx)uo$`>Za#b}&|<_a#o}&s?cx)tn$a>Ya#c}&WAR^$j)t?[C]V$kBih%Xt%XAft$wl#~C_n#Tq#lBn{$Vc#cEZ2mn#PDne#tGX5}l'no(k6}h#iD]GzU)V{'t:i8{d#W<nU)S:pHVn(vKa@UV)i9sAe8[e#yLqn(sLjDn*^J|EaOq;^NpFm0]5yd(oc(_Nxd(nc(YCx<^W'`NkZ)RT(|Lpn(rLcG{U)U{'g9t8_P'uHUn(wK!w~pd$ScRY$Sq)kIodeP]I#icd]$tutQ$|`)tGVVorfG$ewPz#pZbo#Sq#j]#ix_ts,%a]mh#lo}]#zW#[v$T`a{d1&]qYV#hTkKaCt['qTSXz<'XVvDdiW:yj#z}#cuadt.(Tkc3`}s(Th(x^$V}fwtD)!!iq$.iWxnz/*`}s(Tkc3Xh(m_$cQvVwD+diW:XVvDuj#q}#e_d]s.,hTkK]qYV#RDPb'{uTyf=-lo}]#a]mh#`^#ZT%ojTV~2.pZbo#ewPz#dT#wGTVuj|("),
(rowData% "e4Q#p#VEJ5x5G3f4]#z$]75Ay5L(p8(?^7:4T:y#n$q8}#]$h;P#AU:(V#{<_$6i;Ka#`>q#2|<f#a#s?Dq$a>p#1WA@q#t?j$-kBU$P$XA?p#~C;JlBd#t#cEI6PD<IX5]$R#k6%.]GW$^#~7%0b9S$l#^GX$_#u:~#i#X<%?TJT$I[5f$k%^Ng$j%XCk%+_Nf$k%{LS#`%d@w#d$|LT#a%jKz$Ko=Gt#kK{$LXJS$J!k^g^#vpwR#)U$]rSw,#]qYV#hTkK6^%cQ`y2$XVvDdiW:8;PTmr%%Tkc3`}s(@-P{fj%&!!w%3ezSo5'`}s(Tkc3V#6TP_V((diW:XVvDc#u#saqe-)hTkK]qYV#,q#sQ~n**lo}]#a]mh#Ma$R[_w.+pZbo#ewPz#z#e#XlkU.,tutQ$icd]$t$0kxeX0-xaXd$m}vn$~#K{sPV-.|{ku$qiZQ%/5kylp$"),
(rowData% "e4Q$R$VEAr#x5?P#f4`#x#]7[#(y5@Op8Of#^7FIT:I-q8_#x$h;7EU:J.{<*?i;<4`>P$r$|<V$c$s?R#Ea>(Z#WAc$4t?Me#kBu#4XAh#e#~CDy$lBt#3cEBs#PDn$-}78Da9p$P%]GZ$r%W<%4j=^$r#SJc$a#}>U$i#a@%?yLZ$I[5c%)`GY$s%pOW#j%kD{#l$qOX#k%_NS%MvAIv#`NT%N|LY$Jg9c$a#XJb$`#!w~pd$ScRY$r$0Tzj}/#sd^R$~vnv#~#IPtkQ-$oxyo#z[[e#=IVtYb'%k^g^#vpwR#+`$T[W|-&]qYV#hTkK6U%eevP2'XVvDdiW:49_db^%(Tkc3`}s(D-_rt|%)!!V&1aQPZ7*`}s(Tkc3X#6qZW`(+diW:XVvDe#w#_~Yt-,hTkK]qYV#.w#sVt`+-lo}]#a]mh#Q#g$VSom/.pZbo#ewPz#|#g#gVed."),
(rowData% "e4Q$Q$VE}#t%p8!#T:Z%t$q8g$i#h;m#x#U:V#{${<g%8i;l#y#`>e$4|<Q$_$s?_#T%a>d$3WAN]$t?[%9kBr#i$XAM[$~Cd#P$lB`#[%cEU%3PDe#~#X5R$R$]GQ$Q$b9f$f#^Gg$g#u:`&'TJR$U$qH_$]$UJQ$V$l=d#t$hKg%@iKf%?c@}#j${Li#Z%|Lh#Y%YCT%D`Nj#g$aNk#f$PFX#X&sOr$p#dG5<vH^$[$tOs$q#!k^g^#vpwR#%v'TxiU?%Tkc3!!#Wl],&!!q'[#R]x[?'`}s(Tkc3s$R#Zsww0(diW:XVvDy#a$codY1)hTkK]qYV#4q$Z^bu/*lo}]#a]mh#U#q$oYbv0+pZbo#ewPz#^$s#}hvm0,tutQ$icd]$p$.eSzp/-xaXd$m}vn$t$[#qvuf1.|{ku$qiZQ%p#b$alex0"),
(rowData% "e4y#o%VEU$e$x5e#P$f4U%4]7b#Z%y5d#~#p8M]$^7t#j$T:^%:q8N[$h;d$4U:_#S%{<Q$^$i;e$3`>l#x#|<i%9s?V#z$a>m#y#WAs$n#t?Z%w$qAr$o#ZNs$n#Y5]#Q&^Go#m$QQ#z$e#_Gn#l$P8X%?qHh#]%rHi#[%v:P$k$UJh%BVJi%Am=f#w$iKQ$U$jKR$V$d@`&&|L_$Y$PFV$d$VQ#48aNh$}#~L^$Z$bN+/WQ#i$z#!uTnc%Qh~W%-T(uxbn@#qiZQ%|{ku$p#c$alex0$m}vn$xaXd$v$Z#Pysj1%icd]$tutQ$r$/Tzj}/&ewPz#pZbo#`$r#wamu0'a]mh#lo}]#U#p$oYbv0(]qYV#hTkK4p$Z^bu/)XVvDdiW:{#b$kWch1*Tkc3`}s(s$Q#Zsww0+!!}'X#wugl@"),
(rowData% "x5e$/f4AZ%]7k$w#y5j$Hp8k#q#^7j$$T:+o$q8j#p#h;S#e$U:d#h${<r$Ji;6[$`>[$4|<Nz$s?^$S#a>e$KWAf#t#t?g$,kB!z#XAe#X#~Co$d%lB}#g%X5|#,k6(9]Gw#0W<@)j=7g$SJ)^$k=]$5}>):gKS$%tA$>WC|#j#zL{#NkDn$e%]5o$d%bGv#/S8!x#tHw#X$uHv#W$y:o#'XJ*_$lKT$&f@)J~Lz#M#yoQu%SwTp%s#{$_iVb3$uTnc%~[q^%!o$s{vk/%qiZQ%zp^{$Os#sWb],&m}vn$vUzi$t#Ne}Qa,'icd]$rjgW$h$%_WQ{.(ewPz#n~Su#^$b#Zqkt/)a]mh#jdpc#^#h$mlpi0*]qYV#fx]Q#(~#_cn[,+XVvDb^y?P#j#apWh+,Tkc3^rf.e#Ck[p[*-!!m&$uhPp9")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo96
