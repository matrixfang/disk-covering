import DiskCovering.N21.Classification.TrailWords
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim12Geo0
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "+/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$[e}ns8`%!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#m@m@m@m@m@m@m@m@.T7p#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "&/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$[e}ns8g#!#$%d#f#h#&'d#(d#)d#*d#+d#,d#-d#m@m@m@.|=k#n#q#t#w#z#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "*/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$[e}ns8}$!#$%&'()d#f#h#j#l#n#p#*+d#,d#-d#m@m@m@m@m@m@m@.f8o#r#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "%/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$[e}ns8U#!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-d#m@m@._?j#m#p#s#v#y#|#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "'/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$[e}ns8x#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#m@m@m@m@.k<l#o#r#u#x#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "(/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$[e}ns8Z$!#$%&'d#f#h#j#l#()d#*d#+d#,d#-d#m@m@m@m@m@.Y;m#p#s#v#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ",/mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$[e}ns8q%!#$%&'()*+d#f#h#j#l#n#p#r#t#,-d#m@m@m@m@m@m@m@m@m@.r5") (by decide +kernel)
def fs : List Pattern := [[[0,1,12],[4,5,14],[12,13,14]],
[[0,1,12],[5,6,15],[12,13,15]],
[[0,1,12],[6,7,16],[12,13,16]],
[[10,11,17],[0,12,17],[2,18,12],[4,19,18]],
[[4,5,14],[11,0,19],[3,14,13],[12,13,19]],
[[3,4,13],[10,11,17],[0,12,17],[2,13,12]],
[[1,2,12],[5,6,14],[10,11,17],[0,12,17],[2,13,18],[4,14,18]],
[[1,2,12],[7,8,15],[10,11,17],[0,12,17],[4,14,19],[6,15,19]],
[[1,2,12],[8,9,16],[10,11,17],[0,12,17],[0,17,19],[10,19,16]],
[[1,2,12],[8,9,16],[11,0,18],[0,12,19],[10,17,19],[10,18,16]],
[[1,2,12],[2,3,13],[5,6,14],[10,11,17],[0,12,17],[4,14,13]],
[[1,2,12],[4,5,14],[7,8,15],[10,11,17],[0,12,17],[6,15,14]],
[[1,2,12],[8,9,16],[10,11,17],[11,0,18],[0,12,17],[10,18,16]],
[[0,1,12],[3,4,13],[7,8,16],[10,11,17],[2,13,12],[9,17,16]],
[[0,1,12],[9,10,17],[2,13,12],[4,14,13],[5,15,14],[7,16,15],[8,17,16]],
[[6,7,15],[9,10,18],[0,12,19],[2,13,12],[4,14,13],[5,15,14],[11,19,18]],
[[0,1,12],[1,2,12],[3,4,14],[4,5,14],[5,6,15],[7,8,16],[9,10,18],[6,16,15],[11,19,18],[14,15,20],[12,20,19]]]
def ts : List Trace := [path0,
path0,
path1,
path2,
path2,
path2,
path0,
path3,
path2,
path3,
path0,
path3,
path4,
path5,
path6,
path0,
path0]
def db : List (List Row) := [(rowData% "R3T%R%aBh#2f4>a#S3j#4y5:y#g4U$K^79y#z59x#q8U$L_7:x#U:l#3r8>`#i;h#1V:V%Q%|<GGj;i#2a>-O}<HHt?.Ob>.P#XAHGu?-P#lBi#1YAGHt3h#d%W5i#5fD!y%a9i#6s:h#e%]G!x%hD!x%^G!y%!uTnc%`T]`%k#c%}ijY3#qiZQ%[ix|$Ms#eb^X,$m}vn$W}ek$l#NVqjl+%icd]$ScRY$Q#!uT[a'&ewPz#~vnv#l#MVqjl+'a]mh#z[[e#Or#X~}],(]qYV#vpwR#m#b%}a^Y3)XVvDrUeAB7Xqjy%*Tkc3njQ0<)ZY||$+!!:!iS^p$,njQ0Tkc3<*ZY||$-rUeAXVvDB8Xqjy%"),
(rowData% "R3m$w$aBS#,f46i#S3j#:y5<y#g4l$A^79y#z5;x#q8f#a#_7:x#U:n$Cr8g#`#i;S#[#V:X#Q#|<ECj;q%U#a>+C}<FDt?*?b>,DXA<;u?)@lBT#+YA;<t3Q#`%W5X$GfDU#X&s:g#u#V<l$c$oHV#W&hDV#W&pHU#X&!uTnc%`T]`%i#R%k[od1#qiZQ%[ix|$U#R$PoR~-$m}vn$W}ek$Q$X#P^uS.%icd]$ScRY$S#!RShk'&ewPz#~vnv#M9m|ik''a]mh#z[[e#W#S$cux].(]qYV#vpwR#&^$qluv-)XVvDrUeA{$x#VZYo1*Tkc3njQ0<!{~Sh$+!!4&V_fP$,njQ0Tkc34&VpT}#-rUeAXVvD:2P}ox$"),
(rowData% "R3~$U#aBg#^#f4Q#U#S3T#U#y5=;g4}$M^7)=z5><q8*=_7*>U:>;r8)>i;}$LV:=<|<T#X#j;Q#X#a>g#_#}<~$T#t?:y#b>f#^#XA9y#u?9x#lBf#_#YA:x#t3{#]$W5z#T$fD!`&V<z#S$i={#[$RJ!a&hD!a&SJ!`&!a]mh#z[[e#h#d$XXvo0#]qYV#vpwR#$[$}udl-$XVvDrUeAa$h#gQjp.%Tkc3njQ06#{TsQ$&!!2!PrXu#'njQ0Tkc36${TsQ$(rUeAXVvDa$g#}sjg.)vpwR#]qYV#$a$eW{Q.*z[[e#a]mh#h#c$wnkf0+~vnv#ewPz#M<ehWq',ScRY$icd]$Q#!uT[a'-W}ek$m}vn$M;ehWq'"),
(rowData% "R3P#e$aBY$-f4:{#S3[$Iy5j#{#g49z#^7d#i#z59p$q8`$%_7e#h#U:W$9r8i%f$i;[#[#V:X$:|<5j#j;]#]#a>6n#}<6k#t?k#f#b>5o#XAa&4u?j#g#lBi#BYAf#NpAx$`#SCB5dKX$u#u3]#j#gDLa%eKW$t#l6T$FxLW#k$hDK`%c9W#k$yLX#j$!qiZQ%[ix|$Y#X$sgwt.#m}vn$W}ek$r#R#mwbc,$icd]$ScRY$S$!kYgq,%ewPz#~vnv#|#W#XkXq-&a]mh#z[[e#Kl#yT]g+']qYV#vpwR#a#~$gheZ1(XVvDrUeALCkgbl')Tkc3njQ0H/a~pe&*!!J%kuff&+njQ0Tkc3V#*VYQf',rUeAXVvDu$y#Zi[`1-vpwR#]qYV#$o#y]Pg*"),
(rowData% "R3Nk#aBz#*f4@g$S3d$d#y5Ag$g4?f$^7v$Z#z5Bf$q8f$2_7X#t$U:r#Kr8u#Ci;U$S$V:}%!|<Ah$j;V$T$a>@f$}<Bi$t?P$|#b>?g$XAR%Cu?~#}#lBi%k$YAQ%D`9B4r:Y$L[Gi#^#TCl#r$u3g#'ZN(y$~7o#k#^Gh#_#zE'x${E(y$]N'x$!qiZQ%[ix|$Ms#eb^X,#m}vn$W}ek$t#R#]yal,$icd]$ScRY$`#!swR{(%ewPz#~vnv#U$[#esUq.&a]mh#z[[e#^#d$Tt[W0']qYV#vpwR#$n#y]Pg*(XVvDrUeAw#S$kui{/)Tkc3njQ0e#5am]g)*!!a#$P^g{(+njQ0Tkc3a#:us~_),rUeAXVvDR#Z#aXWS*-vpwR#]qYV#8_%VPnz2"),
(rowData% "R3Le$aBU$+f4:y#S3Y$Iy5f#y#g49x#^7p#_#z55l$q8r#%_7L`#U:S$7r8i%h$i;Y#Y#V:T$8|<3f#j;Z#Z#a>6j#}<4g#t?g#d#b>5k#XA_&4u?f#e#lBg#BYAd#N|7F$`9t#m$xEP#n$qAx$`#TC@7eKZ$w#v3_#j#hDLc%fKY$v#m6{#D{EOo$iDKb%!qiZQ%[ix|$Y#Z$csu}.#m}vn$W}ek$p#P#_^iT,$icd]$ScRY$~#!P^}[,%ewPz#~vnv#U$^#{[yu.&a]mh#z[[e#Gd#Zq_g*']qYV#vpwR#e#~$kW{Y1(XVvDrUeAJC{[cg')Tkc3njQ0H-iXg`&*!!H%eYY[&+njQ0Tkc3R#(T|T}&,rUeAXVvDw$w#_g[[1-vpwR#]qYV#$o#y]Pg*"),
(rowData% "R3a$V#aB^$Jf4o#V$S3p$-y5;y$g4t#h#^7?m$z5`$l$q8^$o#_7@l$U:h$6r8g#[$i;x#MV:{#E|<S$Q$j;_&!a>?f$}<T$R$t?Dn$b>@g$XAu%U$u?Co$lB}#/YAQ#s#W5(=j6{#o#fDQ$Q#s:>2V<d$N]Gw#^#rAr$4UC2;fKc$*w32IiDR$R#gKb$)n6P#z#zLO{#e9H>aGv#_#{LP#z#!uTnc%`T]`%$P$ir}[,#qiZQ%[ix|$Q#y#wYX~,$m}vn$W}ek$`$a#_gey/%icd]$ScRY$~$!id|b1&ewPz#~vnv#n#Me|_u+'a]mh#z[[e#Q#v#gp|t,(]qYV#vpwR#$r#Roh{*)XVvDrUeAZ$Q$ylcq0*Tkc3njQ0e#5am]g)+!!c#)VysV),njQ0Tkc3R%:is[w0-rUeAXVvDLe#RxUr*"),
(rowData% "R3z#Q#aB}#Ef4Y#n#S3X$&y5(n#g4]#N^7Bf$z5]$i%q8o%x#_7Ag$U:{#9r8O{#i;}#V#V:z#:|<]#s#j;Y$#a>%w#}<^#Q#t?Oo%b>[$n%XAx%}#u?P#n%lBn#,YAJl#W5#Bj6b$x#fDe$X#i=$A{>a$w#oHb$U#rAP%1UC/<fKp$+w3-NiDd$W#gKq$,d9n$#^No$$Z<.S#sHc$V#_Nn$#!]qYV#vpwR#$v#kPPb+#XVvDrUeANj#ilnc+$Tkc3njQ0c#AqXq})%!!}$R#wTmX1&njQ0Tkc3}$>}y}o0'rUeAXVvDLc#gkVi*(vpwR#]qYV#$o#y]Pg*)z[[e#a]mh#Mq#XvZ~+*~vnv#ewPz#b#FuS[X*+ScRY$icd]$[%!ZYhr2,W}ek$m}vn$x$p#_igT3-[ix|$qiZQ%Eb#]ikX*"),
(rowData% "R3Nw#aBx#)f4<w$S3S%`#y5OT$g4KS$^7[$e$z5!`&q8Q%L_7]$d$U:x$Ar8R%Ki;|#z#V:y$B|<Aj$j;}#{#a>{#x%}<Bk$t?w#f#b>'c$XAk%2u?x#_$lBc#:YA`#P#W52Cj6P#]$fD`#h#{>t#g#_@$GRJs#?rAS$GUC81fKm#X#w3.1iDa#i#gKl#W#x3y#'^Nx#(uA'9_Ny#'VJr#@!qiZQ%[ix|$Ko#Z`dp+#m}vn$W}ek$h$g#sYr~0$icd]$ScRY$z#!eaev+%ewPz#~vnv#[$z#Riqw0&a]mh#z[[e#Eh#c||s*']qYV#vpwR#*l#T`|Z*(XVvDrUeALY#cgYs))Tkc3njQ0]#?Rq{])*!!m$^#ubdc/+njQ0Tkc3q#L]XUy+,rUeAXVvDq#o$gnbV2-vpwR#]qYV#$i#V~Xv)"),
(rowData% "R3^#OaBa#9f4x#^$S3i%1y5'`$g4w#g#^7Bj$z5{#w%q8}#z#_7Ak$U:y$Ar8|#{#i;R%LV:x$B|<]$e$j;Q%Ka>!a&}<[$d$t?KT$b>OS$XAS%a#u?<v$lBv#*YANv#W5$Hj6t#f#fDs#@{>P#[$_@2DRJ`#i#UC82v3S$HxLm#W#w3':iDr#?]Ny#(tAy#(^Nx#'uA.2{Ll#X#VJa#h#!]qYV#vpwR#$h#V~Xv)#XVvDrUeAo#n$gi`Q2$Tkc3njQ0q#I]Pit+%!!m$]#ubdc/&njQ0Tkc3]#@Rq{])'rUeAXVvDLZ#cgYs)(vpwR#]qYV#*m#T`|Z*)z[[e#a]mh#Ei#c||s**~vnv#ewPz#[${#Riqw0+ScRY$icd]$z#!eaev+,W}ek$m}vn$h$f#sYr~0-[ix|$qiZQ%In#kU~j+"),
(rowData% "R3c$V#aB`$Jf4q#V$S3r$-y5?P%g4v#j#^7E]$z5Q$[$q8W$o#_74p$U:f$4r8g#Y$i;v#MV:y#C|<Q$|#j;a&#a>?b$}<R$}#t?Bj$b>@c$XAs%W$u?Ak$lBP$/YAQ#u#W5(;j6y#m#fD~#Q#k6H`$}746yEY#{#t:>2W<h$P#^G{#`#sAp$4VC2;gKa$*x32IjDP$R#hK`$)e9B<aGz#a#}EZ#z#!uTnc%`T]`%$P$ir}[,#qiZQ%[ix|$Q#y#wYX~,$m}vn$W}ek$f$e#Vdgp0%icd]$ScRY$v$!ckzg0&ewPz#~vnv#t#Q#]yal,'a]mh#z[[e#Ov#odWp,(]qYV#vpwR#$p#wf]q*)XVvDrUeA_$~#oubr0*Tkc3njQ0c#5sbd^)+!!a#)P^g{(,njQ0Tkc3R%4Ramg0-rUeAXVvDNg#ZaTQ+"),
(rowData% "R3z#Q#aB}#Gf4Y#l#S3X$&y5(p#g4]#N^7@d$z5]$i%q8u%z#_7?e$U:k#)r8Ei#i;{#R#V:x#F|<]#q#j;W$%a>%w#}<^#Ot?Oq%b>^$p%XAx%P$u?P#p%lBn#,YAJl#W5#@j6b$v#fDe$X#a9~$4s:0=]Gq$,j=$A|>c$y#pHd$W#sAP%3VC/>gKp$+x3-NjDd$W#hKq$,Z<.MsHe$X#aGp$+!]qYV#vpwR#$x#uX[l+#XVvDrUeANh#smSZ+$Tkc3njQ0c#CZfmS*%!!{$T#qh`}0&njQ0Tkc3V%:sY}Y1'rUeAXVvDFa#k~~})(vpwR#]qYV#$w#kPPb+)z[[e#a]mh#Km#yT]g+*~vnv#ewPz#b#Hk}s^*+ScRY$icd]$^%!iWt|2,W}ek$m}vn$x$p#_igT3-[ix|$qiZQ%Eb#]ikX*"),
(rowData% "R3n#FaB*l#f4z$:S3e#W%y5U$Q#g4X$I^7W$U$z5a&(q8Ah$_7X$V$U:@f$r8Bi$i;P$|#V:?g$|<T%Cj;~#}#a>w%R$}<S%Dt?c#y#b>`$)XA1e%u?Y$z#lBCg#YAOf#W5D2j6Y$LfDg#[#{>f#x#_@H$RJ@w#rALx#UC,0fKU#k#VC2)w3'T$yL+z#x320jDf#]#hKV#j#uA6%{L,{#VJ?v#!ewPz#~vnv#f#GRZRp*#a]mh#z[[e#f#n$]Xek1$]qYV#vpwR#$z#Rbgv+%XVvDrUeAX$~#qTec0&Tkc3njQ0g#3VR{j)'!!a#$P^g{((njQ0Tkc3a#:us~_))rUeAXVvDT#Z#PdVX**vpwR#]qYV#Du$atuX0+z[[e#a]mh#Mq#XvZ~+,~vnv#ewPz#j$i#mYr^1-ScRY$icd]$r#!_hc{*"),
(rowData% "R3^$s%aB^$r%f4`#P#S3%x#y5U$&g4_#p#^7x#Gz5{#Q#q8Ef#_7k#,U:=Y$r8s%y#i;>Y$V:>Z$|<s%z#j;=Z$a>k#)}<Ei#t?}#R#b>x#FXA]#q#u?W$%lB%y#YA^#Ot3c$x#W5$BfDd$X#}70>a9|$3yEo$+j=|$4|>0=SJo$,sA$AVCc$y#gKd$W#n6,N|En$,jDe$W#c@,MiKe$X#VJn$+!icd]$ScRY$l&!PRkn9#ewPz#~vnv#d#Iyhml*$a]mh#z[[e#Gl#m~v[+%]qYV#vpwR#$x#uX[l+&XVvDrUeAF[#g~Vm)'Tkc3njQ0V%1ePUt0(!!Z#!mho[()njQ0Tkc3V%0mYzn0*rUeAXVvDFa#k~~})+vpwR#]qYV#&w#mwva+,z[[e#a]mh#Km#yT]g+-~vnv#ewPz#b#JRghc*"),
(rowData% "R3c&.aBh$g$f4i#@S3h#Ny5V#X$g4W$-^7<R$z5U$U#q8b#R$_7;Q$U:j${#r81n%i;j$DV:m#d$|<h$U#j;k$Ca>|#[$}<Z%,t?7d$b>X$w#XAL^$u?@R$lBi$f$YA9i%t3x$Y#W5@3fDZ$m#_@)4qA3Y#eK<Hl6P#Q#zEZ#o$hDY$l#c9s#m#_G9R#{EY#n$v:N:rHf#:`G:Q#m=ALVJE3sHg#9Q?+6jK;GWJF4!yoQu%dooq%y#s$VU^}2#uTnc%`T]`%!m#}m~Z*$qiZQ%[ix|$Q#{#wfQX-%m}vn$W}ek$j#LXvh^+&icd]$ScRY$|#!s_qQ,'ewPz#~vnv#z$r#mSac3(a]mh#z[[e#Mp#XvZ~+)]qYV#vpwR#$x#uX[l+*XVvDrUeA]#Q$]uf_.+Tkc3njQ0q#=_Y[T+,!!k#-oZxQ*-njQ0Tkc3P$R#y[`k-"),
(rowData% "R3k%c$aBd%]#f4w#w#S3|$*y5/T%g4v#v#^7?i$z5t#h$q8l$a#_7@h$U:l%@r8w#x%i;W%MV:Z%^#|<r#[$j;w$:a>K^%}<g%m$t?q#~%b>L_%XAV$z#u?1w$lBe%9YAY$g$U<26h=r#1nHc#%_@`#X#qA&;wL]#=v3=j$hDy#q$[N[#'m6T$;{E+]%iDx#p$d9Fi$`GOD|E,[%w:4@sHb#&aGP#CYC!C`N]#(|L[#>!uTnc%`T]`%(o%Xxzr4#qiZQ%[ix|$U#P$TTzt-$m}vn$W}ek$U$]#esUq.%icd]$ScRY$d$!wzjg.&ewPz#~vnv#|#W#XkXq-'a]mh#z[[e#t#Y%]m}x4(]qYV#vpwR#$[$}udl-)XVvDrUeAT#r#_p|h,*Tkc3njQ0k$AVdrW/+!!m$Aubdc/,njQ0Tkc3u#L_]e],-rUeAXVvDZ#}#P]sv-"),
(rowData% "R3o%o#aBf%P$f4i#a$S3r$-y5*s$g4^$f#^7t#}%z5z#x%q8^$k#_7.v$U:[%(r8y#l$i;t$n#V:y$h#|<[$j$j;{%%a>3v$}<X${#t?u#|%b>q#}%XAR$t#u?/q$lBq%!YAU$g$t3Kb#W5H&fD&_#X5#Mk6s#V#gDp#)~7i#U#b9%R#^Gd#&c9:!u:=H_G&Gv:P#<Y<Q#<rH$U#m=&@P?^#U#VJZ#8d@f#]#vA&A|Lc#;]<%X#XJY#7uH_#A[C+~#bNm#e#~Lb#<eGa#DwH`#w#uO!j$pDm#U#vO!k$dNl#d#!uTnc%`T]`%*o%Zpnr4#qiZQ%[ix|$Y#T$Rebb.$m}vn$W}ek$U$]#esUq.%icd]$ScRY$p%&}VR|4&ewPz#~vnv#Q$[#uoz^.'a]mh#z[[e#b#f$otgk0(]qYV#vpwR#&W%R]Y^2)XVvDrUeAo#n$gi`Q2*Tkc3njQ0u#K_]e],+!!g%!cXzx3,njQ0Tkc3s#LX{eS,-rUeAXVvDk#g$exgQ1")]
theorem verified : RimProjection.verifyAll 12 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 12 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim12Geo0
