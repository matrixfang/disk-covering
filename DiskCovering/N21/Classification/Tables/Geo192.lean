import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo192
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "*.mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$clSRY)^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)}$!#$%&d#f#h#j#'(d#q2q2q2)*+g5e#g#,m#V-V-w@-u<") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ")2mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)l$!#$%d#f#h#&'d#(d#)d#*d#+d#,d#w=w=w=-./d#f#0l#1REr#u#x#{#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "&0~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6g#pkSRY)fZ`xT$wZ`xT$!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#-a*.{#/d#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "(-eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8Z$!#d#$%d#&d#'d#(d#)d#*d#+d#R;,U;i#l#o#r#u#x#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "--rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$yVZfo3S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "'-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf6x#!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "-0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.h#PBPBPBPBPBPBPB/x9") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "%-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$|wxTf6U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "!0!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TiSRY)!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<e<e<") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$V#g#h#!#$d#%d#&d#'d#(d#)d#*+,d#f#-i#s+./0REr#u#x#{#") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "/5aw^hx:^e}ns8~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$mX`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)p]`xT$k[`xT$|[`xT$_]`xT$f&v&!#$%&'()d#f#h#j#l#*o#T4T4+,-_1e#g#.y#V-V-ZBPB/PB0f#1d#2d#34") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[11,12,18],[8,17,18]],
[[1,2,14],[8,9,18],[9,10,11],[12,13,0],[18,12,19],[0,14,19]],
[[10,11,18],[12,13,19],[0,14,19],[14,3,20],[15,6,20],[19,20,18]],
[[0,1,14],[2,3,14],[5,6,7],[7,8,16],[9,10,16],[12,13,0]],
[[3,4,14],[6,7,16],[0,14,19],[12,19,18],[10,18,17],[8,17,16]],
[[0,1,14],[2,3,14],[3,4,5],[8,9,17],[11,13,18],[10,18,17]],
[[9,10,18],[12,0,14],[8,18,17],[6,17,16],[4,16,15],[2,15,14]],
[[0,1,14],[3,4,15],[10,11,18],[11,12,13],[7,9,18],[14,2,15]],
[[11,12,19],[12,13,0],[5,7,16],[0,14,19],[4,16,15],[2,15,14]],
[[3,4,16],[6,7,8],[11,13,19],[8,18,17],[5,17,16],[10,19,18]],
[[0,1,14],[2,3,14],[6,7,16],[10,11,18],[12,13,18],[14,15,16]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,16],[12,13,19],[15,16,19]],
[[0,1,14],[2,3,14],[7,8,17],[10,11,19],[12,13,19],[14,15,17]],
[[0,1,14],[2,3,14],[8,9,18],[10,11,19],[12,13,19],[14,15,18]],
[[0,1,14],[5,6,15],[8,9,17],[14,3,15],[17,11,18],[19,14,18]],
[[5,6,15],[8,9,17],[0,14,19],[14,4,15],[12,19,18],[10,18,17]]]
def ts : List Trace := [path0,
DiskCover.Shared.path20,
path1,
path2,
path3,
DiskCover.Shared.path18,
path4,
path5,
path6,
path7,
path8,
DiskCover.Shared.path21,
path8,
path9,
path10,
DiskCover.Shared.path0]
def db : List (List Row) := [(rowData% "w5F]&{Gd#G[7)]#x5Y#Oo8GT#]7-j#S:h#Cp8:[#g;b#,T:/l#z<f#=h;_#;_>?d#{<]#(r?5j#`>}%w#VAZ#Ms?6k#YHe#HvFY#Nl66[%~760SJI}$c90*u:W#u$TJJ|$v:P%5Y<&2hKS%&m=,8P?^%3iKT%%bGZ#MrOY#NwAY#NsOZ#M!{jTv$|{ku$?e%XZYz0#w~pd$xaXd$b#.oRX[)$sd^R$tutQ$S#7yjXQ(%oxyo#pZbo#O~#{WT{,&a]mh#bnTh#p#b#i~am,']qYV#^SqU#)W#P^uQ((XVvDYh^D>^#}`ya))Tkc3U|y2i%.ayuz0*!!o#>{ccg*/lo}]#k^g^#,u#wQql*"),
(rowData% "[7i&i8x5UFx'o8|(m1]7^)[2S:[2m3p86^@g;U7a(T:]2l3z<z5x&h;V7`(_>z/j/{<{5y&r?t&t3`>{/k/VATAb@s?u&u3jBi+W'WAy%a-uFX,gBcEY+R(~7u$[(b9i(q0SJ^+d*sA|DR5VC/IoO]EW4WCY+R(|EZ+Q(aG|AS,o6}AT,rO[EX4bGu7b8UQ#g/Z&q6X&Y&XJ_+e*VQ#f/Y&#m}vn$f^`h$lAo2]uUm}%$icd]$br{U$[0?uj~|k#%ewPz#^Wis#v1p.ug|ZZ$&a]mh#YlUb#x&[-{hj_a#']qYV#UQrOZ#Y-ux_e[#(XVvDQf_>P(p*Zap~W#)Tkc3|yz,V+Y&VTtcU#*!!yEl.kku[P&+|yz,Tkc3c/X(Rr{an#.fx]Q#mitW#NiHqam|]&"),
(rowData% "w5Y3_({Gb)U,[7Y%s$x5l'~+o8Q&:]7Z%r$S:O[2p8R&9T:u(x1`>wLi)jB$!}CR's-kB#!bEV#g&~Cv#NuFU%_3cEl,6YHb%u'vFl'[$hDY%p.zEg+z&nO[(m3_Gs*Q1qHu,a&RQ#h5q,n6w8q%UJv3q'SQ#~&b+VJw3p'w:t'VBgR#Q.d<Q?vLh)hR#wLi)VQ#i:^#iR#t@{4sO](l3!w~pd$~vnv#l:v%qva_i$#sd^R$z[[e#v*[)eqjaW#$oxyo#vpwR#GY$uy_Q-%k^g^#rUeAR%t2RX_nr#&]qYV#diW:u(x1{Qbls#)!!wLi)e|k~t&+`}s(XVvD$!mZ~&,diW:]qYV#P's-}hhl^#-hTkKa]mh#Ae'aYgk;.lo}]#ewPz#r/s3qtqq]$/pZbo#icd]$~*i%uqtRO"),
(rowData% "[7O5x5Z#n$o8=K]7V#(S:,Mp8B:g;:|#T:g$P%z<}%Y#h;9}#r?#!VAT#8s?Og$jBDR#WAY#'}C+X#kBE=bEIZ%~Ch$Y%uFU&_#cEJY%l6{$a#~7'0SJt$n#c9%4u:p$Q$TJu$o#l=|%Z#b@}%Y#c@z$[#uA(1{Lu$m#YC$5lDs$R$|Lt$l#cGV&^#q6U&_##]qYV#UQrO,S%sgcv1$XVvDQf_>:Eovru&%Tkc3|yz,L5otgW'&!!P%R#}pyc1'|yz,Tkc3e%DXw~U3)W]PJ]qYV##!Wl],*fx]Q#mitW#&}$yyYU1+jdpc#qTXj#7L]kq[',n~Su#uok{#O<y^kx'-rjgW$yZ~^$b%!ahc`3.vUzi$}ubp$[%z#yju_5"),
(rowData% "w5p$r#{GBOz<+Ih;a&)_>e#|#{<,Jr?B9`>&HVAo#.s??P#jB]#.WAS#P#}C<y#kB[#-bE:a#~Cz#/uFb#i#cE9`#YHAP#vFQ#t#W<`&*SJa&)}>h#V#a@#7yLk#?n6q$s#UJ`&*SQ#o#z#aGe$.TQ#n#{#qOEW$lDa#j#rOFX$`NU$=wA;[#aNV$>}Lj#@!oxyo#z[[e#~#r$g}RW3'Tkc3`}s(V&Q#qUVP7(!!o#S#{ccg*)`}s(Tkc3F0wgs[&*diW:XVvDP#]#ZZWW*+hTkK]qYV#*]#sxte(,lo}]#a]mh#Am#Thtx*-pZbo#ewPz#b#R#}hhv*.tutQ$icd]$z#*]}^q+/xaXd$m}vn$r#ETXjo+"),
(rowData% "w5AZ&{GU&^#[73Jx5CKo8OD]7&Y#S:W$t#p8BM_>n#l#{<Z&Mr?9~#`>o#m#VAP$v$s?:P$jBNAWA(Z#}Cu##kBK]#bEo#g#~Cf#Ll6e#^%~702SJr#}$c90,u:Q$s$TJs#|$v:Z&Ml=Y&NuAU$m#XC#;_NX$Q#~En#f#tHV&_#rOf$*mD/IsOg$)aNW$R#!}ubp$vUzi$v&{$Zh|t>#yZ~^$rjgW$U##w~ts'$uok{#n~Su#K7edxZ'%qTXj#jdpc#f#r$ot}y1(XVvDQf_>k$j$crS{3)Tkc3|yz,V#3]YTQ(*!!i$GiYy|.+|yz,Tkc3T#:idRW(,Qf_>XVvDJZ#s[Zn)-UQrO]qYV#*c$ecq[."),
(rowData% "S:BP#p8p$s#g;Ou#T:AOz<9a#h;d#h#_>z#0{<:`#r?[#.`><x#VAS#Os?]#-jB=MWAo#-}C&GkBB:bE0S#~Cc#{#uFa&*cE/T#UC%6hDf#S#nOk#@_G`&)TJa&*tA;]#pOj#?^NV$=P?a#k#_NU$>{LFW$[<e$-|LEX$jKn#z#g9q$r#kKo#{#XJ`&)%qiZQ%|{ku$~#s$g}RW3&m}vn$xaXd$p#Fw[me+'icd]$tutQ$|#)s{X{+(ewPz#pZbo#b#Q#}hhv*)a]mh#lo}]#Al#Thtx**]qYV#hTkK*[#sxte(+XVvDdiW:R#Y#aXWS*,Tkc3`}s(F/wgs[&-!!q#HRPpq*.`}s(Tkc3R&]#mogX7"),
(rowData% "w5|$m#{GGS&[7[#(x5B^#o8d#E]7i#=S:KW#p8o#&g;&W#T:LBz<6n#h;q#i$_>c#`#{<5o#r?T&e#`>b#a#}C6FkBQ#0bE|#T$~CA9l6]$/~7-8SJ~#)u:!8X<t#`#gKu#JjD.-|Eu$P$pOQ%r#}EGS&sHHT&d@S&d#YCR#/rOR%s#XJP$*g9+BkKt#I!ewPz#^Wis#t%f$_j^U9#a]mh#YlUb#;W#{iQo($]qYV#UQrO&b#mXcU)%XVvDQf_>DS#}luq(&Tkc3|yz,P#7kl]o''!!V$Jazc|,(|yz,Tkc3N0Xp[Q')Qf_>XVvDq$u$Pu|Y5,jdpc#qTXj#=T#i{ua(-n~Su#uok{#n$k#gxQs1"),
(rowData% "w5!#[7{#<x5v#o$o8Bu$]7z#;S::s#p8j$;g;`#u#T:9r#z<S$Dh;9[$VAS$9s?P%W%jBb#`#WAT$:}C7r#kBc#a#bE_$~$~C8s#uFT$IcE.}#zEj$R#QQ#k$Q#_GS$Jm6T$Il=T$Cb@~$X%zLLd$o6-r#VJw$BTQ#j$R#[<y#8|LKe$jKMz$g9y#Y$kKN{$XJv$A!Zhlv%`T]`%!#Wl],#V|Xe%~[q^%&Z%ctpe2$RbuR%zp^{$Y#Z$aXi{.%}ubp$vUzi$Q$X#PRhQ.&yZ~^$rjgW$x#$efki+'uok{#n~Su#l$h#]xvd1*]qYV#UQrOLp%uWdx4+XVvDQf_>BGcyde',Tkc3|yz,L3ZRwR'-!!u$[#_sh^0.|yz,Tkc3a$T#sr^Z/"),
(rowData% "w5U$9{GP%U%[7d#b#x5V$:o87v#]7e#c#S:Z$Y%p88w#g;Z#IT:(i#z<q$<h;U#o#_>y#c#{<n#q#jB<y#WAQ&*}Ch#y#kB;x#bEW$F~C=d$t:`$q#W<%ExLe$K}>x#b#sAy#c#|EX$ErH~$V%SQ#H`$uAX$j#qO_#{$_Nf%`#n=Q#[$`Ng%a#|Ld$LmDV$<VQ#Ga$sO^#z$!]qYV#UQrOJn%wzcn4#XVvDQf_>BI{Vdn'$Tkc3|yz,N5oSza'%!!q$b#Rk}w/&|yz,Tkc3a#@_zbn)'Qf_>XVvDk#Z$]Zlx/(UQrO]qYV#,T%sgcv1+n~Su#uok{#f%R$suem6,rjgW$yZ~^$S$!imqo,-vUzi$}ubp$t$n#Zani2"),
(rowData% "w5VJ`.{G]%i$[7]#1x5JLo8i$&]7&w#S:R#<p81T#g;}(w#T:f(i2z<R'_'h;|(v#_>t'o-{<Q'^'r?h%y$`>v&x$VA[${%s?|:|5jBb%{#WA]$z%}C[%h$kBc%z#l6~Je-~7`#f#SJaL|+c9W$W#u:e'S3TJ[%]4~>m,t*b@g>T3zLSI^*kD]%i$qO[%h$tH[%h$rO]%i$XJSI^*}LTI_*!!!cMv+VmVzw&#!Tkc3V$<kqjz,$`}s(XVvDm${#Vy^T1%diW:]qYV#Bo#gRea*&hTkKk^g^#8a4yYzs}#'lo}]#oxyo#z#g%eYUm5(pZbo#sd^R$v,a(_rbQa#)tutQ$w~pd$`*!gq~]K*xaXd${jTv$Y=Q2otYZc%+|{ku$PVhX%U#~#mXd`-,Qh~W%Tqzj%(d&_zZ{7"),
(rowData% "w57#{GMn$g;#)T:8$z<a%U#h;$*_>0#{<,,r?:!`>$4VA,(s?#.jBN,WAKe$}CBDkBM+bE,P#~CACuFp#P#cE+OYH=&vF5Al68$SJ7#u:7#TJ8$l=j%L~>11zL{%;c@7-uABj${L+w$bGV$/tHk#k$UQ#p%[$}Lp%[$VQ#q%]$!oxyo#lo}]#d#p$ilXQ1&Tkc3!6']zrZ$'!!c%MVPad3(!Tkc3:*iS^p$)`}s(XVvD<4XfnW%*diW:]qYV#*4cYb~#+hTkKk^g^#$o${duS/,lo}]#oxyo#-:RT~w$-pZbo#sd^R$7.aRro$.tutQ$w~pd$z#!mjXf+/xaXd${jTv$Q#=Rhg}'"),
(rowData% "w5a%U#{G0,[70#x5,,o8:!]7$4S:,(p8#.g;N,T:Ke$z<BDh;M+_>,P#{<ACr?p#P#`>+OVA;&s?5AjB1,WAOn$}C/+kB2+l6j%L~711SJ{%;c97-u:Bj$TJ+w$b@V$/tAk#k$^Np%[$kD0,TQ#/+tH/+UQ#0,XJp%[$aNq%]$!!!o%K{i~s4#!Tkc3:*iS^p$$`}s(XVvD<4XfnW%%diW:]qYV#*4cYb~#&hTkKk^g^#$o${duS/'lo}]#oxyo#-:RT~w$(pZbo#sd^R$7.aRro$)tutQ$w~pd$z#!mjXf+*xaXd${jTv$O=cuXt'+|{ku$PVhX%`#d${i{s/,Qh~W%Tqzj%$5ZPSU$"),
(rowData% "w5Kv${GP#[#[7#+x5,'o8$5]7:#S:*)p80&g;$'T:R%Nz<*)h;#(_>.%{<)*r?0&`>-&VA3i$s?/%jB-FWA;$}CO]#kBU$;l6B}$~77.SJ+Y%c912u:Y%ETJk%6tANj$WCc$+pO`%u$kDP#[#TQ#O]#tHO]#UQ#P#[#XJ`%u$sOa%t$!k^g^#hTkK&S&XZsX6#]qYV#diW:*1gtTt#$XVvD`}s(<7{wz`%%Tkc3!8%aVv`$&!!T%HZydx1'!Tkc3(#Pz`7(U|y2XVvD&&aP|=)Yh^D]qYV#$*VXsJ*^SqU#a]mh#Ae$gvTh.+bnTh#ewPz#GHue`r',fYhy#icd]$U%BZSrw1"),
(rowData% "w5cGR%{Gt#k([7o$4x5(e$o8g%*]7b$V&S:t#_4p8f%)g;o$k$T:U-q.z<Kq&h;n$j$_>v$Z${<U$[$r?`*o-`>d:|@VAY5|)s?a*n-bE!#cEo:p(YHu#j(l6hGf'~7-h&SJuGP,k=R%d$}>]=s>gK^@^<tAZ5})^NY5|)VJYMq&w:{.~@iK_@_<`NZ5})~En:s(rOe'p0XJe'p0sOd'q0!muff&hZST&mEm+ovjo}%#gxkT&dooq%u$w$u|hl5$c^Xr%`T]`%T#_&qvo|7%_rt`%[ix|$['V4Tkk_Q$&PVhX%|{ku$f*]1iWm_y#'{jTv$xaXd$j%V${VSh6(w~pd$tutQ$|&#{cse:)sd^R$pZbo#tB^5RVdVT&*oxyo#lo}]#x,l5Rxsxc$-XVvD`}s(!#y~T$.Tkc3!o:p(sRbks$/!!u#j(_XZW+"),
(rowData% "w5[%c#{G3Oz<C5h;]#S%_>+;{<>$r?+G`>w#@VAT#h#s?,HjB<3WA&@}Ca#,kB9FbEP#,~CIFuF4m#cEO+YH4P#vFj#'j=(4|>l#%fKg#/sAW#JVC#3]NZ#7n6]%b#UJr$c%SQ#9~#VJs$b%Z<[#T%iKf#0bGX#f#UQ#:P$rOp#9mD7OsOq#:aNY#8!w~pd$ScRY$n%4szvl4']qYV#hTkK:h%s~qP4(XVvDdiW:49_db^%)Tkc3`}s(m#)wrck)*!!_#AypYq(+`}s(Tkc3@.P{fj%,diW:XVvDHP#eo_j(-hTkK]qYV#(P#ZmxT'.lo}]#a]mh#=c#maRp)/pZbo#ewPz#W#JcX_c)")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo192
