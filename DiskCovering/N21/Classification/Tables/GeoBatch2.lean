import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
import DiskCovering.N21.Classification.PatternGuard
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo192
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "*.mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$clSRY)^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)}$!#$%&d#f#h#j#'(d#q2q2q2)*+g5e#g#,m#V-V-w@-u<")
private noncomputable def path1 := certify_kernel% (routeData% ")2mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)l$!#$%d#f#h#&'d#(d#)d#*d#+d#,d#w=w=w=-./d#f#0l#1REr#u#x#{#")
private noncomputable def path2 := certify_kernel% (routeData% "&0~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6g#pkSRY)fZ`xT$wZ`xT$!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#-a*.{#/d#")
private noncomputable def path3 := certify_kernel% (routeData% "(-eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8Z$!#d#$%d#&d#'d#(d#)d#*d#+d#R;,U;i#l#o#r#u#x#")
private noncomputable def path4 := certify_kernel% (routeData% "--rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$yVZfo3S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2")
private noncomputable def path5 := certify_kernel% (routeData% "'-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf6x#!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#")
private noncomputable def path6 := certify_kernel% (routeData% "-0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6S&!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.h#PBPBPBPBPBPBPB/x9")
private noncomputable def path7 := certify_kernel% (routeData% "%-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$|wxTf6U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#")
private noncomputable def path8 := certify_kernel% (routeData% "!0!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TiSRY)!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<e<e<")
private noncomputable def path9 := certify_kernel% (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$V#g#h#!#$d#%d#&d#'d#(d#)d#*+,d#f#-i#s+./0REr#u#x#{#")
private noncomputable def path10 := certify_kernel% (routeData% "/5aw^hx:^e}ns8~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$mX`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)p]`xT$k[`xT$|[`xT$_]`xT$f&v&!#$%&'()d#f#h#j#l#*o#T4T4+,-_1e#g#.y#V-V-ZBPB/PB0f#1d#2d#34")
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
private noncomputable def ts : List Trace := [path0,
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
private noncomputable def db : List (List Row) := [(rowData% "w5F]&{Gd#G[7)]#x5Y#Oo8GT#]7-j#S:h#Cp8:[#g;b#,T:/l#z<f#=h;_#;_>?d#{<]#(r?5j#`>}%w#VAZ#Ms?6k#YHe#HvFY#Nl66[%~760SJI}$c90*u:W#u$TJJ|$v:P%5Y<&2hKS%&m=,8P?^%3iKT%%bGZ#MrOY#NwAY#NsOZ#M!{jTv$|{ku$?e%XZYz0#w~pd$xaXd$b#.oRX[)$sd^R$tutQ$S#7yjXQ(%oxyo#pZbo#O~#{WT{,&a]mh#bnTh#p#b#i~am,']qYV#^SqU#)W#P^uQ((XVvDYh^D>^#}`ya))Tkc3U|y2i%.ayuz0*!!o#>{ccg*/lo}]#k^g^#,u#wQql*"),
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
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo192
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo208
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% ".5TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$Y[`xT$k[`xT$|[`xT$YjSRY)T&e&f&!#$%&'d#f#h#j#l#()d#*+,V-e#g#-j#V-V-mCcCcC./0cCe#g#1m#V-V-iQ#234")
private noncomputable def path1 := certify_kernel% (routeData% ",0TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6q%!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.n#V-V-V-XFXFXF/T0x#")
private noncomputable def path2 := certify_kernel% (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8~X`xT$TiSRY)|[`xT$_]`xT$p]`xT$k[`xT$aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<012e<e#g#3j#sG4")
private noncomputable def path3 := certify_kernel% (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8~X`xT$TiSRY)_]`xT$p]`xT$R^`xT$|[`xT$aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<e<012Z?e#g#3j#4")
private noncomputable def path4 := certify_kernel% (routeData% "!3!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</01i.e#g#2s+s+WI}H}H}H")
private noncomputable def path5 := certify_kernel% (routeData% "&2TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8rY`xT$V#g#h#Y[`xT$k[`xT$|[`xT$wZ`xT$!#$d#%d#&d#'d#(d#)d#*+,-W;k#n#q#t#./0}(e#g#1}#V-V-")
private noncomputable def path6 := certify_kernel% (routeData% "!4!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)Y[`xT$k[`xT$|[`xT$wZ`xT$!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<012y6e#g#3j#V-V-kJ")
private noncomputable def path7 := certify_kernel% (routeData% "-2TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$_]`xT$r%S&T&!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-j#V-V-mCcCcCcC./01vC")
private noncomputable def path8 := certify_kernel% (routeData% "'2~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$VVZfo3x#_xxTf6clSRY)f&^e}ns8mX`xT$!#$%d#f#h#&'d#(d#)d#*d#+d#R;R;R;,b8k#n#q#t#-m@.u#/d#01aJe#")
private noncomputable def path9 := certify_kernel% (routeData% "'2mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3x#|wxTf6QlSRY)T&R^`xT$^e}ns8!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,P7l#o#r#-w=.u#/d#01kGe#")
private noncomputable def path10 := certify_kernel% (routeData% "!5!#mX`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$TiSRY)Y[`xT$k[`xT$|[`xT$YjSRY)aw^hx:!#$%&'()*+,d#f#h#j#l#n#p#-s#.d#/e<e<012y6e#g#3m#V-V-kJaJaJ4")
private noncomputable def path11 := certify_kernel% (routeData% "!0!TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$aw^hx:!#$%&'()d#f#h#j#l#n#*g5+,-V-e#g#.j#V-V-mCcCcCcC/")
private noncomputable def path12 := certify_kernel% (routeData% "&0TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8g#h#Y[`xT$k[`xT$|[`xT$wZ`xT$!#$d#%d#&d#'d#(d#)d#*+`8i#l#o#r#,-.}(e#g#/{#V-V-")
private noncomputable def path13 := certify_kernel% (routeData% "'0TiSRY)TZ`xT$fZ`xT$wwdcc&dlSRY)^e}ns8~X`xT$aY`xT$rY`xT$|[`xT$_]`xT$p]`xT$_xxTf6x#!#d#$%d#&d#'d#()*q2e#g#+n#,d#-d#.d#g5g5iF/lFy#|#e8n#q#")
private noncomputable def path14 := certify_kernel% (routeData% "*0TiSRY)TZ`xT$fwdcc&k[`xT$dlSRY)^e}ns8~X`xT$aY`xT$rY`xT$|[`xT$_]`xT$p]`xT$_xxTf6}$!#$d#f#%&d#'d#()*{/e#g#+n#,d#-d#.d#g5g5iFXF/ZEz#e8n#q#")
def fs : List Pattern := [[[10,11,17],[12,13,19],[0,14,19],[14,3,15],[15,6,16],[16,9,17]],
[[0,1,14],[2,3,14],[4,5,16],[12,13,0],[7,9,17],[6,17,16]],
[[0,1,14],[2,3,14],[6,7,16],[8,9,17],[10,11,17],[14,15,16]],
[[0,1,14],[2,3,14],[6,7,16],[11,12,19],[17,9,19],[14,15,16]],
[[0,1,14],[5,6,15],[7,8,17],[8,9,17],[14,3,15],[14,15,17]],
[[0,1,14],[6,7,16],[8,9,16],[11,12,18],[14,3,20],[16,18,20]],
[[2,3,14],[3,4,15],[6,7,16],[8,9,16],[0,14,20],[15,16,20]],
[[0,1,14],[2,3,14],[4,5,15],[7,8,17],[17,10,20],[14,15,20]],
[[2,3,15],[5,6,16],[8,9,18],[12,13,0],[10,12,18],[4,16,15]],
[[0,1,14],[3,4,15],[7,8,18],[11,12,13],[9,11,18],[14,2,15]],
[[12,13,18],[0,14,20],[3,15,20],[15,6,16],[16,9,17],[17,11,18]],
[[2,3,14],[5,6,16],[7,8,16],[9,10,17],[0,14,20],[16,17,20]],
[[0,1,14],[6,7,16],[8,9,16],[10,11,17],[14,3,20],[16,17,20]],
[[0,1,14],[2,3,14],[6,7,8],[9,10,18],[11,12,18],[12,13,0]],
[[0,1,14],[2,3,14],[5,6,7],[9,10,17],[11,12,17],[12,13,0]],
[[0,1,14],[6,7,16],[8,9,16],[12,13,0],[14,3,19],[15,6,19]]]
private noncomputable def ts : List Trace := [path0,
path1,
path2,
path3,
path4,
path5,
path6,
path7,
path8,
path9,
path10,
path11,
path12,
path13,
path14,
DiskCover.Shared.path22]
private noncomputable def db : List (List Row) := [(rowData% "w5_j(gR'{Gz;iOx5$#S:$!g;a(k8T:``*g`&z<`(k8h;`(j8_>b`*f`&{<a(j8`>&!jB$$}Cz;hOkB_j(fR'bEq'b@~Ck@i6uFmj#hu#cEmj#ku#YHk@h6vFq'a@hDn&P;zE^p#WV#[N}t#X=_G^p#XV#qHn&~:RQ#}t#W=n6`j(dR'UJ_`*]f&SQ#|t#X=VJ^`*[f&w:_`*f`&iK!su*jK!ru*Q?_`*g`&|L^`*]f&}L_`*[f&ZC`j(eR'aN|t#W=!gxkT&dooq%c~'PR(TpQ~RL#X]_|%`T]`%$#t`i0%PVhX%W}ek$$!Wl],&{jTv$xaXd$~X*Rw&gqcoQQ#'w~pd$tutQ$p.!odRua#(sd^R$pZbo#QY*Qw&um`yQQ#)ewPz#lo}]#&!^Xj6+]qYV#diW:$$t`i0,XVvDU|y2c~'~Q(TpQ~RL-Tkc3!]Fx+sSnZR&.!!ZU%$mtip~1/!Tkc3]Fw+{]dUR&"),
(rowData% "w5!#[7BNx5Y$u#o8(]#]7MCS:CLp83Kg;`%w#T:CY&z<^#*h;@d#_>j#G{<k#Cr?;t#`>s#%}C:|#kBw$y$bEo#l#~C9}#uFZ&P#cEn#m#l6~#r$~7.+SJs#}$c9.1u:g#_%TJr#|$Y<q$3l=-<zLd$)aGY&Oo6Z&P#d@<u#YCv$x$`N]$T#R?)LaN[$S#}Le$*!a}RZ%[ix|$!#Wl],#RbuR%zp^{$h#s$_^rP2$}ubp$vUzi$G:]}z}&%yZ~^$rjgW$U#!ewut'&uok{#n~Su#S&b$VSSY:'qTXj#jdpc#?[#g}oZ)(mitW#fx]Q#!j#Rd}}))i}aFb^y?X#x#]i{]-,!!a%LPdSY3-|yz,Tkc3V#2ecyz'.Qf_>XVvDk$m${~RU4"),
(rowData% "w5VJ`.{G*<[7]#1x5JNo8i$(]7&w#S:R#:p81T#g;}(w#T:f(i2z<R'_'h;|(v#_>v'q-{<Q'^'r?f%y$`>v&z$VAY']$s?|:~5WA!#uFh#f#cEZ'Y$YH);vFi#g#l6~Jc-~7`#f#SJaLz+c9W$Y#u:e'Q3TJ[%]4~>o,t*b@e>V3zLSI`*uAZ'Y$_NY'Z$~EY'Z$`NZ'Y$XJSI`*}LTIa*!!!_Jt-yrqQh&#!Tkc3V$>azc|,$`}s(XVvDm$}#VmXX1%diW:]qYV#Bm#k[tW*&hTkKk^g^#8a4yYzs}#'lo}]#oxyo#z#g%eYUm5(pZbo#sd^R$x,c(g{z`a#)tutQ$w~pd$^*#wy_PK*xaXd${jTv$W@r3y[uRt%+W}ek$PVhX%!#ehs&.dooq%gxkT&q%p%PwZv;/hZST&muff&a#Lg`}k%"),
(rowData% "w5VJ`.{G8q#[7]#1x5JNo8i$&]7&w#S:R#<p81T#g;}(w#T:f(i2z<R'_'h;|(v#_>v'q-{<Q'^'r?h%y$`>v&z$VA^$P&s?z:~5jBv&=WA_$~%kB!#YH7p#vFw&@l6~Jc-~7`#f#SJaLz+c9W$W#u:e'S3TJ[%]4~>o,t*b@e>V3zLSI`*aGv&?TQ#w&@YCw&@UQ#v&?XJSI`*}LTIa*!!!mJn,uxmli&#!Tkc3V$>azc|,$`}s(XVvDm${#Vy^T1%diW:]qYV#Bo#gRea*&hTkKk^g^#8a4yYzs}#'lo}]#oxyo#z#g%eYUm5(pZbo#sd^R$x,c(g{z`a#)tutQ$w~pd$`*#_xYZK*xaXd${jTv$Y=~1sglTc%+|{ku$PVhX%h$l&aRV|;,[ix|$Tqzj%!#Z{q*/hZST&muff&a&Q#s]c}7"),
(rowData% "w5}H`+[7V$3x5g#c#o8s#[#]7<{$S:}(P-p8r#]#g;a&>T:l#X0z<X$g(h;`&=_>l#X'{<~%=r?f*o-`>|1t)VAW)i$s?Y&S)jBz%)WAf$Q*kBv$x7l6dJ})~7p$h$SJVMd'k=w#x'}>k3m$gKb5]%b@q.j&tAT%Z'^Nt1?uAk(0XCs(R8_N^/`8WJd+V5x:`'W;jKu0R(XJpCp/kKm&^+aNT?P9!!!}H`+weZUa&#!Tkc3m%P#u|qi4$`}s(XVvD_$o#emhW/%diW:]qYV#Z'].akhZa#&rUeAk^g^#s$u0akQWi#'vpwR#oxyo#W$y'wwVY?(z[[e#sd^R$l'k&}n`rC)~vnv#w~pd$d:y%ivVfh$*ScRY${jTv$b-j&crkZ[#+W}ek$PVhX%b(Y*m^zmR#,[ix|$Tqzj%v$x7}th~Z$"),
(rowData% "w5Md#{GP#3S:!#T:_&@z<$#_>Z$T${<#$r?&$`>#$VA&0s?)(jB!*WA'!}C,T#kBb$*bEn#V#~C+S#uFG&cE1GYHO4vF)h$l6Ne#SJMd#}>W$U$a@&)yLT$_$tA$/WCc$1zLd$@}EP$/aGP#e$qO~$U$WJNe#x:^&=hR#a%G}L2|$sOP%V$iR#`%H!k^g^#hTkK$v#ug^Q+%Tkc3!!#Wl],&!!_&@ybTU8'!Tkc3$#sdn%(U|y2XVvDX$V$_{b~0)diW:]qYV#$&yp]6*hTkKa]mh#%6PXTP$+lo}]#ewPz#'*aW`P#,pZbo#sd^R$W$]#Xbmc.-tutQ$w~pd$x#$PshX+.xaXd${jTv$W#Coiuu(/|{ku$PVhX%W#U$gozP."),
(rowData% "w5k]+v]#[7k#`$x5s&{%o8i&/]7j#a$S:V&Z%p8n#i$g;eZ#wd#T:vU#yh$z<cV#wY#h;|S$o8_>vj&_k&{<bV#vY#r?h&_&`>|&t$VAv,V&s?x+`.jB^$%WA[#b&kBb[$~p)b9x$Y$t:of#|S$SJtc#XV$u:|5U9X<iIf{#gKj5md$~>uo&hh&b@c0R*zLW~&g`&uAT..XCq^$Tq){Ltj$`q)p6^b+{X#WJuc#WV$hR#i})]MkKk5ld$}L}i)ya%iR#h})[M!!!k]+v]#oeXYnQ##!Tkc3_(k#T]`~A$`}s(XVvD}$R${iUj2%diW:]qYV#g$s'_^lV?&hTkKk^g^#m&q|%{scri5'lo}]#oxyo#jMgq#Tcwwn+(pZbo#sd^R$Yq'ga%}vP}qB)~vnv#w~pd$f+i#sRysN*ScRY${jTv$p6Y*s`u~[$+W}ek$PVhX%j%f&ocvl<,[ix|$_rt`%b[$~p)e_tpnI"),
(rowData% "w5Bg${G%![7$&x5#!o8#,]7)!S:%(p8%#g;U#JT:z#Kz<=(h;+=_>E0{<!p#r?CW#`>F/}C!#~C_&<uF$#YH&!vF#$l6?f$~7(%SJ:k$c9()u:P$FTJU$=Y<a#-l=>k#hK|#^#c@DX#_NCW#`NDX#lD^&9hR#k%?XJm#|#kK}#_#iR#j%@!c^Xr%`T]`%>g${T_l.#Tqzj%[ix|$!&gwd3$PVhX%W}ek$+,ytv`#%{jTv$ScRY$)&PX~I&w~pd$tutQ$Q%#]xj~0'sd^R$pZbo#G7ujpq&(oxyo#lo}]#Eb#gyhy))k^g^#hTkK$f#TnS_),Tkc3!!#Wl],-!!_&<ybTU8.!Tkc3$#sdn%/U|y2XVvD$$Xh}/"),
(rowData% "[7z7o'x5}+^Do8d5Q.]7{7n'S:z&h(p8Z,-g;)n+T:e*e(z<e%p)h;u&i*_>i)p%{<Aa(r?i5f'`>W+k4VA}:RDs?h5g'jB@NWAb#F}CK_$kBf#7uFx,MvFz6`$b9Z+_.t:h%&fKp'b.k=r$a#}>o#x0yLT#i/tAj9vDWCH7pOs8_EaG}+^Do6|+_DlDL^$bGw7mGrOr8^E]<l&V#}LS#h/kKq'c.#a]mh#lo}]#|-n>}fVbd%$]qYV#hTkKg$p3ma{i}#%XVvDdiW:_'t(ZXzlM&Tkc3`}s(]*Y%V[g{N'!!Z*HmfrYL(`}s(Tkc3w(o$]w[UG)diW:XVvDa,T/V[Ukw#*hTkK]qYV#e'iI_enYc&+lo}]#a]mh#Cs#iPVk+,pZbo#ewPz#b$w#kmiZ1.rjgW$w~pd$x,Mi]bSY#/ScRY$w~pd$z6`$guho_$"),
(rowData% "w5`$Z#{GEj%[7M(x5<Q#o8Q#;]7X#7S:;Gp8Z#$g;&CT:>8z<4f#h;]#u#_>]#[#{<3g#r?w%y#`>[#]#VA&!s?#&jB!,WA'$bES#:cEx#Hl6u#)~7+2SJj#)u:#2X<`#Q#gKc#Bb@t%|#tA$#pOs%P$}EEj%sHFk%YC!+~Es%Z$rOr%~#XJk#*g9):kKb#A!ewPz#pZbo#U%`$cdcw5#a]mh#lo}]#3Ku_[Q'$]qYV#hTkK(Q#]Vp_'%XVvDdiW:@EZbfV'&Tkc3`}s(B-qg{s%'!!o#0{ccg*(`}s(Tkc3J,_mUd&)diW:XVvDk$V%]]ye6*hTkK]qYV#$&yp]6+lo}]#a]mh#'.]zSf#-n~Su#sd^R$S#:k[vS(.~vnv#sd^R$x#HR^Ya,"),
(rowData% "w5kY)[^%{GZY#ig#x5$!S:$#g;T6R'T:U-Ze)z<i0P1h;S6Q'_>~z)uW'{<h0~0`>!#VA$!jB(#WA#!}CzX#R,kBfY#[f*bExJfN~C{X#Q,uFx8^FcE}p#W5YHy%Y<vFi;_4^Gn$P4pHS^#^LnOs`#_:m6lY)]^%eR#mY)[^%v:T-We)hKi}({V&fR#lY)]^%iKh}(zV&P?P{)rW'{LfMo_+|LgMn_+YCaY#_f*`NvV$aIaNwV$`IPFSGob#sOr`#^:!!!uc*ru#_uswXM#!Tkc3$!mZx*%diW:]qYV#$#t`i0&hTkKk^g^#}*]j)u|xx`G'lo}]#oxyo#j'}+w^aaZ#(pZbo#sd^R$hZ*uw&oY]{YQ#)~vnv#w~pd$!#Wl],*ScRY${jTv$$!Wl],+W}ek$PVhX%&#Ws}8,[ix|$_rt`%bc$Y[*a`YueL-`T]`%c^Xr%R0hX#PSfUR(.dooq%gxkT&TY#fY#ovnfc*/hZST&muff&c?z)]m^r]%"),
(rowData% "w5a&5{G$&g;B.T:?T#z<G}$h;A-_>#*{<'!r?/0`>1+VA'&s?%)jBQ#$WAY#Y$}C1'kB(7bE1%~C@OuF))cE2&YH#%vF**t:@S#SJ?T#k=N|$}>4$yL`#{$b@4'tAa#V$zLr#~#XCL6kD/V#_N=j#p6`&6WJ@S#hR#q%@}LT%KaN>k#iR#p%?!!!c&1Vknj8&hTkKk^g^#$a#}^Yo('lo}]#oxyo#h#q$wUp]1(z[[e#sd^R$)*{dZT#)~vnv#w~pd$?&yP{Q%*ScRY${jTv$+%_V[T#+W}ek$ZWb}$[$W$ykYf1,[ix|$_rt`%+=Vp`V%-`T]`%c^Xr%0S#Xmzi'.dooq%gxkT&*%mfzG/hZST&muff&(&VTV2"),
(rowData% "w5v*x0{G_+[%g;$+T:ZMw&z<HEh;#,_>g/{-{<GFr?..`>#$VA8V#s?A4jB#FWA;$}Ch)T0kBv2.bEv'c&~C`'b&uFl(T*cEr-x4YH^+]%vFm(S*l6w*y0SJv*x0}>d/|-a@6?yLP/m.tA&W#WCy2Q#zL|2Z$kDy.p+}Ek3g0_Nd@t&WJw*y0x:YMv&hR#cDQ,}L}%v0aNe@u&iR#bDR,!k^g^#hTkK8U4ooTp|#&!!]Mm&sw_Zw&'!Tkc3F;Xsk~#(U|y2XVvDo.q.}yhj{#)diW:]qYV#,0mWki#*hTkKa]mh#+i#oobV)+lo}]#ewPz#=Hm[ur&,pZbo#sd^R$`:a0aZ_sQ%-tutQ$w~pd$W-!eky[Y#.xaXd${jTv$`4t,aYQZ^$/|{ku$PVhX%p$v&yve_="),
(rowData% "w55-{G&'[7U#(x51S%o8O7]7T#7S:/Kp8J&g;7r#T:k%_#z<4f#h;8s#_>w#M{<3g#jBs$m$WAv#N}C8DkBM(bE$X#~CIAuF|$R#cE3Q#YH%(vF3-l6T%1~7$2SJU%!c9(4u:[%3TJV%!~>v#NtAw#MXCt#r$kD4#qOc#u$~E2'bGR#{$rOb#t$cG_$p%q6^$q%!oxyo#`cvm#13Piip$#a]mh#YlUb#f#|$RYwy2$]qYV#UQrO&M]Xdz&%XVvDQf_><GRPZU'&Tkc3tT`1T%5gbpu0'!!J.kuff&(tT`1Tkc3e#:PZqq)+^SqU#mitW#Lk%yt_{3,jdpc#qTXj#7JeR]S'-n~Su#uok{#G8Zh]y&.rjgW$yZ~^$`%!][XU3/xaXd$Xw[f$7'_S}i$"),
(rowData% "w55.{G%'[73R#x5z$Q#o8IB]7$W#S:M'p88Cg;|#3T:s$l$z<Ol#h;}#4VA8p#s?P#m#jBk%^#WA7q#}CJ%kB/LbET#8~CO8uF1T%cEU#'YH&(vF5.l6R#z$~72(SJb#u$c94$u:t#s$TJc#t$l=P#m#b@Ol#XC[%4kD(3_NV%!~E$1bGT%2`NU%!cG^$p%q6_$q%!Xw[f$xaXd$9(Xdqs$#yZ~^$rjgW$^%!X~|y2$uok{#n~Su#G7Zh]y&%qTXj#jdpc#7IeR]S'&mitW#^SqU#F~$gwbS1'i}aFYh^DNY#eWPu)*!!g#%cR_l)+tT`1Tkc3T%4okfp0,Qf_>XVvD<HRPZU'-UQrO]qYV#&N]Xdz&.YlUb#a]mh#f#}$RYwy2/`cvm#oxyo#14Piip$"),
(rowData% "[7_'g-x5j6q8o8a%],]7z-U&S:h3T.p8`%[,g;z%V(T:j0|0z<~'R%h;{%U(_>|(`.{<P(Q%r?~([%`>u.^BVAv%z's?w)X#jBR#`'WAa&c%}Cw%~/kBk1Z4bEy.h.~Cv%P0uFgEZ+cEx.i.l6z0zA~7m(`)SJ_*]I}>}3]*a@GT$yLU3`,tA9i$WCl2x.zLV3a,aGfEY+o6gEZ+WJ^*[Ix:TBy$UQ#t9cFR?t9cFVQ#u9bF#PVhX%zp^{$[1XDenpyT&${jTv$vUzi$j*V(aP{VW#%w~pd$rjgW$x6w#uPZs^$&sd^R$n~Su#f4v*glVa[$'oxyo#jdpc#S$S%{uSv4(k^g^#fx]Q#Mb1_V_wp#)]qYV#W]PJu'jEmWzx|%*XVvDSql8P&r&Z~r[A+Tkc3~UY'c'|#_pR|>,!!c5Z&VRSmW$-~UY'Tkc3R+g#uXnyM.Sql8XVvDm8s7_jc~`%")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo208
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo224
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% ",4TiSRY)TZ`xT$|jSRY)|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$q%^e}ns8_]`xT$p]`xT$R^`xT$!#$%d#f#h#&'()a*e#g#*j#V-V-];R;+,-w=e#g#.j#V-V-XI/0kG12d#3d#")
private noncomputable def path1 := certify_kernel% (routeData% "-1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$_xxTf6k[`xT$|[`xT$_]`xT$Y[`xT$r%S&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+,-d#f#.i#s+/0Y>")
private noncomputable def path2 := certify_kernel% (routeData% "*0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.j#V-V-cFXFXFXF/aBv#y#")
def fs : List Pattern := [[[5,6,15],[6,7,16],[8,9,16],[12,13,0],[0,14,19],[3,15,19]],
[[7,8,16],[10,11,18],[0,14,19],[14,3,15],[5,16,15],[18,13,19]],
[[0,1,14],[10,11,12],[14,3,15],[10,20,17],[7,17,16],[5,16,15]],
[[8,9,10],[12,13,19],[0,14,19],[14,3,15],[8,20,16],[5,16,15]],
[[0,1,14],[12,13,0],[14,3,15],[17,10,20],[7,20,16],[5,16,15]],
[[3,4,15],[9,10,18],[11,12,18],[12,13,0],[15,6,16],[17,18,16]],
[[0,1,14],[2,3,14],[3,4,15],[8,9,10],[10,11,17],[15,16,17]],
[[0,1,14],[2,3,14],[8,9,17],[9,10,11],[6,17,16],[14,15,16]],
[[0,1,14],[2,3,14],[4,5,15],[8,9,10],[12,19,20],[14,15,20]],
[[0,1,14],[2,3,14],[8,9,10],[12,13,19],[5,16,20],[19,14,20]],
[[0,1,14],[2,3,14],[3,4,15],[9,10,18],[11,12,13],[18,19,15]],
[[0,1,14],[2,3,14],[4,5,15],[11,12,13],[11,19,20],[14,15,20]],
[[0,1,14],[3,4,15],[8,9,17],[11,12,13],[14,3,15],[15,16,17]],
[[0,1,14],[2,3,14],[4,5,15],[12,13,0],[9,18,20],[14,15,20]],
[[0,1,14],[2,3,14],[5,6,16],[12,13,0],[11,19,20],[14,16,20]],
[[2,3,15],[3,4,15],[9,10,19],[10,11,19],[11,12,13],[20,15,19]]]
private noncomputable def ts : List Trace := [DiskCover.Shared.path22,
path0,
DiskCover.Shared.path23,
DiskCover.Shared.path24,
path1,
DiskCover.Shared.path25,
DiskCover.Shared.path24,
DiskCover.Shared.path26,
path2,
path2,
DiskCover.Shared.path4,
DiskCover.Shared.path6,
DiskCover.Shared.path4,
DiskCover.Shared.path10,
DiskCover.Shared.path9,
DiskCover.Shared.path11]
private noncomputable def db : List (List Row) := [(rowData% "[7FBx5h$X%o80R#]7EAS:z#Z#p8/Q#g;9FT:d#p#z<Q#&h;:E_>AY#{<>Cr?A1`>Z#v$VA3=s?F(jB(9WA62}C4f#kBu#P$bEa#^#~C3g#uFs%P#cE`#_#j=6@|>j$R%fKV$p%}>R$P#a@%,yL|#Y#tA#.WCz#f#zL}#Z#aGr%Oo6s%P#p6Y#W&UQ#Z#X&y:a%8kKU$q%VQ#Y#W&#PVhX%zp^{$r#y%qXec7${jTv$vUzi$72c~R~$%w~pd$rjgW$Y$*qriY-&sd^R$n~Su#|#KP[iy,'oxyo#jdpc#9AXQt`&(k^g^#fx]Q#%|#yTYx+)]qYV#W]PJ:W%eijZ2*XVvDSql847Ry]U%+Tkc3~UY'<)ZY||$,!!X$:ggpW--~UY'Tkc3N*q]mp&.Sql8XVvDc$_$oW[_2"),
(rowData% "w5]~#{w*{Gfj%Z]%[7.2x5I:o8&:]7-1S:v$Dp8%9g;fY#km#T:^P(Qg&z<`_'Uo%h;gY#jm#_>Y+R#{<e$b:r?~(n)`>Z+Q#VA%n(s?y()jBbKz^%WAep*Q'}CyZ&`R%kBcK{^%YH$$`@(w)rA`p*q-xLZp*h5iDxZ&aR%oOyZ&`R%n6b}#dx*UJwn$aS+SQ#dAz+VJvn$`S+w:VS(_f&iK^d%Rm&n={['iX&|LYp*i5jK_d%Qm&sOxZ&aR%uHej%[]%VQ#eA{+!_rt`%Qh~W%Yk#VU.exY`^a##PVhX%|{ku$=JwwSS'${jTv$xaXd$)*{dZT#%w~pd$tutQ$z$,XjtT0&sd^R$fYhy#tY)fx$Ppq]kI'oxyo#bnTh#xT&p]'sxgiTD(a]mh#^SqU#t(`9XXwXm$)]qYV#Yh^DZ$p*etjaN*XVvDU|y2u(v(TyzjQ#+Tkc3v`m+Ru)|c%mvs|`M,!!]V'k-s{Znb</Yh^D]qYV#$${[P,"),
(rowData% "w5u%U${G4g#[7&#x5$&o8(#]7#(S:02p8'$g;]#>T:f#k$z<%i$h;[#=_>.o#{<[$?r?W$e#`>-n#VAIHs?E~#jBU#.WAJG}CAY%kBV#-YH3f#vF_%Nl6v%R$~7#%SJy%|#iD_%N_G^%MUJx%}#v:X#z$hKq$NkDl$]$_Nm$[$d@}$<`Nl$]$|L1v$o=a$x#}L2w$kKp$M!!!X&?gm]e7#!Tkc3($atv@$^rf.XVvD&&_Sr<%b^y?]qYV#*4cYb~#&fx]Q#k^g^#+X%VRrQ2'jdpc#oxyo#`#{#miYt-(n~Su#sd^R$~#P#aV][-)rjgW$w~pd$d$+_ic`.*vUzi${jTv$n#W#T]eZ,+zp^{$PVhX%-;yoWV%,~[q^%Tqzj%6f%g}Uo3/hZST&mo]a&{$9qRq[0"),
(rowData% "w5T%Y#{G4D[7$%x5((o8&#]7#&S:,0p8%$g;X#8T:b#R%z<%a$h;W#7_>,P#{<t#-r?/N`>+OVAv$Is?0MbEx#;~C_$Q$uFEz#cEy#<YH!;vFD0rA_$Q$hD^$R$_G$m#qH3)RQ#2d#n6Y%T#UJk%h$SQ#1e#VJj%i$w:X#`%iKc$HvA:{$|L9z$o=y#S$}L:{$kKb$G!!!g%7cXzx3#!Tkc3*$]rmJ$^rf.XVvD$$oia/%b^y?]qYV#(2e|at#&fx]Q#k^g^#+i%g[]v3'jdpc#oxyo#[#y#kjjb-(n~Su#sd^R$j#DoXnr*)rjgW$w~pd$9#Rffn$*vUzi${jTv$h$v#{d{p1-`T]`%eifl%6l$e[k`/.dooq%iTy}%T#`#ixzq*/hZST&mo]a&D-_rt|%"),
(rowData% "[7m,o(x5|(_;o8k*R*]7r._#S:^(m4p8j*Q*g;f$q1T:^6p/z<v7e(h;g$p1_>d.y'{<Ij;r?f0r<`>e.x'VAE/s?u#x$jB5;WAF0}C:GkB6<bEy%b0~CTHy6uFgBf+cEx%c0l6h;v1~7V$|)SJc9u9_GfBg+m6gBf+UJb9t9v:m<z&hKY%q>kDlHQ6gR#mHR6d@q.m?hR#lHQ6|L{;j+o=q8V5}Lz;k+kKZ%p>#Tqzj%~[q^%o%}Aqob`i%$PVhX%zp^{$W&a+iynoU#%{jTv$vUzi$x0k,ua}QP$&w~pd$rjgW$t8P$XXSeh$'sd^R$n~Su#`5[+]yQ[a$(oxyo#jdpc#^/p5eZe}l$)k^g^#fx]Q#Q$lBP^zyk%*]qYV#b^y?P#W%wSUR2+XVvD^rf.2-agtQ$,Tkc3!N-w}P{&-!!}Kg(wVUip&.~UY'Tkc3m>{&ZZ[eQ%"),
(rowData% "[7U#U#x5u$Ao81^#]7V#V#S:P%p#p82_#g;(#T:$&z<*%h;#*_>08{<)&r?a#<`>l#o%VALZ#s?`#;jBKV$WAKY#}C9:kB7=bEY#2~C%^#uFv#x#cE6W#t:Q%m#W<%'fKV%f#VCc#h#iD>FoO~#D|EFH`GMk$pO*b%aGu$Ao6t$BjKU%g#Q?_#U&|Lw#o$sOw#o$}Lv#n$#XVvDSql8o#v#wZq_.$Tkc3~UY'F)]aY{%%!!a%3PdSY3&!Tkc3*$]rmJ'^rf.XVvD(&P[{B(b^y?]qYV#(<wQkq$)fx]Q#k^g^#-Z&TrS`7*jdpc#oxyo#5@mku|%+n~Su#sd^R$v#LuS^],,rjgW$w~pd$O%m|QS'-vUzi${jTv$^#MgflV*.zp^{$PVhX%b#Q%}gjx2"),
(rowData% "w5wt#Ql#{G{6wo#[7_+x(x5a%a,o8}4l$]7`)y.S:PLqk#p8d1o*g;o`#m{%T:vs#ww$z<eR$ec$h;W|&Xy#_>}9RV%{<dR$dc$r?`X#V~$`>|9QV%VAWW&kIs?aX#U~$bE`g#Qw$~Cck$dy%uFUc#ba#cEwi'r]%YHz6vo#vFVc#ca#l6Wx#qa#~7|#~'SJVz#pZ#c9h%Q(u:o}#nT#TJUz#qZ#v:vU#x_%Y<il%tu'hKpf$oU+uAXW&jIkDWW&kIlDuk#yP%~EfR&uT(`Nqf$nU+kKqf$nU+aNpf$oU+!!!sZ$u%Xprsf-#!Tkc3o.g%{mn~c#$^rf.XVvDm-],RYe}m#%b^y?]qYV#k<at#XixXP+&fx]Q#k^g^#W5et(Xtj}ZD'jdpc#oxyo#ry$m]&kmecQ<(n~Su#sd^R$fi#mC}yiUk*)rjgW$w~pd$^q#z(uU{rm**vUzi${jTv$v}$jU$RqP[e4-`T]`%eifl%RT#fq(k}ce^D.dooq%iTy}%qV&Un&mbXjVA/hZST&mo]a&ZMd0RRf{}&"),
(rowData% "w5w%r#{G0T#[7,%x5(,o88!]7!4S:.*p8',g;Z#:T:b#w#z<HV#h;Y#9_>t#a${<GU#r?-P#`>~#Y#VAO:s?.OjBd#W#WA8KuFMKcEa$;YH/S#vFNLl6|%i#~7+/SJX&Y#c91+u:V#~#TJEZ$tA:4WCKs#^N4U$XCa$;}E`$<Q?u%U#`N3V$|Lb%OXJb%O}Lc%P#!!!V&?aQPZ7#!Tkc32(PrXu#$^rf.XVvD84y~o|$%b^y?]qYV#(4abn~#&fx]Q#k^g^#)a$]y_x-'jdpc#oxyo#3>Z[]n%(n~Su#sd^R$l$Z#a~ah0)rjgW$w~pd$[$+{fhe-*vUzi${jTv$C7RZfc&+zp^{$PVhX%MS$ad|j-.dooq%iTy}%c#f#qo{T,/hZST&mo]a&@)eon`%"),
(rowData% "w5M}#{GIC[7%*x5)%o81,]7'/S:+#p8$+g;n#KT:8S$z<7Gh;DA_>A?{<}$h#r?+C`>B@VA8Es?,DbEL)~C7FuFg#_%cEK*YHJDvFn#R#l6V#x#~7,(SJ`#s#c90!u:-V$TJ#U$Y<Lm#l=f$a$hKk#|%uA7FkD8EbG*`&hR#)a&XJc#4kKj#}%iR#*`&!{jTv$vUzi$v#Z#y}^P-#m}vn$rjgW$-&az^^#$icd]$n~Su#7%_Pa[$%ewPz#jdpc#)-VZ|c#&a]mh#[wc[#W#~$amt[2']qYV#W]PJ.h#_Uyt)(XVvDSql8]$W$Vo`c1)Tkc3~UY'8%aVv`$*!!B#Rebk%-diW:i}aF6>q_vs%.hTkKmitW#<g%ewxl3/lo}]#qTXj#Eu#Vbkv+"),
(rowData% "w5CR${Gx#%[7'*x5+'o8-*]7'/S:)!p8!+g;S#(T:0W$z<Et#h;T#'_>=;{<P%|#r?)?`>><VA:Is?*@bER#+~C9JuFo#y$cEQ#,YH,NvFI6l6Nz#~7.(SJY#u#c9.$u:'X$TJ'Y$tA9JjD:IaGE^%sHo#ITQ#IX&n=Y$s%hR#Z$r%VQ#JW&XJa#6iR#Y$s%!{jTv$vUzi$l$}#{Xhb2#m}vn$rjgW$1$]X[m#$icd]$n~Su#3'yns}#%ewPz#jdpc#)+oqX_#&a]mh#[wc[#EQ$i}iQ-']qYV#W]PJ0z#ctht+(XVvDSql8c$h$_iW^3)Tkc3~UY'6%sz|V$*!!B+Rebk%-diW:i}aF:@TStX&.hTkKmitW#>T%R_zk1/lo}]#qTXj#?c#R[dr)"),
(rowData% "w5BA{G8F[7&%x5$(o8,!]7%*S:>V#p8)&g;<m#T:CX#z<HP#h;~#D_>,_#{<GOr?9]#`>+^#VAU#Hs?:[#jB~#W#WAV#G}C9EkBBEbE7E~Cm$h#l6C<~7!%SJD7c9#%u:F3TJC8v:?z#Y<e#`$hKE]&XC_#}#kDS$_$qOF[&~E8FtH7EsOE]&kKF[&!!!X#&g{bQ(#!Tkc3($atv@$^rf.XVvD(*ihzM%b^y?]qYV#6Z#Rc{X(&fx]Q#k^g^#)u$ey[S0'jdpc#oxyo#W#s#wQYl,(n~Su#sd^R$=0{pdd%)rjgW$w~pd$C#i^{q%*vUzi${jTv$=5Xgot%+zp^{$PVhX%I~#RTh~,,~[q^%Tqzj%*j#_|g|)-SwTp%X]_|%V$^$X_Uf1"),
(rowData% "w5s#N{G-N[7(&x5%(o8(.]7-(S:!,p8)!g;Gg#T:z#1z<?6h;==_>?B{<b#f$r?E,`>@AVAC)s?F+jB55WAD*}C'9kB66bEX&Y#~C(:l6n#S#~7(+SJi#_#c9$-u:{#(TJ|#(Y<e#Il=R$R$hKf%W#}E-NsH.M~Ez%.hR#{%-XJ6d#kKg%X#iR#z%.!X]_|%SwTp%g#{#q}}W.#yoQu%~[q^%$,cQPR#$uTnc%zp^{$'4}Vv|#%qiZQ%vUzi$),V]x]#&m}vn$himb$r$V#w]^|0'icd]$d}YP$[#)Pkdd((ewPz#`cvm#Q$t#euzi/)a]mh#[wc[#'7yrXe$*]qYV#W]PJ$3iRe}#+XVvDSql80-q[u{#,Tkc3~UY'0%{Yck#-!!_&AybTU8"),
(rowData% "w5a$d#{GBT#[7*%x5&(o8,%]7%.S::Jp8+&g;P#e#T:[#q$z<LR#h;x#4_>,a#{<KQ#r?9_#`>+`#VAS$*s?:^#jBI3WA.O}C^#-kBu#Q%bEAS#~C_#.l6d$_#~7%)SJi$U#u:+1X<Jv#gK?X$tAw#HWCKe%^NK[&}EBT#sHAS#WJh$V#x:NY%jKk#T$kKK[&aNL]&!!!R%1T^Wn1#!Tkc3.$gX`]#$^rf.XVvD(*ihzM%b^y?]qYV#0NqYyw&&fx]Q#k^g^#-V&]{py6'jdpc#oxyo#Me#Pp|p*(n~Su#sd^R$A0eYVv%)rjgW$w~pd$C#i^{q%*vUzi${jTv$j#U#Rfur++zp^{$PVhX%=b#TfWo),~[q^%Tqzj%8^%VPcs2-SwTp%X]_|%>GqSuW'"),
(rowData% "[7'T#x5p#Bo8AP#]7Q#;S:=.p819g;U#(T:=Q$z</%h;*9_>-#{<@Or?''`>.$VA#'s?((jB{$EWA$(}C<IkBc#c#bEN7~C;JuFe#NcEM8l6.n#~7X#9SJd#X$c9R#7u:Z#u#TJ[$^#Y<N4l=1T#hK=f#aGd#Mo6e#NYC^&=hR#_&>XJq%IkK>g#iR#^&=#qiZQ%vUzi$v#u#cs}`.$m}vn$rjgW$r#6wUso*%icd]$n~Su#M-y}vs&&ewPz#jdpc#r#z#RRcf.'a]mh#fx]Q#'=og`P%(]qYV#b^y?4Q#awT_')XVvD^rf.(%P[{B*Tkc3!&!Zfq3+!!}$?wTmX1,!Tkc3}#:_~{P,-^rf.XVvD44PwZm$.b^y?]qYV#8e#qbP_)"),
(rowData% "[7H<x5-m#o8<R#]7O8S:#Fp8A!g;$a#T:U$Gz<r#Hh;#`#_>9!{<-Gr?)$`>7U%VA)#s?*#jB%%WA*$}C#'kB&&bER%Y#~C$(uFi#EcEX#g#l6[#G~7*Q#SJT#y#c9(Q#u:X$$TJ^$P#l=P$!~>P#V%zL~$U%aGh#Fo6i#E~EY&-hR#Z&.XJZ#x$}LP%V%iR#Y&-#yoQu%~[q^%<X$kynv,$uTnc%zp^{$5i#gckm)%qiZQ%vUzi$CFaiUV'&m}vn$rjgW$S$:cjgc,'icd]$n~Su#t#9gkt}*(ewPz#jdpc#EGosfg')a]mh#fx]Q#?S%obcZ1*]qYV#b^y?!%c^]2+XVvD^rf.&#ur|4,Tkc3!$#Tl],-!!T%S#Zydx1.!Tkc3q$B}T^s/"),
(rowData% "w5o+{'{GQ/k([7V'a,x5n+z'o8z/R1]7U'`,S:h*]%p8t'h)g;W'(T:x%x+z<v#<h;[$Y5_>h#3{<w#;r?KI`>i#4VA+Cs?LJjBq5n*WA,D}C_,h#kB{%a'bEg1i%~CX%{.b9q5h)t:]'w(fK|:Bu:V)+X<e)T5gKj0x4WCl9_%jD`)Q,SQ#}@s(kDU(`#}Ed$S,TQ#k*e-~EQ/k(tHR/j(kKiIX4VQ#hIW4!uTnc%zp^{$b%g.ieyja##qiZQ%vUzi$h&e&Xmhn@$m}vn$rjgW$Q5q&y^_{R$%icd]$n~Su#^0[&_QmZk#&ewPz#jdpc#Q+r+ykw_c#'a]mh#fx]Q#S&n4oz^cP$(]qYV#b^y?0MqYyw&)XVvD^rf.>7yZlo%*Tkc3!B(]^Ps$+!!{5z)qUa^Z$,!Tkc3Z0w%}xmzk#-^rf.XVvDo4e2y[x^m$")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo224
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo240
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "*0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.j#V-V-cFXFXFXF/aBv#y#")
private noncomputable def path1 := certify_kernel% (routeData% "+0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$`%!#$%&'d#f#h#j#l#()d#*d#+,-{/e#g#.j#V-V-cFXFXFXFXF/~@w#")
private noncomputable def path2 := certify_kernel% (routeData% "*3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$VVZfo3}$_xxTf6_]`xT$p]`xT$!#$%&d#f#h#j#'(d#)d#*d#+,-q2e#g#.n#V-V-V-XFXFXF/T0x#0T41{#2d#oM")
private noncomputable def path3 := certify_kernel% (routeData% "(1mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8y#Z$[$!#$%&'d#f#h#j#l#()d#*d#+d#,d#-d#m@m@m@m@./0m<n#q#t#")
private noncomputable def path4 := certify_kernel% (routeData% "(1mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8y#Z$[$!#$%&'d#f#h#j#l#()d#*d#+d#,d#-d#m@m@m@m@./0m<n#q#t#")
private noncomputable def path5 := certify_kernel% (routeData% "*0~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$}$!#$%d#f#h#&'d#(d#)d#*d#]8]8+,-R;e#g#.j#V-V-cF/rCu#x#{#")
private noncomputable def path7 := certify_kernel% (routeData% "+3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$dlSRY)^e}ns8|[`xT$_]`xT$p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$TiSRY)`%!#$%&'d#f#h#j#l#()d#*+d#,d#-d#w=w=./0w=e#g#1s#V-V-}KsK2{Gv#y#")
private noncomputable def path8 := certify_kernel% (routeData% ".0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6T&e&!#$%&'()*+,d#f#h#j#l#n#p#r#t#v#-m@m@m@m@m@m@m@m@m@./")
def fs : List Pattern := [[[0,1,14],[2,3,14],[10,11,12],[12,13,19],[5,16,20],[19,14,20]],
[[0,1,14],[2,3,14],[4,5,15],[9,10,11],[12,19,20],[14,15,20]],
[[0,1,14],[2,3,14],[9,10,11],[12,13,19],[5,16,20],[19,14,20]],
[[0,1,14],[6,7,16],[10,11,12],[12,13,0],[14,3,15],[5,16,15]],
[[0,1,14],[9,10,17],[14,3,15],[7,17,16],[5,16,15],[10,18,12]],
[[0,1,14],[1,2,14],[4,5,15],[9,10,11],[12,13,19],[14,15,19]],
[[0,1,14],[1,2,14],[4,5,15],[8,9,10],[12,13,19],[14,15,19]],
[[0,1,14],[3,4,15],[5,6,15],[6,7,16],[12,13,0],[14,15,16]],
[[0,1,14],[9,10,19],[11,12,19],[12,13,0],[14,3,15],[6,17,15]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[8,10,19],[15,16,19]],
[[0,1,14],[2,3,14],[7,8,16],[9,10,16],[5,7,20],[14,15,20]],
[[0,1,14],[2,3,14],[8,9,16],[5,7,20],[7,16,20],[14,15,20]],
[[3,4,15],[4,5,15],[6,7,16],[11,12,19],[12,13,0],[15,16,19]],
[[3,4,15],[4,5,15],[7,8,17],[11,12,19],[12,13,0],[17,19,15]],
[[0,1,14],[1,2,14],[4,5,16],[6,7,17],[11,12,13],[14,16,17]]]
private noncomputable def ts : List Trace := [path0,
path1,
path1,
path2,
DiskCover.Shared.path23,
path3,
path4,
path5,
path7,
DiskCover.Shared.path27,
DiskCover.Shared.path28,
DiskCover.Shared.path28,
DiskCover.Shared.path9,
path8,
DiskCover.Shared.path29]
private noncomputable def db : List (List Row) := [(rowData% "w5|+q8{Gx5d#[77Nx5S#;o8b#L]7Cj#S:S##p8&Og;^-e#T:u$`9z<`*n2h;_-d#_>p*d*{<]Bn5r?x$h,`>q*e*VA}$t,s?y$i,jBc+W+WA|$u,}CP9q'kBb+X+YH_%w2vFf4X3l6R-U8~7Z#>SJ[.i7c9_#&u:p#c9TJ4f9jD~8p'`GP9q'aGh&x8sHk2b1TQ#Q.]Hn=z9_FhR#{9^FVQ#R.[HXJy-}#iR#z9_F!{jTv$vUzi$v?]7XWcyP&#m}vn$rjgW$j#4R{xu)$icd]$n~Su#U$?mTvs,%ewPz#jdpc#OQ#o[~|(&a]mh#[wc[#h*z7R^uok$']qYV#W]PJ}$S4]aegP$(XVvDSql8k9S>qcryP&)Tkc3~UY'w'S$_`hZA*!!w'-eQp{?+~UY'Tkc3e(m#ssTpB,Sql8XVvDm/y0mlaqX$/lo}]#qTXj#W1PDZb}zS&"),
(rowData% "w5.X${GS#)[7!*x5+!o8)0]7-)S:+&p8%)g;z#$T:?Q$z<G5h;.M_>O+{<u#v$r?==`>P#,VA)As?>>jB:EWA*BuF{$T$cE9FYHT#*vFIs#l6#W$~7.!SJ+X$c9.'u:J}#TJU#v#Y<o#Ll=M]%hKAW&XC9F}E:EbGQ$v%hR#R$w%XJa#1kKBX&iR#Q$v%!PVhX%zp^{$GP$XQox,#qiZQ%vUzi$+*g`g^#$m}vn$rjgW$5(VUXW$%icd]$n~Su#/%{WXi#&ewPz#`cvm#j$~#}eic2'a]mh#[wc[#;b#gQqj)(]qYV#W]PJFQ%{XWi1)XVvDSql843kiqr$*Tkc3~UY'6%sz|V$+!!B%Rebk%.diW:i}aFc$y$udWo4/hTkKmitW#,{#yZRr+"),
(rowData% "w54V${Gp#L[7!*x5+!o8)0]7-)S:)&p8%)g;IBT:GQ$z<l#U#h;JA_>G+{<m#Y%r?99`>H,VA)?s?::jB<KWA*@uFy$o#cE;LYHBBvF9Fl6)U$~7.!SJ%V$c9.'u:P#}#TJ[#v#WC;L|E<KaG`$d$sHP#l#TQ#a#R&n=!a&hR#!`&VQ#`#Q&XJa#/iR#!a&!PVhX%zp^{$^#R%}Vqo2#qiZQ%vUzi$+*g`g^#$m}vn$rjgW$5(VUXW$%icd]$n~Su#-%kTh_#&ewPz#`cvm#p#`#Tbi{,'a]mh#[wc[#Cv#VsZ{+(]qYV#W]PJFd%XTli3)XVvDSql80/ZitU$*Tkc3~UY'2'{fQy#+!!D-XQou%.diW:i}aF_$k$RskR3/hTkKmitW#*g#cv`h)"),
(rowData% "w5l+e.{Gf%U%[7j%Z/x5b>R#o8b'm-]7z'x.S:p7;p8c'l-g;b2P%T:_([=z<x/U1h;c2~$_>[+d0{<{:b'r?k#z-`>X,a)VAT'r4s?m7m>jB}1h1WAS's4}CRIa,kB|1i1uF$!YHg%V%vF`-k0l6],bH~7g+1SJr5sH}>KT)a@W9p2yLT:m+jDQI`,`GRIa,aGr=z:o6s={:WJs5rHx:c1w=jKUE{,o=Q-i6}LS:l+kKVEz,!{jTv$vUzi$S/_+giaQt##m}vn$xaXd$|A]0ofQax%$icd]$tutQ$^-[#gWWo[#%ewPz#pZbo#^2W.aR~T[$&a]mh#lo}]#S,[:sf[Wz$']qYV#hTkKi$U4whatP$(XVvDdiW:o1v5iVTQu$)Tkc3`}s(s-j&qe[wb#*!!q<y+RVRV~$+`}s(Tkc3y,Z%gz}gZ#,diW:XVvDT9y;m}qrt%.fx]Q#a]mh#$!Wl],/lo}]#qTXj#x)q3wZ[sU$"),
(rowData% "w5q%Y${G4g#[7(#x5&(o8*%]7#*S:24p8)&g;_#>T:f#k$z<%o$h;^#=_>.o#{<^$?r?U$e#`>-n#VAKHs??|#jB^#'WALG}CCn$kBT#AYH3f#vFc%P#l6t%T$~7%'SJy%|#VC,HiDn$o#]Ne$f$UJx%}#v:V#|$hKs$P#c@u$:_Nd$g${L1~$n=c$~#|L2P%jKr$OmDc%P#cGb%O!!!T&CZer~6#!Tkc3,&m|aU#$^rf.XVvD(&P[{B%b^y?]qYV#*8ZS{d$&fx]Q#k^g^#)X%VaTQ2'jdpc#oxyo#b#R$]jkf.(n~Su#sd^R$Q$P#mRYf-)rjgW$w~pd$b$+Z]XU.*vUzi${jTv$j#U#Rfur++zp^{$PVhX%3M_}eX',~[q^%Tqzj%2`%ygS}2/hZST&mo]a&P%7TrXi0"),
(rowData% "w5^+R({Gp)U-[7S(*x5Jv'o8^'[$]7o%S'S:v(b&p8c+d%g;c$f.T:w(c&z<]%U&h;c(g#_>&/{<aAX.r?65`>%0VAD)s?56jBP#@WAC*uFd7m8cEO?YHb&s%vFS%x#l6e*+~7;m%SJx)b%P8P%_#c9S&q'TJT#~(Y<t*P-l=lDQ*hKcM|$XCO?}EP#@bGi:r6tHT.c)UQ#lFa/XJu(c,kKbM}$VQ#mF`/!icd]$n~Su#~2S'_xtxx##ewPz#jdpc#Y'n']UpXG$a]mh#fx]Q#n#`)ikPcF%]qYV#b^y?k$v)crQxI&XVvD^rf.Z+S*srh^^#'Tkc3!o+n${{skS#(!!eAy-]dyfh%)!Tkc32'aeXY#*^rf.XVvD0.q[u{#+b^y?]qYV#.HqRYX&.z[[e#uok{#d8}7uuq{^%/~vnv#yZ~^$f)y#qVl]G"),
(rowData% "w5^+R({Gp)U-[7S(*x5Jv'o8['[$]7o%S'S:v(b&p8a+d%g;c$f.T:w(c&z<]%U&h;c(g#_>&/{<aAX.r?65`>%0VAN$s?56bEDJ~CM#uFf7m8cECIYHb&s%vFQ%x#l6e*+~7;m%SJx)b%P8P%_#c9S&q'TJT#~(Y<t*P-l=lDQ*hKcM|$uAM#kDN$bGi:r6tHT.c)UQ#lFa/XJu(c,kKbM}$VQ#mF`/!icd]$n~Su#~2S'_xtxx##ewPz#jdpc#Y'n']UpXG$a]mh#fx]Q#l#`)XRYcF%]qYV#b^y?i$v)]qSsI&XVvD^rf.Z+S*srh^^#'Tkc3!o+n${{skS#(!!eAy-]dyfh%)!Tkc32'aeXY#*^rf.XVvD:8gigc%-vpwR#qTXj#+H]WrU&.z[[e#uok{#Y8s7Pjie]%/~vnv#yZ~^$d)y#myaRG"),
(rowData% "[7f/y,x5x;d)o8h)a+]7[+`3S:j5h*p8i)`+g;^#AT:Hd#z<[#|#h;]$O_>*l#{<g#(r?T*W0`>u:_$VAc$v*s?}<i3jBg)^)WAb$w*}C}-z$kBf)_)bEX/}%~C|-{$uFX(a9cEW/|%l6q5z1~7s8g(SJdLe+u:s4}+X<Mq#gKt3n-l=+w#~>S:W$hK_:2P?Ig#c@QE`%{L{Ey#bGW(`9p6X(a9XJeLd+kKh(_-}LzEx##w~pd$rjgW$`Ie%skja`&$sd^R$n~Su#t2~){ixwQ$%oxyo#jdpc#Q.x3VVysa$&a]mh#fx]Q#7U$kvbj,']qYV#b^y?P#|$]f^R1(XVvD^rf.o#f#]taq,)Tkc3~UY'yBx-VT}aw%*!!a?q*PUss]%+~UY'Tkc3T'i#XP[g<,Sql8XVvDg&c&Vapy@-W]PJ]qYV#Z#y(Rk^UE.[wc[#a]mh#~(c5Pnzi[$"),
(rowData% "w59J[7#Nx5[$Do8%D]7CAS:^$/p8&Cg;%&T:17z<%!h;&%_>#'{<&!r?GG`>m%`$VA-Ks?HHjBg#n#WA.L}C2-kB&6bE@%~C/8uFNZ$cE;.l6(~$~7F-SJK]%VCj#Z#iD#+RQ#m#O|E%)`Gq#GSQ#l#P#aGn$b#o6o$c#WJL[%x:o$FjKj%g$R?j%g$kKk%f$!PVhX%|{ku$9JySa}&#{jTv$vUzi$^$q#{pac0$w~pd$rjgW$G$gZqV&%sd^R$n~Su#Y$Q#P|fa.&ewPz#bnTh#53uPZy$'a]mh#^SqU#!%gwd3(]qYV#Yh^D$'uUj@)XVvDSql8u$W%RqtX7*Tkc3~UY'<%klhr$+!!s#CXl|{*,~UY'Tkc36*Zj|`$-Sql8XVvD24{^rm$.W]PJ]qYV#4g$cVTo."),
(rowData% "w5Z#d#{G,F[72-x5&6o8>%]7/8S:R#m$p8;.g;6DT:;P#z<,Nh;K&_>)<{<7-r?1T#`>S#Y#VA~#%s?2S#bE[#/~CV$t%uFCAcE]#0YH+EvFDBl6^#P#~7#+SJa#Ec9#)u:c#=TJ`#Fv:x#~$Y<8GhKc#w%m=.AP?]#@iKh#$vAP$&lDU$u%UQ#(x%kK(x%VQ#'y%!!!e#?]fQb)#~UY'Tkc36*Zj|`$$Sql8XVvD04cUag$%W]PJ]qYV#8y$}o{o0&fx]Q#k^g^#'s#gYzt*'jdpc#oxyo#AR#wUy_((n~Su#sd^R$?0_swm%)rjgW$w~pd$d#'_W_])*vUzi${jTv$n#W#T]eZ,-`T]`%eifl%JS&P[Uy6.dooq%iTy}%:3iZoR%/hZST&mo]a&:%}aoi$"),
(rowData% "w5y%r#{G,J[7*#x5&(o82!]7!.S:*(p8%*g;L4T:Q#_#z<1]$h;K3VA-@s?p%W#jB92WA&A}C7#kB03bEU#-~Cc#W#uFCCcEV#.YH+IvFDDl6|%m#~7)+SJV&b#c9-)u:Jd#TJ=m#b@:^#tA*$zLA]#XC,$kDKZ#{LB[#n=2[$d@X%g$hR#h%+XJh%+iR#i%,!!!T&IZer~6#!Tkc3.&sin`#$^rf.XVvD2.agtQ$%b^y?]qYV#&0qegh#&fx]Q#k^g^#'q#R_qj*'jdpc#oxyo#[#y#kjjb-*ScRY$Xw[f$|%9qi{U6+W}ek$]cow$51TgTv$,[ix|$a}RZ%)5oqia$-`T]`%eifl%.d#g[``).dooq%iTy}%47Ry]U%/hZST&mo]a&:'uWyn$"),
(rowData% "w5Zg*fl%{GV3}a#[7s0n'x5T+X.o8X?4]73}:S:a0}*p8Q)e/g;ep#Z?T:^z#gw$z<~3oq%h;dp#Y?VAWDVS$s?~S)QV%jBpY#gIWAa*to#}C[P$q=kBqa#p[$bEbw#p6~C]P$p=uFUZ#pX#cEcw#q6YHU3|a#vFVZ#qX#l6^p*_`%~7`0^5SJo~*~z$c9U8v/u:}k#dQ%TJvT#]`%tAw;`4WC~(Zc#zLv4xOm=P4nq%c@uw'_Z%gR#tZ(a8d@Z[#[&|Lw4yOhR#Qo#lKXJvy)[5iR#wy)]5!!!ax*hZ$PtYggO#!Tkc3w9i(eY~bo$$^rf.XVvDu>a;]QrkQ&%b^y?]qYV#_)c8yW[~f$&fx]Q#k^g^#x+qf%ekwlj3'jdpc#oxyo#dS$eS%mXoYr4*ScRY$Xw[f$Ww)zR#oxkpyI+W}ek$]cow$`Q#^GaXP]m(,[ix|$a}RZ%j?~n#gQpl|*-`T]`%eifl%y)bR#Vl{eb'.dooq%iTy}%]>~CketVx&/hZST&mo]a&PI[*g~fWZ&"),
(rowData% "[7T#$x5ET#o8N@]7S##S:7T$p8M?g;=FT:G5z<A4h;AG_>Q#&{</j#r?-'`>(7VA+#s?<KjB''WA,$}C#%kB((bEk$E~C$&uFu#!cE@Bt:_#n#W<D4fKQ$]#X<<1k=P#X#gKj#G~>L4b@/R#zL=d#}EY%&aGOS#TQ#Z&P#bGET#p6FS#kKm%5}L>e#VQ#Y&O#yoQu%~[q^%0V#cqXo'$uTnc%zp^{$'>_eu|$%qiZQ%vUzi$d#e#c^~t+&m}vn$rjgW$d#2cyXV)'icd]$n~Su#b#5idQQ)(ewPz#jdpc#`#f#wkzn+)a]mh#fx]Q#'=og`P%*]qYV#b^y?2MgVwx&+XVvD^rf.&%_Sr<,Tkc3!&$aog.-!!m$Aubdc/.!Tkc3e$B]Q`h."),
(rowData% "[7>+x5)>o8B*]7=,S:(_$p8A)g;1V#T:G!z<;Hh;O5_>=T#{<S#j#r?n##`>>S#VA;1s?2AjBG3WA_#S#}C7AkBH4bEP#S#~C8BuFi#+cE{#>t:B^$W<J!fKj#_$X<8Ak=o#DgKU$#b@_#DtACe#^N;W$}Ez$8aG`#3TQ#]&%bG)>p6*=aN<X$VQ#[&&kKq%[$#}ZeW&SwTp%64iUcu$$yoQu%~[q^%&4sjkz#%uTnc%zp^{$;V$aYzn,&qiZQ%vUzi$W#V#wVwx)'m}vn$rjgW$j#4R{xu)(icd]$n~Su#p#7VpUg*)ewPz#jdpc#Q#U#ZZVe)*a]mh#fx]Q#+Q#mTbV'+]qYV#b^y?8f#qvkh),XVvD^rf.2/yssZ$-Tkc3!g#3VR{j).!!e%4]lmn3"),
(rowData% "w5m=~-{G.4[7g*t#x5w%X'o8](-]7V#u(S:w);p8l&a,g;X(u(T:v)<z<NR'h;Q';_>h)k,{<^*x'r?|$u#`>[&j%VA;@s?r7d8jB?,WA<?}C;'kB@+bE-3~C<(l6dAw(~7x%Y'SJ_El#P8r',c9n#S,TJc)y+Y<U#Y(l=a)HzLY(c'P?u-~(c@q:o6_NfFn/~E.4tH-3XJpL[*}LZ(b'aNgFo/!!!y=l-kReWU%#!Tkc3_.c%yzeYb#$^rf.XVvDc)i(RUnqQ#%b^y?]qYV#Z%u+]mZvS#&fx]Q#a]mh#n#a)ikPcF'jdpc#ewPz#S&g&y^k[?(n~Su#icd]$v1q&}ygxr#)rjgW$m}vn$Y)t#kXY~E*vUzi$qiZQ%^8t7yiax]%+zp^{$uTnc%%5T_WT$,~[q^%yoQu%&1qRWr#-SwTp%}ZeW&0-cWUz#")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo240
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo256
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "#1mX`xT$#34~X`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6aY`xT$!#$%&'()*+,-./g5e#g#i#k#m#o#q#s#0v#w=w=w=w=w=w=w=w=")
private noncomputable def path1 := certify_kernel% (routeData% "%1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6EU#V#!#d#$%d#&d#'d#(d#)d#*d#+d#,d#-d#./0TBj#m#p#s#v#y#|#")
private noncomputable def path2 := certify_kernel% (routeData% "!4!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)p]`xT$R^`xT$^e}ns8_]`xT$!#$%&'()*d#f#h#j#l#+o#T4,-.i.e#g#/s+s+v@m@m@m@012d#f#3i#s+")
private noncomputable def path4 := certify_kernel% (routeData% "+4mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6~$`%a%!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.d#/d#0h#kGkGkGkGkGkG123w@t#")
private noncomputable def path5 := certify_kernel% (routeData% "/5aw^hx:^e}ns8~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$dlSRY)mX`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)_]`xT$p]`xT$R^`xT$_kSRY)f&v&!#$%&'()d#f#h#j#l#*o#T4T4+,-_1e#g#.y#V-V-ZBPBPB/01d#f#2l#s+34")
private noncomputable def path6 := certify_kernel% (routeData% "-5TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$WVZfo3Y[`xT$k[`xT$|[`xT$YjSRY)r%S&T&!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-s+s+s+PBPB./0uDe#g#1m#V-V-234qM")
private noncomputable def path7 := certify_kernel% (routeData% "!5!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)p]`xT$R^`xT$^e}ns8pkSRY)aw^hx:!#$%&'()*d#f#h#j#l#+o#T4,-.i.e#g#/s+s+v@m@m@m@012d#f#3l#s+4")
private noncomputable def path8 := certify_kernel% (routeData% ",5mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$uUZfo3TZ`xT$fZ`xT$wZ`xT$TiSRY)a%q%r%_]`xT$R^`xT$^e}ns8p]`xT$!#$%&'(d#f#h#j#l#n#)g5g5g5*+,q2e#g#-m#V-V-mCcC./0123PBe#4h#a*")
private noncomputable def path9 := certify_kernel% (routeData% "+4mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6~$`%a%!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.d#/d#0h#kGkGkGkGkGkG123w@t#_B")
private noncomputable def path10 := certify_kernel% (routeData% "*)~X`xT$aY`xT$rY`xT$kjSRY)RlSRY)_xxTf6}$!#$%d#f#h#&'d#{/{/{/([-")
private noncomputable def path11 := certify_kernel% (routeData% "&)TiSRY)kjSRY)k[`xT$|[`xT$_]`xT$|wxTf6g#!#$d#%d#&d#'d#(a1h#k#n#")
def fs : List Pattern := [[[4,5,16],[5,6,16],[8,9,18],[11,12,13],[13,0,20],[20,16,18]],
[[3,4,15],[4,5,16],[8,9,18],[9,10,18],[12,13,0],[15,16,18]],
[[0,1,14],[2,3,14],[4,5,15],[11,12,19],[12,13,0],[14,15,19]],
[[0,1,14],[12,13,18],[14,3,15],[15,6,16],[10,18,20],[8,20,16]],
[[0,1,14],[2,3,14],[5,6,16],[11,13,20],[4,16,15],[20,14,15]],
[[0,1,14],[1,2,14],[3,4,15],[7,8,17],[12,13,0],[14,15,17]],
[[0,1,14],[9,10,17],[11,12,17],[14,3,15],[15,6,19],[16,9,19]],
[[8,9,16],[9,10,17],[11,12,17],[0,14,19],[3,15,19],[15,6,16]],
[[0,1,14],[8,9,16],[11,12,18],[14,3,15],[15,6,16],[0,20,18]],
[[0,1,14],[5,6,15],[7,8,17],[14,3,15],[17,10,20],[18,13,20]],
[[0,1,14],[5,6,15],[6,7,16],[11,12,17],[14,3,15],[16,9,17]],
[[0,1,14],[5,6,15],[10,11,18],[14,3,15],[18,13,19],[14,15,19]],
[[0,1,14],[1,2,14],[5,6,16],[7,8,17],[12,13,0],[14,16,17]],
[[0,1,14],[2,3,14],[4,5,16],[6,7,16],[8,9,18],[10,11,18],[12,13,0]],
[[0,1,14],[2,3,14],[4,5,16],[6,7,16],[8,9,18],[11,13,19],[10,19,18]]]
private noncomputable def ts : List Trace := [path0,
path1,
DiskCover.Shared.path30,
path2,
DiskCover.Shared.path7,
path4,
path5,
path5,
path6,
path7,
DiskCover.Shared.path31,
path8,
path9,
path10,
path11]
private noncomputable def db : List (List Row) := [(rowData% "w5>E{Gy#&[7$'x5o$Lo8(']7#(S:.%p8'(g;Lu#T:-&z<*R#h;7._>%P#{<I$r?!a#`>n#IVAz#Js?!`#jBK#WA%M}C[#(kBBW$bEKW#~C]#'W<5Q$j=>/xL)a$k=&E}>s#'yLv#LtAP$&WC,Z$pOY$^$}ELX#sHKW#tHMT#p6[%'hR#Z&MiR#Y&N}LP$[%sOZ$_$!Tkc3!g$Acmlr.#!!q$FRk}w/$!Tkc3&!Zfq3%^rf.XVvD($e}{9&b^y?]qYV#@y#PQoh+'fx]Q#a]mh#/_#}ewe((jdpc#ewPz#MR#mUdw()n~Su#icd]$n#8RZw^**rjgW$m}vn$z#7m`mi++vUzi$qiZQ%OOutmv(,zp^{$uTnc%;Q$ZTU[,-~[q^%yoQu%2^#uZth("),
(rowData% "[7z%v%x5q*5o8/U#]7{%w%S:mb'Wb$p80V#g;_[$[4T:XLP]#z<]g#p/h;o4e}#_>qr#p%{<`X#at#r?Vi#yI`>pr#q%VAt'in$s?Ui#xIjBlS#Pd#WA|a#bA}C|GV9kBh^#YQ#bEp({)~Cvj&pt&uFp*6cEq(z)t:t^(XU#W<d`#`w#fKZn)XCX<h_#X.k=z/nf#yLem#gY#tAsg#U}#WC{M{7pOne$Zg#XCZd#pIkDub'k]&qO~u(xc%bGq*5p6p*6kKYn)WC}Ldm#fY#sOo[+o{##XVvD^rf.u&[&XWo|@$Tkc3!m%q$]hk|*%!!{b'Qa$q~kgp=&!Tkc3gW%sIcet^[2'^rf.XVvD{y#so#gsuTY.(b^y?]qYV#a;op#eUt`l*)fx]Q#a]mh#j+kMmwqxp&*jdpc#ewPz#zn#ot#onRkr-+n~Su#icd]$je$mCoR_ka.,rjgW$m}vn$fU$S:ooTPk,-vUzi$qiZQ%hq&tl&P[p|xA.zp^{$uTnc%~#f)TPudG"),
(rowData% "w5#![7s'o$x5v#o-o8X&_(]7h(g$S:-X'p8d&9g;h*Z.T:d/v(z<h%R$h;t&h&_>Y#_#{<x5~9r?b#6`>Z#^#VAW#/s?c#5jBCAWAX#0}C'7kBDBbEiB[.~C(8uFs0x#cER(g)l6|)r%~7FU'SJX)y*c9.t'u:q/o#TJ|/V&Y<_/p)l=c9}7hKpF[0}EjHu&aGz&Q(TQ#gM]#bGv+{)p6w+z)XJu(~.kKqF]0VQ#fM[#!X]_|%`T]`%#!Wl],#yoQu%~[q^%{%_0}Utsj#$uTnc%zp^{$`$u*XR}|M%qiZQ%vUzi$p&o&_ya{A&m}vn$rjgW$|7c'ac]bb$'icd]$n~Su#^*f$qlh|K(ewPz#jdpc#S7p8Zwl|[%)a]mh#fx]Q#)I{YS]&*]qYV#b^y?,CcRop%+XVvD^rf.63Vftv$,Tkc3!>,aZyU$-!!oBt-{{irn%.!Tkc3u6m'whVm_$"),
(rowData% "w5e%x#{GP$R#[7*%x5&*o8.']7#0S:Ds#p8-(g;8(T:5k#z<24h;7'_>ER#{<13r?)V#`>Y%U#VA`#6s?*U#jBC2WA!p#}CAd#kBD1bE#!~C&%cE$!l6h%q#~7'+SJo%f#qH~#Q#oOP$R#UJn%g#v:/^%hK}%w#iK|%v#P?P&&{L#s#lD>i#rO~#Q#hR#c#7wAa#]#iR#b#8}L$r#!!!e'G]rY{=#!Tkc3.&sin`#$U|y2XVvD,*a[x_#%Yh^D]qYV#8y#yqqi+&hTkKk^g^#$q#m{wb*'lo}]#oxyo#'.Pjgd#(pZbo#sd^R$U#@TyUe()tutQ$w~pd$b%!aeft2*xaXd${jTv$W#A}wWs(+|{ku$PVhX%C`#}iYl),Qh~W%Tqzj%$t#s}fv*-`T]`%X]_|%$%yp]6.dooq%]wq_&$!mZ~&"),
(rowData% "w5g$y6{Gh3P/[7$(x5)!o8%,]7)'S:'$p8#'g;|4AT:t*U7z<d-_#h;@|>_>j(r%{<s)f%r?p*f*`>]2=VAn$r+s?q*g*jBR%U-WAo$s+}Cm+`+kBQ%V-bEqF_9~Cl+a+l6^$x6~7(!SJX$y6c9(%u:{*T7TJQ+~6l=q%X$~>p+a&zLP(h(}EpF^9sHi3~.gR#X5_F[<_4o?|L~'i(jK^.WFiR#W5^FXJy((kK_.XF!PVhX%zp^{$Q1yC_`^QS&#qiZQ%vUzi$'(oszJ$m}vn$rjgW$-&az^^#%icd]$n~Su#)%PX~I&ewPz#`cvm#r=v7e]mVy%'a]mh#[wc[#t,n=Vvyu[%(]qYV#W]PJX#Y)_YrzF)XVvDSql8k)S+ZYuo^#*Tkc3~UY'R([#m]rQ@+!!q'b#R]x[?,~UY'Tkc3k(u#ynhqC-Sql8XVvDT=oBwesUo&"),
(rowData% "w5$![7nR$sl%x5bU$]8o8`V#Z[#]7S[#U@S:jc$Xj#p8|x#vv$g;j^#m&T:_'Qb#z<b|#j#h;ef#[V$_>Qm#jR#{<c|#k#r?P@`R%`>Rm#kR#VAsDlMs?Ti#R1jB]#p&WAke(sg$}Cu/d/kB[#q&bE}BS*~Ct/e/uFcW#eX#cE|BT*l6}Mpo#~7{Dx)SJxq#kw#P8wi$rt$c9_P%mk#TJUj'VY#v:]^$U*Y<x)oQ$hKbU$hx#c@SX$_r$uA^Y)Uj#_Ncb+WX#bGbW#dX#p6cW#eX#XJP])pQ%kKcU$ix#aNbb+XX#!uTnc%W}ek$$!Wl],#qiZQ%vUzi$QX&PT&Rr{m]>$m}vn$rjgW$db$T=oSYlx-%icd]$n~Su#h]&n]#g]rnk7&ewPz#jdpc#[X#d]#chQ|b*'a]mh#fx]Q#|7vW$w`Zrs,(]qYV#b^y?a1~P#s{~^Y')XVvD^rf.R]$t~#Pzmil0*Tkc3!w]$j>}QXfq-+!!wf(Rc$eSuy[C,!Tkc3i.r*VhunB-^rf.XVvDX5a'Plpuj#.b^y?]qYV#e6ia#i^^a{("),
(rowData% "w5q%({G+D[7*$x5!*o8,!]7),S:3}#p8+!g;..T:Q#X#z<&2h;--_>K2{<%1r?%&`>p$r#VA%$s?&%jB''WA&#}C-'kBLb$bE'+~C0$uF$)cE((YH,CvF8<l6p%/~7!-SJq%<VC<,iD#&]N9/|E!&`G93^N:0VJp%;w:e#U%iK]$q%jK[$p%Q?m%c#UQ#`#_$ZC`#_$VQ#a#^$!muff&hZST&g%J]fgo3#gxkT&dooq%*,aoT`#$c^Xr%`T]`%$,qunS#%_rt`%[ix|$=}#P~rS,&PVhX%|{ku$Ee#_rQS*'{jTv$xaXd$)&Rs]M(w~pd$tutQ$O!_[g|&)sd^R$pZbo#t$n#PQd~1*oxyo#lo}]#!#}w^)+k^g^#hTkK#){jZF,]qYV#Yh^D@h$uhqx.-XVvDU|y2*)qPyY#.Tkc3!*#]rmJ/!!B)Rebk%"),
(rowData% "w5{%4{G)>[7$!x5!$o8$!]7#!S:;X$p8#!g;.0T:S#V#z<&4h;-/_>U#2{<%3r?-2`>^$v#VA5$s?.1jB+3WA,1}C/'kBH|#bE)+~C2$uF$)cE*(YH*=vFBDrA,0UCb#}#xLX#[$VCF4iD#&]NC7|E!&`GC;^ND8o6z%5TQ#{%6x:o#^%jK]$s%UQ#z%5kK[$r%R?e%g#}LW#]$!muff&hZST&s%P#c[[W5#gxkT&dooq%$$Xh}/%_rt`%[ix|$=X$iy{U-&PVhX%|{ku$Ge#ZnyV*'{jTv$xaXd$)&Rs]M(w~pd$tutQ$Y##mZW}')sd^R$pZbo#j$f#gRql0*oxyo#lo}]#)/Roer#+k^g^#hTkK!CPzxm%,]qYV#Yh^D:S$RV{m,-XVvDU|y2*)qPyY#.Tkc3!,#y|fS#/!!J(kuff&"),
(rowData% "w5HP${G/&[7,2x5+4o8.2]75!S:^$w#p8-1g;%6T:U#5z</0h;&5_>U#U#{<0/r?-$`>/~#VA)-s?.#jB!)WA*!}C+EkBq%'bEBC~C,FuF,'cE$*YH0%vF).l6b#|#~7,1SJX#_$sA!.VCp%0yLq%;|EC<`G#'pOF5VJW#^$w:e%b#iK[$q%jK]$p%Q?e#V%|Lp%<q6F5sOE6!c^Xr%`T]`%:T$RV{m,#Tqzj%Qh~W%!DPzxm%$PVhX%|{ku$)2ar_z#%{jTv$xaXd$j$g#gRql0&w~pd$tutQ$Y#!sS|P('sd^R$pZbo#+'ioi[#(oxyo#lo}]#Gd#ZnyV*)a]mh#^SqU#;|#kS{R,*]qYV#Yh^D&/gpaj#+XVvDU|y2*)qPyY#,Tkc3!g%KT]qt3-!!L$qbsp&.!Tkc3.$gX`]#/U|y2XVvD(*k`TQ#"),
(rowData% "w5k%U${Gw%P$[7.'x5*.o82)]7#6S:Dc#p81*g;>,T:;c#z<,Nh;=+_>9L{<;/r?W%s$`>[%t$VA;0s?9KjB=,WA,K}C;d#kB>+bE+%~C>h#uF')cE,&YH*-vF(*l6r%y#~7+/SJ}%j#k=2?}>u%y#gKU&Y#b@q%v#tA2>^NQ&Z#VJ|%k#w:)t$iKV&Z#`NR&Y#lD#}$hR#~%r#uH~%r#iR#P&s#!!!c)'V]i}G#!Tkc36(]zrZ$$U|y2XVvD0.q[u{#%Yh^D]qYV#4k#ilp})&hTkKk^g^#$m#X}||)'lo}]#oxyo#3DVuWU&(pZbo#sd^R$S#>{olU()tutQ$w~pd$d(#o^QtA*xaXd${jTv$S#={olU(+|{ku$PVhX%3AZ|[|%,Qh~W%Tqzj%$n#ZS{W*-`T]`%c^Xr%4l#TZlW*.dooq%gxkT&&%aP|=/hZST&muff&0%yU{j#"),
(rowData% "w5q%W${G.L[7,%x5(,o8.']7#2S:<R#p8-(g;H0T:Eo#z<0]#h;G/_>Q$a${<M9r?;N`>z$MVA;Bs?1[#jBh#Q#WA<A}C/$kB#Y#bE+/~C0#uF!+cE,!YH-KvF_&#l6v%}#~7)-SJP&p#k=@C}>V%s#gKt%O~>w#U%b@L0zLr$w$}E!0aG^&._N_&;WJ~%q#x:,p$jKu%P#}Ls$v$ZCk#]$aN^&<!!!}%[#woz_6#!Tkc32(PrXu#$U|y2XVvD,,yhwh#%Yh^D]qYV#0X#Pge~'&hTkKk^g^#$}#}Rso+'lo}]#oxyo#9NXgab'(pZbo#sd^R$~$w#]bk^3)tutQ$w~pd$f%!ab[Y3*xaXd${jTv$K;V]q]'+|{ku$PVhX%Mr#qlRv+,[ix|$_rt`%1W#X^YR(-`T]`%c^Xr%&1_agt#.dooq%gxkT&,+yhwh#/hZST&muff&R&MwRPc6"),
(rowData% "w5V#e${GOc$[7(0x51(o8&2]77'S:Y#2p8%1g;)0T:Y#?z<7!h;*/_>-){<&-r?='`>o#t%VA33s?>(jB'5WA44}Cs#MkB(6bE$!~C$$uF$#cE!$YH*.vF#$l6Ej$~72)SJ6s$k=4.}>b#}%gKP#Y&jDt#L|E##pOw#IVJC`$w:e$0iKp#R$rOv#JtHHn$UQ#P#u#XJ03kKBX$VQ#Ot#!Tqzj%Qh~W%(w&myxx9#PVhX%|{ku$+6qzVb$${jTv$xaXd$3,_pSY$%w~pd$tutQ$^#!sPre(&icd]$fYhy#b#1oTTR)'ewPz#bnTh#//VxPU$(a]mh#^SqU#)5goV[$)]qYV#Yh^DR#z%gv}|5*XVvDU|y2,-X~Tn#+Tkc3!.#gX`]#,!!y#9katl+-!Tkc3&$ZXj6.`}s(XVvD$!mZ~&/diW:]qYV#(0ihTj#"),
(rowData% "w5X$1{G&$[7[yb'gyy*x5ljY's^g#o8W_l$cju$]7WxU%rab#S:SQ]$P]|%p8dcS'W}U(g;|n}%qlT$T:TQ]$~[|%z<QRQ'Ukp$h;}n}%plT$_>n{h#SSf${<s`p$lgT#r?eeBQmk(`>{kS(y]=VAa}e#riT$s?VT_%kuFjByb%pd.WAR^S-}UV'}CefIpfHkBxb%qd.bEZWm#[Y4~CdfIqfHuF}Wn${or$cEYWm#]Y4YHJ'vF@$l6y^k$[}Y&~7miT$WP=SJfwo&e}u&P8wXd(jh{(c9mqo)uc`%TJdzS0uTl%l=_q`$sRu%~>[oj&Zux#zL}|Y$|wn'c@jiP&gvt'uAb[i.YlQ%_N}ti2[Zs$bGlXn$|or$tHM&p6kYn$yor$XJ{rs4YSc*}L||Y$}wn'aN|ti2]Zs$!uTnc%W}ek$]$/^`Rr-#qiZQ%vUzi$xdl,ZXb,{u^sXtj#$m}vn$rjgW$`Wr'oXd#stXf}h>%icd]$n~Su#hd`)WqX$_TeeaRG&ewPz#jdpc#xmq#^ow#gm|eYW.'a]mh#fx]Q#ScR#vWu&XzjcSr9(]qYV#b^y?TdW#pjj%unZZuT4)XVvD^rf.aQu(W`~'qeWzTuM*Tkc3!gRt&Ws^#cmb_[f:+!!{oV-]qx&o`~th[[#,!Tkc3kSF~Q<kr`_v~#-^rf.XVvDupDe]6w^kqgx%.b^y?]qYV#sPQ#XyU%}n[Tl{1/rUeAa]mh#i#%vmWw)"),
(rowData% "[7`6]p$x5`Z(dQ#o8Wx#cV$]7b3|u$S:Sm$]+p8yIlS$g;vq$WT$T:cd'b~(VAqm$|P$s?wq$XT$uFTZ'gy)cEpm$}P$l6]P#Qx(~7sGq'SJ~v#ar(c9_Ot$u:^v$Vu(TJPw#`r(Y<wq$XT$zLvq$WT$c@vq$WT${Lwq$XT$vApm$}P$rOqm$|P$PFqm$|P$sOpm$}P$dGSZ'fy)r6TZ'gy)#w~pd$himb$po(wn#uvqR]E$sd^R$d}YP$jZ$j@{zzf|-%oxyo#`cvm#Ys#`y#RgfUW/&k^g^#[wc[#kq$jS+mh{RuK*!!i`'Z%ijiYd=.[wc[#k^g^#cl$ez+PjeWQP#"),
(rowData% "w5p#^#{G_$p%g;u#b#T:q#_#VAi$u$s?t#c#jB:Z#WAd#+}C7w#kBU#^#bEt#V#~C9r#l6q#_#SJp#^#u:p#^#TJq#_#Y<t#c#zLu#b#c@u#b#{Lt#c#vAS#j$YC>&rO8g$PFu#U#uH^$q%VQ#:j$nDP#%WQ#9k$tO7f$!k^g^#[wc[#>~&c`|U:&!!g%%cXzx3*[wc[#k^g^#DX&_~Vx5+`cvm#oxyo#KP#}qq|(,d}YP$sd^R$l#:R^Pp*-himb$w~pd$^$=wviZ.")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo256
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo272
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "/-aw^hx:^e}ns8TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$TiSRY)f&v&!#$%&'()d#f#h#j#l#*o#T4T4T4T4+,")
private noncomputable def path1 := certify_kernel% (routeData% "--TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8r%S&T&!#$%&d#f#h#j#'(d#)d#g5g5g5*+,x2")
private noncomputable def path2 := certify_kernel% (routeData% "',TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8h#x#!#d#$%d#&d#'d#(d#)d#*+j5i#l#o#r#")
private noncomputable def path3 := certify_kernel% (routeData% "(,~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6Z$!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+Z4l#o#")
private noncomputable def path4 := certify_kernel% (routeData% "/1aw^hx:^e}ns8TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$TiSRY)_]`xT$Y[`xT$k[`xT$|[`xT$f&v&!#$%&'()d#f#h#j#l#*o#T4T4T4+_1,f#-d#.d#c?/0")
private noncomputable def path5 := certify_kernel% (routeData% ")-mX`xT$~X`xT$aY`xT$YjSRY)pkSRY)|wxTf6TZ`xT$fZ`xT$wZ`xT$TiSRY)l$!#$%d#f#h#&'d#{/{/{/()*d#f#+l#s+s+,}9")
private noncomputable def path7 := certify_kernel% (routeData% "$,~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#t#w#")
private noncomputable def path8 := certify_kernel% (routeData% ",,TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8q%!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+Z4l#o#")
private noncomputable def path9 := certify_kernel% (routeData% "$-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#")
private noncomputable def path10 := certify_kernel% (routeData% ")-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3l$!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#")
def fs : List Pattern := [[[0,1,14],[2,3,14],[4,5,15],[7,8,17],[9,10,17],[11,12,19],[15,16,19]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,16],[8,9,16],[11,12,18],[19,15,18]],
[[0,1,14],[2,3,14],[7,8,16],[9,10,17],[12,13,19],[5,16,20],[19,20,17]],
[[2,3,14],[4,5,15],[7,8,17],[10,11,19],[12,13,19],[0,14,20],[15,17,20]],
[[0,1,14],[1,2,14],[5,6,16],[7,8,17],[9,10,17],[12,13,0],[14,15,16]],
[[4,5,15],[6,7,17],[8,9,17],[11,12,19],[12,13,0],[0,20,19],[20,3,15]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,17],[11,12,19],[10,19,17],[16,17,19]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[7,8,17],[9,10,17],[11,12,13]],
[[0,1,14],[1,2,14],[5,6,16],[8,9,18],[10,11,18],[12,13,0],[14,15,16]],
[[5,6,15],[7,8,17],[12,0,19],[3,15,20],[11,19,18],[9,18,17],[19,14,20]],
[[0,1,14],[4,5,15],[7,8,9],[11,12,18],[14,3,15],[18,13,19],[14,15,19]],
[[2,3,15],[8,9,10],[10,11,18],[12,13,0],[8,18,17],[6,17,16],[4,16,15]],
[[5,6,16],[7,8,9],[11,12,19],[12,13,0],[0,14,19],[4,16,15],[2,15,14]],
[[2,3,15],[5,6,16],[13,0,19],[9,11,20],[13,19,20],[15,4,16],[14,15,19]]]
private noncomputable def ts : List Trace := [path0,
path1,
path2,
DiskCover.Shared.path32,
DiskCover.Shared.path33,
path3,
path4,
path5,
DiskCover.Shared.path34,
path7,
path8,
path9,
DiskCover.Shared.path19,
path10]
private noncomputable def db : List (List Row) := [(rowData% "w58#{G#*g;G]$T:7$z<5Dh;;'_>-Z#{<W$Y#r?|#,`>.Y#bE>`$~C}#+uF29cEJ*YH$)vFX$R#l67$SJ8#u:8#TJ7$Y<c#U$l=m$8hK~%o#c@}#+_N|#,lD|#,`N}#+PFf#X$cGh$9VQ#P&n#lKP&n#WQ#~%o#!muff&hZST&6(]zrZ$&PVhX%|{ku$^#_$owxR/'{jTv$xaXd$O>cuXt'(w~pd$tutQ$d$!iWyQ.)sd^R$pZbo#p#O_qrr+-XVvDU|y2k$j$crS{3.Tkc3!Z#1mho[(/!!Z$JmS}b-"),
(rowData% "w5i#Z#{GQ#@g;U$Z#T:h#Y#z<=&h;7C_>7#{<E[$}C#)kB8$bEV$Q#~C$*uFJ)cE2:YHR#?vF@c$l6h#Y#SJi#Z#u:i#Z#TJh#Y#Y<m$7l=c#X$hK~%p#P?8${L7#YC7#|L8$PFf$:cGh#Y$sOP&q#lKP&q#tO~%p#!c^Xr%`T]`%8y#yqqi+&w~pd$tutQ$n%!_[vR4'sd^R$pZbo#S#?q_p[((oxyo#lo}]#[#^$XQk}.,Tkc3!6']zrZ$-!!X$IggpW-.!Tkc3Z#2mho[(/U|y2XVvDq#s#P{`~-"),
(rowData% "w59%{G?U$g;#'T::&z<]&Ch;$(jBDP#WAAR#}C(<kB9(bE,L~CY#/uF[#LcE+KYH7&vF/;l6:&SJ9%u:9%TJ:&tABQ#zLAR#XC+U#kDT#-_NIc#bGk#1tHV#R$UQ#p$p#o=[&D}LBQ#iR#k%0WQ#q$q#jR#j%/bNJb#!oxyo#lo}]#W#Y$cah`.&Tkc3!8#i`lZ$'!!_&=ybTU8+hTkKk^g^#$R$TUbT,,lo}]#oxyo#3BZ|[|%-pZbo#sd^R$O>cuXt'.tutQ$w~pd$f#!qy]_)/xaXd${jTv$E7yUoh&"),
(rowData% "w5_&C{G2.g;DP#T:AR#z<(<h;9(_>,L{<Y#/r?[#L`>+KVA7&s?/;jB3,WAAU$}C1-kB4+t:BQ#SJAR#X<+U#k=T#-gKIc#b@k#1tAX#R$^Nr$p#kD2.TQ#1-tH1-UQ#2.q6^&DXJBQ#iR#m%0lKJb#bNs$q#jR#l%/!!!o&7{T^z9&hTkKk^g^#$R$TUbT,'lo}]#oxyo#3BZ|[|%(pZbo#sd^R$O>cuXt')tutQ$w~pd$f#!qy]_)*xaXd${jTv$E7yUoh&+|{ku$PVhX%S#z#ijRx,,Qh~W%Tqzj%$7]UQ`$"),
(rowData% "[7jx%XW$x5|V'hb%o8YY$y;]7b2hk$S:`{$a2p8}w#[U%g;ro$YY#T:a{$`2z<W7jx%h;so$ZY#_>mLxx#{<_~#qGr?Zd$py#`>{~(PV'bEkx$mm#~CYd$qy#uFi.PV(cEjx$lm#l6ey&fs$~7yn#iS#SJ^i(}o#P8Tk$W@c9]2cj$TJ`{$Yz#l=Ui#yQ%~>h{)U]%zLoe+],c@Yd$qy#_NZd$py#lDZd$py#`NYd$qy#cGh.~U(q6i.PV(YJoe+],~Lne+[,#icd]$d}YP$hP+`Z#wRqlzO$ewPz#`cvm#lj$nP$RVyrd2%a]mh#[wc[#bS#zs$svPc|0&]qYV#W]PJm-jj#gV~||)'XVvDSql8kY$`o$Zywle3(Tkc3~UY'{z$WR#icv_m1)!!Vd+_[%ahh{aR#-fx]Q#k^g^#a6_h%aYeiz2.jdpc#oxyo#Ql$ch&VrT_v;"),
(rowData% "[7=8x5|#f$o8E&]7>7S:;Y#p8F%g;?S#T:o$^#z<(Gh;D:_>X#K{<m#P$}Ca#DkBW#LbE+k%~C`#CuF=a#cEU#9W<%<j=r#W#fKw#>}>W#L]NX#KWCX#K^NW#L}Ea#Q%TQ#`#R%bG>`#p6=a#q6k$V#iR#z%{#VQ#a#Q%jR#{%z#z:S$i$lKv#=#ewPz#`cvm#j$~#}eic2$a]mh#[wc[#)3aWeV$%]qYV#W]PJ,^#qUuo(&XVvDSql8P$b$ymar1'Tkc3~UY'J/}Yjn&(!!u$T#_sh^0,fx]Q#k^g^#*o#yu`P*-jdpc#oxyo#j#w$olt}1.n~Su#sd^R$r#H]~{q+"),
(rowData% "w5>%{G#,g;0:T:=&z<l$Z$h;/9_>=4{<51r?z#'`>;b#}C#!bE*[#~Cw#EuF03cE<*YH$+vF_%i#l6=&SJ>%u:>%TJ=&l=R%x#~>X#P#zLY&Jc@{#(_Nz#'~ECT#bGl%U#UQ#a&$mDt#FVQ#%;aNy#+~LZ&IbN$2WQ#[&:!muff&hZST&<(ccrw$&PVhX%|{ku$/>c]v_%'{jTv$xaXd$z$q#}jon2(w~pd$tutQ$Q#$oalT')sd^R$pZbo#f$h#{hP_0,]qYV#diW:#!Wl],-XVvDU|y2P$Q$kWcU0.Tkc3!J+_mUd&/!!a%_#PdSY3"),
(rowData% "w5Q$w%{Gt#x#[7;@x55Mo8Q#4]74Q#S:^#r#p8H?g;M5T:NQ$z<=Kh;T#(_>,S#{<B:r?o#[#`>u$a%bEu#y#~Cn#]#l6g$x$~7*4SJn$g$c9,.u:x$Z$TJo$f$v:Z%k#Y<'0hKS%x#m=%4P?~$[$iKT%y#d@n#]#`No#[#mDo#[#aNn#]#QFt#x#vHu#y#!w~pd$himb$v%}#Vbr_7#sd^R$d}YP$O/g}va'$oxyo#`cvm#??gndr&%k^g^#[wc[#7b$aPhh.&]qYV#|ZVT#!f$}fXr.'XVvDxorB8Emeiq&(Tkc3tT`1L;wbvg')!!e&T$]W{t8-[wc[#k^g^#(V%Zmfd1"),
(rowData% "w5$$[7Q#s#x5v$'o8CD]7CMS:S#Hp8!n#g;`#(T:T#Gz<S#d#h;a#'_>#M{<N'r?1W#`>}%4VAX#Ks?2X#uFi#a$cEW#Ll6]#[$~7L$SJW$Z$P8JGc9DLTJl#%l=(k#~>z%<zLu%U$uAW#LqOX#K~EX#KrOW#LcGh#`$q6i#a$YJu%U$~Lt%V$!qiZQ%xaXd$$$t`i0#m}vn$himb$x%m#]VfV7$icd]$d}YP$f#+yQYi)%ewPz#`cvm#S#Gqxzx(&a]mh#[wc[#-A]}Ss%']qYV#W]PJ.j#]jVP*(XVvDSql8LS#uo[W))Tkc3~UY'm%EejmP4*!!i#.inkv).fx]Q#k^g^#2]%qgru1"),
(rowData% "[7n$p+x5_;c$o8Dn$]7o$q+S:yKs-p8Co$r?P*i:`>YD_0VA3c,s?p*Q(jBj.y-WAr%[/}Cj,Z*kB1~1bEl4v+~Ck,Y*uF^,f0cEq/l1|>ZD^0fKYD_0a@Bf4sAV&y$]Nv&m1`G_,g0n6^;b$SQ#P1S.w:xKr-iKZD^0gR#o)R<~E{&e;UQ#n8|/rOs3f-ZC{.V&sOr3g-aNw&l1WQ#o)R<jR#n)Q<#Tkc3~UY'o8^)]oU_l$$!!c%R)VPad3%~UY'Tkc3VKc0}W_kt&)jdpc#oxyo#Y<wHirmfV'*n~Su#sd^R$S+a&XRbwT#+rjgW$w~pd$^2b#i|zju#,vUzi${jTv$z,t)k~[of#-zp^{$PVhX%Q*Q4RftqW$.~[q^%Tqzj%c%S@wUSv_%"),
(rowData% "w5oE_y'{Gx|%_^$g;^Y%y9T:dt$vt&z<fo#WDh;i<zp#_>~i%fB{<Tg&fi)r?lw#l}$`>Pj%gB}CqE|w$kBmw#m}$bEqi%jz#~CpE}w$uFyR$d,cEvK_m#YHan%me'vF[k$PV#l6nE^y'SJoE_y'X<um$RX#k=lv$o]*gKw*pe+b@mw#m}$WClw#l}$}Exm$]/aGc9jKqOgU$_>WJtQ#lr'x:et$wt&jKnr#uMsOfU$^>uHi0zr)VQ#}u#Za*YJV.p(lKwi#{g*WQ#|u#Ya*!a}RZ%[ix|$YX%mW*ykwgZN&uok{#pZbo#r}'|[&cxjbQG'qTXj#lo}]#|S#Se$eXqcf/(mitW#hTkKTM|Z*qgxUxK)i}aFdiW:cq#U]$Tmqz^0,!!_m$o'y|^~d/-~UY'Tkc3Pt$cMoot[p0.Sql8XVvDRW#yb#ThbSU+/W]PJ]qYV#TS#mk(wpbdnC"),
(rowData% "[79|#x5i$_#o8_$d%]7:}#S:_#Mp8(m#g;q$2T:Y#s#z<R$8h;z#m#_>Jw${<Q$7r?FV$`>W%;VAv$_$s?EU$bE[$)~CHd$uFh$^#cE]%x$b9d$w#t:%EfKi$Q#sAHd$iDGe$|EOR%pOP#Q%aGi$_#o6h$^#vAP$(rOOR%`NOW%R?_$[$aNP#X%}L^%K^<E|#~L_%LlKh$R##Tkc3|yz,P$?cmdj,$!!w$f#e`uh0%|yz,Tkc3e#@gm`R*&Qf_>XVvDg#T$c|oR/'UQrO]qYV#(T${]Tp,(YlUb#a]mh#W#a$XWzc/)^Wis#ewPz#b$k#u[~l0*br{U$icd]$l%*_jff4-zp^{$RbuR%d#l$_WuY1.~[q^%V|Xe%DW&cPuT7"),
(rowData% "[7X$>x5S$P%o8FV%]7W$=S:>P$p8z$Ag;d#R$T:=~#z<p#_#h;9n$_>l#!{<J`#r?f$^#`>]%j$}C;Q$kBg$_#bEo$d%~C<R$uFc$OcE0Z$j=H$|>n#k$xLHl$a@g$_#VCf$^#|E|$Z#SQ#}$Y#aGb$P#o6c$Op6/~#WJ]%FUQ#|$Z#]<}#>}LGm$kKU#Y%h9V$d$lKV#Z%YJ[%E#V|Xe%~[q^%&m%ylme4$RbuR%zp^{$b#i$sRRr0%}ubp$vUzi$^$_#}reh/&yZ~^$rjgW$Q$$whfd,'uok{#n~Su#Y$`#cnZ[/(qTXj#jdpc#C`#{U]x))mitW#fx]Q#Fx%wT_i5,Tkc3|yz,{#CwsVc,-!!Z%b#mn[i2.|yz,Tkc3q$Z#{qwT1"),
(rowData% "w5b%k2{GULw%[7[(X0x5z(n1o8r5R&]7](W0S:Y*z#p8X&p)g;h,n/T:g/t)z<b)W-h;c7j(_>HU+{<{)s'r?o$r+`>}/y5VAm+`+s?n$s+jBkFi9WAl+a+b9k1o%t:['q+fK^,`/k=9e'}>t0r,yL_1_'n6_,KSQ#^,LXCjFh9gR#kFi9tHVLv%UQ#j'a=hR#jFh9kKX<z0]<x,Z6}L^1^'lKx1]>WQ#y1[>!m}vn$xaXd$hOc6uqbwg'#icd]$tutQ$W/f#TYvXf#$ewPz#pZbo#f/U,}Ztex#%a]mh#lo}]#Q&l+PhivV#&]qYV#hTkK}$d7{p[pb$'XVvDdiW:P0r3otbig$(Tkc3`}s(s*b%VRihQ#)!!m2V,u^j_x#*`}s(Tkc3}(4yTbvA+diW:XVvD}<yBadpvo&")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo272
