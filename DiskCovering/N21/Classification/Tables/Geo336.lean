import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo336
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#!#$d#%d#&d#'d#(d#)d#*d#+,-d#f#.i#s+/0dFq#t#w#z#}#Q$") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "!4!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)uUZfo3k[`xT$|[`xT$!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?0Z?Z?Z?Z?12e#3d#^FXFXF") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "&2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8rY`xT$V#g#h#|[`xT$_]`xT$p]`xT$k[`xT$!#$d#%d#&d#'d#(d#)d#*+,-W;k#n#q#t#./0s+e#g#1y#V-V-") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "-0mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6TZ`xT$fZ`xT$wZ`xT$TiSRY)S&!#$%&'()d#f#h#j#l#n#p#*]8]8]8+,-q2e#g#.m#V-V-cFXFXFXF/") (by decide +kernel)
def fs : List Pattern := [[[11,12,13],[0,14,19],[11,19,18],[14,3,15],[9,18,17],[7,17,16],[5,16,15]],
[[10,11,12],[0,14,19],[12,19,18],[14,3,15],[9,18,17],[7,17,16],[5,16,15]],
[[9,10,11],[0,14,19],[14,3,15],[9,18,17],[7,17,16],[5,16,15],[12,19,18]],
[[0,1,14],[6,7,16],[8,9,18],[12,0,19],[14,3,15],[18,11,19],[15,5,16]],
[[8,9,10],[0,14,19],[14,3,15],[10,18,17],[7,17,16],[5,16,15],[12,19,18]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,18],[11,13,19],[10,19,18],[14,15,16]],
[[0,1,14],[2,3,14],[5,6,16],[8,9,10],[10,11,18],[12,13,18],[14,15,16]],
[[0,1,14],[2,3,14],[7,8,17],[8,9,17],[13,0,19],[11,13,19],[18,19,17]],
[[0,1,14],[1,2,14],[4,5,15],[12,13,0],[14,3,15],[11,19,20],[14,15,20]],
[[3,4,15],[4,5,15],[7,8,17],[8,9,17],[12,13,0],[0,14,20],[15,17,20]],
[[6,7,16],[8,9,17],[10,11,17],[12,13,19],[0,14,19],[14,3,20],[16,17,20]],
[[0,1,14],[2,3,14],[3,4,15],[6,7,16],[10,12,19],[15,6,16],[16,17,19]],
[[0,1,14],[2,3,14],[3,4,15],[11,13,18],[15,6,16],[10,18,17],[8,17,16]],
[[2,3,14],[3,4,15],[9,10,17],[11,13,19],[0,14,19],[15,6,16],[16,8,17]],
[[2,3,14],[3,4,15],[12,13,19],[9,11,17],[0,14,19],[15,6,16],[8,17,16]],
[[0,1,14],[7,8,16],[9,10,18],[12,0,19],[14,3,15],[5,16,15],[11,19,18]]]
def ts : List Trace := [DiskCover.Shared.path4,
DiskCover.Shared.path23,
path0,
DiskCover.Shared.path3,
DiskCover.Shared.path24,
DiskCover.Shared.path4,
path1,
DiskCover.Shared.path42,
DiskCover.Shared.path30,
DiskCover.Shared.path43,
path2,
DiskCover.Shared.path40,
DiskCover.Shared.path17,
path3,
DiskCover.Shared.path16,
DiskCover.Shared.path44]
def db : List (List Row) := [(rowData% "w5o%U#{GBF[7&'x5,,o8*%]7%(S:04p8)&g;Z#8T:d#R%z<,R$h;Y#7_>.c#{<z#=r?`#]#`>-b#VAOLs?3z#jBl#7WAP#K}CY#/kBc#b#bE,Y$~CZ#0zEBFpHAEm6x%LTJ]%x$RQ#>}#|EKe#SQ#=|#pOi#:VJ[%y$w:V#d%iKV$<YC,y#rOh#9`N_#`#e@s#@aN^#a#}L5~#p=q#d#~L6P$lKU$;!!!a&1P~a`8#!Tkc30&yU{j#$^rf.XVvD&$ur|4%b^y?]qYV#(8cs^a$&fx]Q#k^g^#+i%g[]v3'jdpc#oxyo#Ok#_qS`+(n~Su#sd^R$n#F}S^Z+)rjgW$w~pd$l#'o`^V**vUzi${jTv$b#Oqqjn*+zp^{$PVhX%=b#TfWo),~[q^%Tqzj%*p#gh|k*-SwTp%X]_|%e#z#{iRS."),
(rowData% "w5k%[#{G*>[7&)x5,.o8*%]7%*S:26p8)&g;]#:T:f#}$z<(Z$h;[#9_>.i#{<~#Ar?l#a#`>-h#VAS#Ns?5Q$jBt#AWAT#M}CQ#GkB_#h#YH)=vFu$)hDR#H^GQ#Gm6t%P#TJc%r$RQ#4s#`Gr#P#SQ#3r#pOV$DVJb%s$w:V#b%iK]$@YC8Z$rOU$C`No#f#e@R$BaNn#g#}L3W$p=y#h#~L4X$lK[$?!!!s%?XriY5#!Tkc30&yU{j#$^rf.XVvD&&_Sr<%b^y?]qYV#*:VhXo$&fx]Q#k^g^#+g%RaSl3'jdpc#oxyo#U#q#eqo],(n~Su#sd^R$r#H]~{q+)rjgW$w~pd$x#)o|hf+*vUzi${jTv$h#S#gYWe++zp^{$PVhX%An#wpiP+,~[q^%Tqzj%.`$}c[{-/hZST&mo]a&m$Ec[Pl/"),
(rowData% "w5h#Q%{G_#9[7)%x503o8%']7*&S:,+p8&(g;,CT:e%V#z<o#/h;+D_>X#5{<-k#r?g#]#`>W#6VAX#Ns?t#@jBW#u$WAW#MuFQ$>cE5t#YH^#:vF([$UC5t#zE6u#m6Z#e%TJ`%t$RQ#V$?UJa%u$v:n%KhK0x#XCm#OqO+_$_Nb#^#d@0z#`Nc#_#|Lp#>o=b#[#}Lq#=kK/y#dG{#o#WQ#U$@tO,^$!k^g^#fx]Q#+j%kd[Q4#]qYV#b^y?(7cs^a$$XVvD^rf.&#ur|4%Tkc3!0%yU{j#&!!o%4{i~s4'~UY'Tkc3e#6am]g)(Sql8XVvDLV#VUh_))W]PJ]qYV#0q#Rppo**[wc[#a]mh#=m#X|mo*+`cvm#ewPz#`$w#Zwu~0.xaXd$}ubp$f$W#}mdw//|{ku$RbuR%W#r#wQYl,"),
(rowData% "[7/c#x5Q&4o89X#]7=^#S:z#&p8:W#g;b#.T:<`$z<W#[#h;c#-_>CW#{<T$5r?(K`>H>VAm%W$s?s#]$WA!$}C$!kB!$bE((~C#!uFZ#i$cEh#V$l6>S%~7L%SJh#X%}>%<a@x#`#yL}#FtAl%V$WC!#pOm%S$aGY#h$o6e%q$TQ#Y$)WJi#W%x:a#]$jKx$LsOl%T$PFc#[$VQ#Z$*lKy$Kp=Kq#~L|#E#m}vn$himb$`&u#]qcp9$icd]$d}YP$U#'w[Wr'%ewPz#`cvm#b#S#wQnz*&a]mh#[wc[#GS$snl_-']qYV#W]PJ,h#gukr)(XVvDSql8a#l#m[zk,)Tkc3~UY'N/Xp[Q'*!!a'&Pjof=+!Tkc3!$Wl],,^rf.XVvD$$oia/-b^y?]qYV#&(w|]@.fx]Q#k^g^#/o&Xurh9"),
(rowData% "w5g%U#{G,D[7&'x5,,o8*%]7%(S:06p8)&g;]#:T:f#}$z<(V$h;[#9_>.i#{<~#?r?n#a#`>-h#VAl#:s?9Q$bEY#5~Cq#d$uF-l#cEZ#6YH+CvFq#.rAm#9hDl#:m6p%LTJc%r$RQ#0w#UJb%s$v:X#b%hKZ$@kD%{#qOr#7_Nw#d#d@X$B`Nv#e#|L1U$o=y#f#}L2V$kKY$?dGd#a#WQ#/v#tOs#8!!!q%3RV]~4#!Tkc30&yU{j#$^rf.XVvD&$ur|4%b^y?]qYV#(:Vzdi$&fx]Q#k^g^#+g%RaSl3'jdpc#oxyo#U#m#mUwy+(n~Su#sd^R$r#Jgjut+)rjgW$w~pd$z#)uYsp+*vUzi${jTv$U$h#qpvY/-`T]`%eifl%8x$}o{o0.dooq%iTy}%NW#gg}m)/hZST&mo]a&g#7un`u)"),
(rowData% "w5{%p#{GZ#V#[7(%x5&(o80!]7!.S:*&p8%(g;H2T:M]#z<*_#h;G1_>3F{<A-r?3o#`>n$z#VAj#Js?4n#jB=&WA2A}C?1kBD1bE+?~CD#l6~%k#~7')SJV&b#c9+'u:F`#TJ;g#l=:Q#~>R%V#zLj%%uAZ#)XC'.qOS#%~E,@tHY#U#UQ#P#8mD%4VQ#O7sOT#&YJj%%~Lk%&!!!V';al^a<#!Tkc3,$y|fS#$^rf.XVvD0.q[u{#%b^y?]qYV#&,ovvT#&fx]Q#k^g^#'m#Zh_U*'jdpc#oxyo#?NPYkw'(n~Su#sd^R$S#:k[vS()rjgW$w~pd$Q%-avPd1*vUzi${jTv$W#EwUgS)+zp^{$PVhX%-=}m``%,~[q^%Tqzj%&A]ldi%-SwTp%X]_|%:Aujwb&"),
(rowData% "w5w%t#{Ga#e#[7*%x5(*o82!]7!0S:*&p8%*g;L4T:O]#z<,i#h;K3_>5J{<E1r?;{#`>j$W$VA[$Bs?<z#}C#!bE5+~CDf#uF-3cE:&YH&1vF0,l6|%m#~7)+SJV&b#c9-)u:H`#TJ;i#l=<W#~>P%_#zLj%'uA]$AkD[$BlDk#F~E%(rOf#KcG#*uHd#S#sOg#LYJj%'~Lk%(!!!X'1gXkk<#!Tkc30&yU{j#$^rf.XVvD20yssZ$%b^y?]qYV#&.k[T`#&fx]Q#k^g^#%o#m`g`*'jdpc#oxyo#AV#svfn((n~Su#sd^R$Y#:Zm}m()rjgW$w~pd$U%-asuw1*vUzi${jTv$p#Y#w|bi,,Qh~W%Tqzj%#!Wl],-`T]`%eifl%0p#Rppo*.dooq%iTy}%./k^uP$/hZST&mo]a&4'}f_S$"),
(rowData% "w5[,l3{G{)z5[7v$f#x5u*n2o8`#[$]7a%8S::v#p8o#Z#g;q$|+T:T-g,z<c,U,h;p$}+_>o1v%{<b,V,r?k7RB`>n1w%VA_%V+s?d*T&jBT#s*WAx,S#}CU#w,kBh*f+bE~2V&~CV#v,l6e.m(~79P#SJz-l)c9/R#u:l-n*TJ{-m)b@U/UFtAT*z%^NR'RJuA9U&XCe)D_Nz(c%tH!$p6|,o=UQ#},p=PFP3U&uHz)y5VQ#S+r1WQ#x#eMbNy#dM!k^g^#fx]Q#`$hGqfurU&#]qYV#b^y?}'U4ywe_P$$XVvD^rf.P$t#TWd|.%Tkc3!X$=ggpW-&!!u/:_}sui#'~UY'Tkc3q))gmTmC(Sql8XVvD]'_(RhpdK)W]PJ]qYV#{'yEXp~c~%*[wc[#a]mh#U'Z/qUcjj#+`cvm#ewPz#t+o)iR{na#,d}YP$icd]$n+a#uZ`WS#-himb$m}vn$x1p(s^qzy#"),
(rowData% "w5!#[7sb#{Ix5f:T[$o8}@]F]7fP#]7S:U6u]$p8le#|5g;de#kU$T:xt$jS#z<b?P3h;[HWG_>Q-}-{<Qj&xc'r?v.w%`>R-|-VAr,l$s?w.v%jBh(`(WAs,m$}CIW%kBi(a(bETd)xi$~CJX%uF_W$[Z#cEmQ$ya$l6vm#tP#~7m)~ASJZf#uq#P8x:W?c9oE^2TJt,gOY<q]$b_#l=eX'yQ'hKUf)fr%aG^W$]Z#o6_W$[Z#WJz_$^;x:PZ%YY#jKSKis#PFpe+P*iR#qe+~)YJgT#|V$lKZa*}}#jR#pe+P*!X]_|%`T]`%!#Wl],#yoQu%~[q^%]IPU%_bxsl1$uTnc%zp^{$h1i[#}x]_](%qiZQ%vUzi$ry#ww#kcPYt.&m}vn$rjgW$^Z&PR#k[}rR7'icd]$n~Su#nf#W6mv_pd)(ewPz#jdpc#Su&zV'_SkVQD)a]mh#fx]Q#t#U*kdw]J*]qYV#b^y?T$d(wyQrB+XVvD^rf.Z&r%PTv[=,Tkc3!o'X%ui_s2-!!}d)pf$wqkkXH.!Tkc3{X&mV#qza}i7"),
(rowData% "w5$![74d#x5_Em%o8w#t#]73e#S:c0Z+p8v#u#g;i'u'T:b$m%z<k%u(h;x's%_>Z'k+{<v//r?x+P0`>Y'j+VAQ,X&s?~&x)jBS*'WAQ%t,}Cb)o#kBP#U;bE^(W$~Cc)n#uFp#p(cE_(X$t:~-v.W<P%h&fKP+a3X<n$~&k=],f(gKl)g-b@y0U(tAT&g(^N|41uAP+(XCT)];_NS2b;bGq#q(p6p#p(q6nCT%iR#oCS%lKb#v>bNREs;jR#nCT%!Tkc3!$!mZx*#!!qEX$RZqa~%$!Tkc3e#1gYee'%^rf.XVvDk.P-RvWrs#&b^y?]qYV#V%c+}R`vQ#'fx]Q#a]mh#^$i,RgfUV#(jdpc#ewPz#l*]+oU|X`#)n~Su#icd]$S1e&iYVPo#*rjgW$m}vn$Q1p%]hc|m#+vUzi$qiZQ%U-z,ZQ[dn#,zp^{$uTnc%b(f9cXnqj$-~[q^%yoQu%T#v%ovtX5.SwTp%}ZeW&m&h&TpwXA"),
(rowData% "w5t&z.{GX'z$S:$$g;(9T:XM}&z<o#n#h;':_>R(Z${<n#o#r?e$R$`>f#m#VA^#V9s?Q({#jB'e#WAS#(}C|#R%kB~$S#bEY#F~CU#U#uFx+c'cEj8h:YHW&6vFy#j&|>j&v%`@m%|%xLNu)sAc$[9VCV%1]Nh'm9jDT%z#|Eu9s9^Nx<v7aGP*GsHOg$TQ#~(n#p6u&{.WJt-j0UQ#P)o#XJu-k0y:YM~&iR#eAj+~LMt)bNcBt#jR#dAk+!k^g^#hTkK4v1cVZ]q#%Tkc3!$$sdn%&!!_Me&ydlew&'!Tkc3i#U#u[_u%(U|y2XVvDc&y%gmz_>)Yh^D]qYV#No%{jym4*^SqU#a]mh#`)R;}xuPv$+lo}]#ewPz#Y#k#_gS]+,pZbo#icd]$|&}#ytdy:-tutQ$m}vn$`$1gQZR-.xaXd${jTv$dBU5}PfXR&/|{ku$PVhX%^$U&oyXb9"),
(rowData% "w5e#f#{G.N[7.)x5&0o88%]7+2S:>Z#p83,g;BBT:EX#z<<Jh;Q#)_>r#}#{<;Ir?GT#`>n#[#VAS#Ns?'v#jBb#.WAT#M}CU#S$kBc#-YH-MvFa&&l6h#X#~7#)SJk#Oc9%'u:o#ITJj#P#v:f#h#Y<29hKV#R$P?>Cc@ND{Lj#!lDV#T$bG`&%UQ#Z%~#kKU#Q$R?u$$}Ln#P$~LZ%~#WQ#Y%P$!!!q#9RPpq*#~UY'Tkc32({fQy#$Sql8XVvD..RQvv#%W]PJ]qYV#,e#eT]_)&fx]Q#k^g^#%y#uy]d+'jdpc#oxyo#7Bmyp[&(n~Su#sd^R$^$T#_wUx.)rjgW$w~pd$f$)oiyg.*vUzi${jTv$Y#Ic}_j)+zp^{$PVhX%/AirSw%,~[q^%Tqzj%.`$}c[{-/hZST&mo]a&T&Iupda6"),
(rowData% "w5R$[${Gy$s$[781x5(<o8H']73@S:]#u$p8C2g;DHT:Ic#z<>Lh;W#'_>^#w#{<=Kr??q#`>S$|#VAn$0s?@p#jBp#4WA>x$}Cf#b#kBq#3bE7t#~CZ$;l6W$q#~7%/SJ]$b#c9%+u:a$W#TJ[$c#v:r$~$Y<6AhK_$q%}E8u#sHx$r$qOc$NjK^$p%Q?c%(|LS#k%mDC}#sOb$MaNV%OxAR$k$bNU%P#~LT#j%!!!{&8qn{Z;#~UY'Tkc3>,oZP]%$Sql8XVvD6:uknd%%W]PJ]qYV#:V%iT^P2&fx]Q#k^g^#'Z$ZxfY-'jdpc#oxyo#;FuSqw&(n~Su#sd^R$z#La{Vq,)rjgW$w~pd$r$-ai|x/*vUzi${jTv$~#b#itc].+zp^{$PVhX%S#f$oTon/,~[q^%Tqzj%,t#o^_R+-SwTp%X]_|%s#`$Xrcr0"),
(rowData% "w5T$D{G/k#[7R#*x5IZ#o8@V#]7Q#)S:p#e$p8U#5g;1a#T:x$!z<9X#h;=`#_>S$#{<:W#r?j#0`>>t$VA[#b#s?k#/jBI^#WAc$;}C(S#kBN@bEZ%r$~CP$m$b98At:o%g#SJU&Eu:Lz%X<N!gKx#{%WC%@jDU$h#^NZ$J}EY%s$sH0j#TQ#{$W#p6Y#|#WJV&FUQ#z$X#kKy#z%R?g#w$}L`%T#~La%S#xAU#}#bNY$I!X]_|%SwTp%u#_$saro0#Tqzj%~[q^%*c#kXxR)$PVhX%zp^{$3N_}eX'%{jTv$vUzi$v$P$Zd`f3&m}vn$himb$Y%a#s^zl3'icd]$d}YP$U#)Vpns'(ewPz#`cvm#j#Y#wyx~+)a]mh#[wc[#Mf$w~ec/*]qYV#W]PJ0p#Rppo*+XVvDSql8i#x#{ToV.,Tkc3~UY'T#5Tyxx'-!!Z''mtwu<"),
(rowData% "w5V$>{G?X#[7R#(x5GV#o8BP#]7Q#'S:l#k$p8S#3g;-_#T:p$&z<7X#h;?[#_>U$!{<8W#r?j#2`>8v$VA`#d#s?k#1jB7r#WA_$AuF]$j$cE{$q$YHF;vF*Lb94=t:g%_#SJx%Au:H|%X<L#gKr#P&`Gd$o#rH'=SQ#k$Q#XC8s#}Ez$p$_Ne$Np6^#r#WJy%BUQ#j$R#kKs#~%R?o#w$}Lb%X#xAMV$bNd$M~Lc%W#!iTy}%dooq%g#u#ignp-#eifl%`T]`%,]#uphe($a}RZ%[ix|$1J_dSr&%]cow$W}ek$p$X$X~^e3&}ubp$xaXd$|$c#ok}f2'yZ~^$tutQ$U#%Txqq'(uok{#pZbo#n#W#T]eZ,)qTXj#lo}]#S#f$oTon/*mitW#hTkK,t#o^_R++i}aFdiW:w#d$]}da1.!!X'(gXkk</~UY'Tkc3N2iaXV'"),
(rowData% "[7Mot$x5xm(k}#o8Y9oe$]7hr#l[$S:xQ&VEp8Z9ne$g;tg$yT#T:t-[X'z<[{$Qs'h;ug$xT#_>f.l'{<a;zCr?^%p/`>g.m'VAV'h*s?u*q&jBie$Qz%WA}Y*mm&}Ckl#p]#kBk%ey#bEZV%f)~CSk#_R$uF]r%]T&cEpv$mf#l6i#|U(~7gs#Q:SJ~t#Po(a@f'P+sAS`*Se&yLke*T[&WCSi$mP$jDf#lEpOkj$~Z#aG[r%[T&o6al(cW&TQ#Sy$U%WJPu#~n(x:o^&Vd&jKnS(yZ$o={a$}f(}Lje*S[&kKoS(xZ$QFh0U_#WQ#Ty$V%tOjj$P[##{jTv$vUzi$vn(Zs&V~^_ZK$w~pd$rjgW$rZ$R+utcj_-%sd^R$n~Su#ni%hp#_{Sgt5&oxyo#jdpc#js$bS&{etav:'k^g^#fx]Q#f5zw(_QejmD(]qYV#b^y?y.hIPU]Ub&)XVvD^rf.X+S*ThiX^#*Tkc3!{/v%qrkfj#+!!go,kCcehhtX#,~UY'Tkc3Vp#s=]{xq~*-Sql8XVvDVk#wy#o{psb..W]PJ]qYV#kKyj'_pmde>")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo336
