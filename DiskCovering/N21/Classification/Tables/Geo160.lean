import DiskCovering.N21.Classification.TrailWords
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo160
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "'/TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8x#uUZfo3k[`xT$|[`xT$!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#,PB-v#.d#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ",-TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "(-TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#()*{/e#g#+j#V-V-R>w=,s<t#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "&-TiSRY)TZ`xT$fZ`xT$_kSRY)_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$g#!#$d#%d#&d#'d#()*d#f#+i#s+s+,S>q#t#w#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "(-TiSRY)TZ`xT$fZ`xT$_kSRY)_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#()*{/e#g#+j#V-V-R>w=,s<t#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% ",-TiSRY)TZ`xT$fZ`xT$wwdcc&|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ",-TiSRY)TZ`xT$fwdcc&k[`xT$|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "/5aw^hx:^e}ns8rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$mX`xT$~X`xT$aY`xT$TiSRY)Y[`xT$k[`xT$|[`xT$YjSRY)f&v&!#$%&'()*d#f#h#j#l#n#+q#,d#-d#.w#w=w=/01R;e#g#2n#VI}H34") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "&,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8g#!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#t#w#") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "*/eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8#_xxTf6}$!#$%d#f#h#&'d#(d#)d#*d#+d#,T4-j#q@m@m@.Q>o#r#u#x#") (by decide +kernel)
def path12 := DiskCover.AngleDag.certify (routeData% "&-TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3g#_]`xT$|wxTf6_kSRY)!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+w=e#,v#a*") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[2,3,14],[7,8,17],[8,9,10],[12,13,18],[10,18,17]],
[[0,1,14],[4,5,15],[7,8,9],[10,11,18],[12,13,18],[14,3,15]],
[[0,1,14],[4,5,15],[6,7,17],[8,9,17],[11,12,13],[14,3,15]],
[[2,3,14],[6,7,17],[8,9,17],[10,11,12],[12,13,19],[0,14,19]],
[[0,1,14],[4,5,15],[6,7,17],[8,9,17],[10,11,12],[14,3,15]],
[[0,1,14],[4,5,15],[6,7,8],[10,11,18],[12,13,18],[14,3,15]],
[[0,1,14],[4,5,15],[5,6,7],[10,11,18],[12,13,18],[14,3,15]],
[[0,1,14],[8,9,16],[13,0,19],[14,3,15],[15,6,16],[14,15,19]],
[[0,1,14],[2,3,14],[8,9,10],[12,13,18],[10,18,20],[7,17,20]],
[[2,3,14],[7,8,17],[8,9,10],[10,20,17],[20,13,19],[0,14,19]],
[[0,1,14],[4,5,15],[7,8,9],[10,11,18],[14,3,15],[13,20,18]],
[[3,4,14],[8,9,17],[12,13,0],[0,14,19],[12,19,18],[10,18,17]],
[[0,1,14],[2,3,14],[6,7,17],[8,9,17],[9,10,18],[11,13,18]]]
def ts : List Trace := [path0,
path1,
path2,
path3,
path4,
path5,
path6,
path7,
path0,
path10,
path1,
path11,
path12]
def db : List (List Row) := [(rowData% "w5b$/{GA^&g;-OT:c$0z<4d#h;.P#_>a#^#{<3e#r?o%g#`>`#_#VANDs?AJ}C!$bE,<~CY$JuF3>cE+;YH7(vF'5l6c$0SJb$/u:b$/TJc$0b@|$`$^N}$a$uAMCkDNDbG:)tHX#X&rOp#~%mD]#n#sOq#P&aN|$`$!oxyo#jdpc#S%l&ybT~=&Tkc3~UY'V$ARUY[-'!!@5{wTa%(~UY'Tkc3N(yfck&)Sql8XVvD_$u$PmoZ4*W]PJ]qYV#.m#{ccZ*,bnTh#ewPz#!$ehs&-pZbo#uok{#~#e#{XZd..tutQ$yZ~^$=$Rc[S%/xaXd$}ubp$=/{pdd%"),
(rowData% "w5k#R&{G`#R#[7&0x5/&o8$2]71+S:;.p8#1g;U#DT:W#x#z<S#'h;8G_>|#3{<g$b$r?Mh#`>}#4}Ca#Q#kBNi#l6[#U&~7.%SJP#Z&X<@&k=b#i$gKDl$b@Ni#WCMh#kD`#R#qOa#Q#tHa#Q#rO`#R#XJOY&y:s#m#kKCm$!a}RZ%Qh~W%,T'kakR;#RbuR%|{ku$+4sRxY$$}ubp$xaXd$/(RW[o#%yZ~^$tutQ$=%VPTS%&uok{#fYhy#^$U#cWPX/'qTXj#bnTh#=Ms]qv'(mitW#^SqU#:t$gipR0)i}aFYh^DP#U#Z{Ug),!!_$8y[hw-"),
(rowData% "w5W&_#{G7Q$[7-$x5#1o81$]7,/S:-=p82#g;?U#T:}#Q#z<.S#h;F:_>e#U#{<X$o$}C_#DkBd#V#bE8R$~C^#Cl6Z&M~7$.SJ[&BX<'>k=d$j#gKk$N~>d#V#^Ne#U#XCe#U#_Nd#V#~E7Q$tH8R$XJ]&Ay:p#o#kKj$M!sd^R$d}YP$n&CeXUy9#ewPz#`cvm#//VxPU$$a]mh#[wc[#'-kq[e#%]qYV#W]PJ&?PSz^%&XVvDxorB_#W$wjqP/'Tkc3tT`1R#;a|ZT((!!m%i#u|qi4,[wc[#k^g^#'y#{}uf+-`cvm#oxyo#G_#woas)"),
(rowData% "w5~6b9{Go/S,[79+x5@Co8+=]7:,S:09p84.g;T'r4T:PFc:z<a0|/h;S's4_>{Am/{<`0}/}Cn.V?kBzAl/YH[0V'vFx$j9b9)2t:^Fx9SJgFi9}>zAl/]N{Am/WC{Am/^NzAl/kDo.U?aGn.V?bGi1j'tH>}&UQ#U2>q6a6V:XJfFh9VQ#V2=!k^g^#[wc[#`)fCPfx}v%#]qYV#W]PJ(MgdPx&$XVvDSql803cUag$%Tkc3~UY'B-y|Rs%&!!TKo'ZanRl&'tT`1Tkc3]+u&qXTfW#(xorBXVvDk3k=wXZln%,d}YP$sd^R$jNi1{^Pq['/|{ku$]cow$U3d4{fdYv$"),
(rowData% "w5W&_#{G(x#[7-$x5#1o81$]7,/S:-=p82#g;?U#T:}#Q#z<.S#h;F:_>a#S#{<X$o$}Ce#g#kB`#T#YH'y#vFd#f#l6Z&M~7$.SJ[&BX<'>k=d$j#gKk$N~>`#T#^Na#S#XCa#S#_N`#T#lDd#f#bGe#g#XJ]&Ay:p#o#kKj$M!sd^R$d}YP$Q&;}nom6#ewPz#`cvm#//VxPU$$a]mh#[wc[#'-kq[e#%]qYV#W]PJ&?PSz^%&XVvDxorB_#W$wjqP/'Tkc3tT`1R#;a|ZT((!!i%k#itWT4,[wc[#k^g^#&k$y]io./tutQ$T]xS$j#4scP^*"),
(rowData% "w5k#R&{Gb#T#[7&0x5/&o8$2]71+S:;.p8#1g;U#DT:W#x#z<S#'h;8G_>x#M{<g$b$jB3b#WAy#N}Cc#S#kB4c#l6[#U&~7.%SJP#Z&X<@&k=b#i$gKDl$~>y#NtAx#MkDb#T#qOc#S#tHc#S#rOb#T#XJOY&y:s#m#kKCm$!a}RZ%Qh~W%*V'sjR`;#RbuR%|{ku$+4sRxY$$}ubp$xaXd$/(RW[o#%yZ~^$tutQ$=%VPTS%&uok{#fYhy#^$U#cWPX/'qTXj#bnTh#=Ms]qv'(mitW#^SqU#>`%iXb{2+Tkc3tT`1g#5}wUp),!!u#0_XZW+"),
(rowData% "w5w0yJ{GU:u4[7*8x5=*o8&<]7;1S:O6p8%;g;U/u,T:d3S<z<W8l*h;g*j.VAz3f3s?eAU'jB`([9WA{3g3}CV:t4kBa(]9l6Y0QK~74'SJw/XKX<o&u#k=[+s/gKm&h1l=eAU'b@dAV'kDU:u4qOV:t4tHV:t4rOU:u4XJv/WKy:e4o;kKl&i1!a}RZ%Qh~W%^+o^#ccptq(#RbuR%|{ku$5@mku|%$}ubp$xaXd$7,q|in$%yZ~^$tutQ$S#'kRig'&uok{#fYhy#j@^1muPhv%'qTXj#bnTh#p/W7XZofv$*XVvDxorBi/l8_mk[|$+Tkc3tT`1k-t'PwX]e#,!!g@g&cexjc%"),
(rowData% "w5PB#{G}%y+S:$!g;_#Z#T:l5{Az<8u#h;^#Y#_>dMu#{<7t#`>!$}CY'^#kB]0nCbEx$t$~CZ'_#uFGQ%cEy$u$YHu.z+vFHR%l6~A$SJPB#VC[0oCyL]0nCrHr2$SQ#s2#VJ~A&w:k5zAiKe.wAjKW?vAQ?eMv#|L[0oCXJ!#kKs2!VQ#r2$!muff&hZST&}Ew+ws`qP&%Tqzj%[ix|$$!Wl],&PVhX%|{ku$^4VCVmaTS&'{jTv$xaXd$G<kdww&(w~pd$tutQ$zM!}ygWr&)icd]$pZbo#!$Wl],,]qYV#Yh^DR+|DqU]_y%-XVvDU|y2a$f#}sjg..Tkc3!R$-knar+/!!m/x(ulozh#"),
(rowData% "w5b$/{GA^&g;-OT:c$0z<4d#h;.P#_>a#^#{<3e#r?o%g#`>`#_#VANDs?AJ}C!$bE,<~CY$JuF3>cE+;YH7(vF'5l6c$0SJb$/u:b$/TJc$0tAMCjDNDaG:)sHX#X&qOp#~%lD]#n#rOq#P&hR#|$`$e@|$`$iR#}$a$!oxyo#jdpc#S%l&ybT~=&Tkc3~UY'V$ARUY[-'!!@5{wTa%(~UY'Tkc3N(yfck&)Sql8XVvD_$u$PmoZ4*W]PJ]qYV#.m#{ccZ*,bnTh#ewPz#!$ehs&-pZbo#uok{#~#e#{XZd..tutQ$yZ~^$=$Rc[S%/xaXd$}ubp$=/{pdd%"),
(rowData% "w5U2~0{Gu.WIg;i%x.T:i5}/z<o-b-h;h%y._>i3^&{<n-c-r?T9w?`>h3_&VA]&T-s?U,}%bE?s&~Cd<b$uF|$o%cE@r&YH|([$vF}$n%t:h5|/SJi5}/a@|.tC]N}.uCtA[&S-jD]&T-kDX8p*gR#Y+gL_N|.tChR#Z+fLtHv'eKUQ#b%R#q6V2P1XJh5|/VQ#c%Q#!k^g^#fx]Q#`%WX#Tud}|'&!!R9T#TlRbk$'~UY'Tkc3V*g#ParwI(Sql8XVvDy'T){kTeP#)W]PJ]qYV#k'VDVs^iu%*[wc[#a]mh#x'R1Pn}gt#-tutQ$yZ~^$S=a$Rj{Y~$.xaXd$}ubp$^$S#_wUx./|{ku$RbuR%~%z'e^^QF"),
(rowData% "w5k#R&{G`#R#[7&0x5/&o8$2]71+S:;.p8#1g;U#DT:W#x#z<S#'h;8G_>~#3{<g$b$r?Mj#`>P$4}Ca#Q#kBNk#l6[#U&~7.%SJP#Z&X<@&k=b#i$gKDl$b@Nk#WCMj#kD`#R#qOa#Q#WJOY&x:s#m#jKCm$uHa#Q#sO`#R#!a}RZ%Qh~W%,T'kakR;#RbuR%|{ku$+4sRxY$$}ubp$xaXd$/(RW[o#%yZ~^$tutQ$=%VPTS%&uok{#fYhy#^$U#cWPX/'qTXj#bnTh#=Ms]qv'(mitW#^SqU#8t$V[eS0)i}aFYh^DR#W#kzyt),!!_$:y[hw-"),
(rowData% "w5S$,x5f#(z<^#/h;T$v%_>GG{<_#0r?-M`>HHVAP#j#s?.NjB@9WA!F}Ce#&kB?JbEa#2~CW#FuF,R%cE`#1W<S$w%SJT$v%sAOFVC!1]NP#5`GM[$n6N]$o6m$l$VJS$w%TQ#9Y#bGDEUQ#:Z#rO[#5mD-IsO]#6aNO6!w~pd$ScRY$S$,cpnm,#w~pd$rjgW$f#(cdig)']qYV#hTkKFU&wP{T7(XVvDdiW:89evmi%)Tkc3`}s(<'ccrw$*!!]#=sT|f(+`}s(Tkc3@.P{fj%,diW:XVvDFN]Wa[(-hTkK]qYV#*V#Pk}t'.lo}]#a]mh#U#q$oYbv0"),
(rowData% "w5[#O{Go#S%g;4`#T:]#P#z<a#^#h;3a#_>_&4{<`#_#r?]#:`>`#LVAJX#s?p#+jBIJWAU#K}C'BkBx#%bEI6~C)Al6]#P#SJ[#Ou:[#OTJ]#P#~>|$^#b@6/^Ni$m#uA.-XC]$y#_Nh$l#YC8n$lD0!rOEo$PFJ5uHn#T%sOFn$!k^g^#lo}]#4S&]gdx5&!!o#1{ccg*'U|y2Tkc3N$Zy}`&(Yh^DXVvD}$q#qa[~0)^SqU#]qYV#%e#VXZb)*bnTh#a]mh#GNTa`c(+fYhy#ewPz#~##_ho{*,d}YP$sd^R$~#>P|nr,-himb$w~pd$Q#-g]Pi'")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo160
