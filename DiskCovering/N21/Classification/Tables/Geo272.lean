import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo272
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "/-aw^hx:^e}ns8TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$TiSRY)f&v&!#$%&'()d#f#h#j#l#*o#T4T4T4T4+,") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "--TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8r%S&T&!#$%&d#f#h#j#'(d#)d#g5g5g5*+,x2") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "',TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8h#x#!#d#$%d#&d#'d#(d#)d#*+j5i#l#o#r#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "(,~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6Z$!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+Z4l#o#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "/1aw^hx:^e}ns8TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$TiSRY)_]`xT$Y[`xT$k[`xT$|[`xT$f&v&!#$%&'()d#f#h#j#l#*o#T4T4T4+_1,f#-d#.d#c?/0") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% ")-mX`xT$~X`xT$aY`xT$YjSRY)pkSRY)|wxTf6TZ`xT$fZ`xT$wZ`xT$TiSRY)l$!#$%d#f#h#&'d#{/{/{/()*d#f#+l#s+s+,}9") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "$,~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#t#w#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ",,TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$R^`xT$^e}ns8q%!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+Z4l#o#") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "$-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6D!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% ")-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3l$!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#") (by decide +kernel)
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
def ts : List Trace := [path0,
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
def db : List (List Row) := [(rowData% "w58#{G#*g;G]$T:7$z<5Dh;;'_>-Z#{<W$Y#r?|#,`>.Y#bE>`$~C}#+uF29cEJ*YH$)vFX$R#l67$SJ8#u:8#TJ7$Y<c#U$l=m$8hK~%o#c@}#+_N|#,lD|#,`N}#+PFf#X$cGh$9VQ#P&n#lKP&n#WQ#~%o#!muff&hZST&6(]zrZ$&PVhX%|{ku$^#_$owxR/'{jTv$xaXd$O>cuXt'(w~pd$tutQ$d$!iWyQ.)sd^R$pZbo#p#O_qrr+-XVvDU|y2k$j$crS{3.Tkc3!Z#1mho[(/!!Z$JmS}b-"),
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
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo272
