import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo112
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "-3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$S&!#$%&'()d#f#h#j#l#n#p#*+d#,d#-h#Z?Z?./0o9e#g#1j#V-V-aMVMVMVM2kF") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ")3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8VVZfo3l$_xxTf6_]`xT$p]`xT$!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-d#.h#PBPBPBPBPB/l<q#t#0PB1u#2d#}G") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "-1TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$S&!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=,-.w=e#g#/j#V-V-}KsK0") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "/1TiSRY)TZ`xT$|jSRY)|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$v&!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=,-.w=e#g#/j#V-V-}KsK0") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "+4TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6~$`%a%!#$%&'d#f#h#j#l#()d#*d#+d#,d#-./g5e#g#0n#V-V-V-sKsKsK123{2z#") (by decide +kernel)
def fs : List Pattern := [[[11,12,19],[12,13,0],[0,14,19],[14,3,20],[15,6,20]],
[[0,1,14],[5,6,16],[10,11,12],[12,13,0],[14,15,16]],
[[2,3,14],[12,13,0],[0,14,19],[8,18,20],[11,19,20]],
[[2,3,14],[6,7,16],[11,12,13],[0,14,20],[15,16,20]],
[[0,1,14],[11,12,13],[14,3,15],[15,5,20],[16,8,20]],
[[0,1,14],[2,3,14],[8,9,18],[12,13,0],[14,16,18]],
[[0,1,14],[7,8,16],[10,11,12],[14,3,15],[5,16,15]],
[[2,3,14],[5,6,16],[11,13,20],[0,14,20],[14,15,16]],
[[0,1,14],[2,3,14],[7,8,17],[12,13,0],[19,14,17]],
[[0,1,14],[2,3,14],[11,13,19],[5,16,20],[19,14,20]],
[[0,1,14],[2,3,14],[12,0,19],[7,17,20],[14,20,19]],
[[1,2,14],[4,5,16],[8,9,18],[12,13,0],[14,16,18]],
[[1,2,14],[4,5,16],[9,10,19],[12,13,0],[14,16,19]],
[[1,2,14],[3,4,15],[8,9,18],[12,13,0],[14,15,18]],
[[1,2,14],[3,4,15],[9,10,19],[12,13,0],[14,15,19]],
[[1,2,14],[4,5,16],[10,11,19],[12,13,0],[14,16,19]]]
def ts : List Trace := [path0,
path1,
DiskCover.Shared.path3,
DiskCover.Shared.path4,
path2,
DiskCover.Shared.path5,
path3,
DiskCover.Shared.path6,
path4,
DiskCover.Shared.path7,
DiskCover.Shared.path5,
DiskCover.Shared.path8,
DiskCover.Shared.path9,
DiskCover.Shared.path8,
DiskCover.Shared.path10,
DiskCover.Shared.path8]
def db : List (List Row) := [(rowData% "w5!#[7<&x5+Z%o862]7;%S:b$c$p851g;!$T:9&z<!$h;!#_>#!{<!#r?M0`>7^&VAG+s?N/jB99WAH,}C)=kB::bEV$z#~C*>uFX#5cE2P#zEf$LQQ#g$K_GW#6m6X#5n6Mr$UJe%w#SQ#f$LVJd%v#w:{$f$gR#:_&Q?:_&hR#9^&!X]_|%`T]`%!#Wl],#Tqzj%~[q^%2_%w}[s2$PVhX%zp^{$'.]zSf#%{jTv$vUzi$v$R$Ppsk3&m}vn$rjgW$9(anml$(ewPz#jdpc###kTh/)a]mh#[wc[#d#~%gf``7*]qYV#W]PJ(9Tpeo$+XVvDSql80/ZitU$,Tkc3~UY'2%ie[t#-!!_$^#y[hw-.~UY'Tkc3i#<TmXX*"),
(rowData% "w5v$w#{G3S#[7W3u+x5S?|0o8n-P+]7x%l6S:p0s#p8o-~*g;l/U(T:q0r#z<^$b6h;m/V(_>k&p+{<R,R&r?k$h+`>VAT:VAm*b*s?j$i+jBX/Y%WAl*c*}Cc3_5kBW/Z%uF^%m%YH4T#vFj&P%l6c8t.~7R7w,SJdM}#k=r)a2}>pEb0yLeM|#jDb3^5`Gc3_5aGh+z;o6i+{;WJeM|#|LdM}#!m}vn$rjgW$Y%DR|my1#icd]$tutQ$[P#W'wRs|U'$ewPz#pZbo#h1l-wlkZV$%a]mh#lo}]#Q%[)]|ZzI&]qYV#hTkKT#x)PR_]J'XVvDdiW:_-[0whfZP$(Tkc3`}s(m0n'Xk[cr#)!!qCk0RTUTt%*`}s(Tkc3R(V#VySq?+diW:XVvDk&X'{qamD,hTkK]qYV#Z&i8Ph`Th$.jdpc#ewPz#^%m%eblm9/z[[e#uok{#W&T&qld]>"),
(rowData% "[7(@x5Y%@o89<]7'?S:9$p8#9g;b#6T:0n%z<[#/h;c#5_>GG{<]#0r?-O`>HHVAw%~#s?.P#jB&%WA&(}C(#kB%&bE2@~C'$uFNV#cEY#P%b9<#t:,m%SJEj%_GMU#m6NV#n6]$t#UJFk%SQ#Q%t#uAz%y#gR#{%x#~EJn%UQ#R%u#hR#z%y##m}vn$himb$S%_#Xjrz2$icd]$d}YP$?%eQq_%%ewPz#`cvm#;7PVpq%&a]mh#[wc[#S#Y%_[|}2']qYV#W]PJ(Cqwut%(XVvDSql869uknd%)Tkc3~UY'<)ZY||$*!!T&OZer~6+!Tkc3*$]rmJ,^rf.XVvD$$oia/-b^y?]qYV#,Bqzhh%.fx]Q#k^g^#-V&]{py6"),
(rowData% "w5ZLf+{Gg%o'[7&'x5.,o8*!]7%(S:&$p8#&g;s*o%T:t+k/z<w'P*h;r*n%_>r+c1{<v'~)r?l'w%`>n'v&VAd'e(s?z-v4jBW)i$WAe'd(}Cr(`#kBX)h$bEf%n'~Cs(a#b9'%t:q+l/SJj+q/}>c1j,a@i3P1yLzBd&|Eg%o'rHf%n'o6fL]+VJk+p/gR#{Be&|L{Be&hR#zBd&!!!qOv%RynrT'#!Tkc32&ie[t#$^rf.XVvD&(w}i@%b^y?]qYV#$(uUj@&fx]Q#k^g^#Q#Z3_h^Rz#'jdpc#oxyo#z$a&eabc<(n~Su#sd^R$j1c)c}s|y#)rjgW$w~pd$[-OuuaR[#*vUzi${jTv$`3b.ssbl`$+zp^{$PVhX%r#z%gVUm7,~[q^%Tqzj%6x%Xw{n5-SwTp%X]_|%]%^&wvU[="),
(rowData% "w5q%}#{GGa#[72,x5-4o842]7=(S:9P#p831g;#Z#T:r$;z<z$4h;$Y#_>10{<9Or?5&`>2/VA1;s?6%jBS#Q#WAy%|#}C1[#kBT#R#bEH`#~C2]#l6d%`$~7.1SJX%q${EGa#qHH`#UJW%p$v:]%5hK%V%iK&U%m=e%>gR#h%i$vAh%i$hR#i%h$!c^Xr%SwTp%y$_%si_s7#Tqzj%~[q^%&>e}{S%$PVhX%zp^{$+8uQvn$%{jTv$vUzi$K@]rgo'&w~pd$himb$t$@wopo0'sd^R$d}YP$x$G]x~_1(ewPz#`cvm#IAX}Xm')a]mh#[wc[#%+_a]X#*]qYV#W]PJ&?PSz^%+XVvDxorBu$~${lwc6,Tkc3tT`1D+g{jw%-!!X#%g{bQ("),
(rowData% "[7U(T*x5Y5v#o8`+e&]7t([+S:U%%p8`#p&g;`#4T:[&~;z<U#-h;a#3_>??{<V#.r?'9`>@@VAP9l+s?(:jBg+j#WAP&]'}C],r(kBq&{5bEe.'~C[,s(uFR+a1cEd.(l6X,h/~7{.X#SJS9a.c9q,.u:c)T<TJS4`<tA~<a&WCW0`4pOXKP0aGQ+`1o6R+a1WJXKP0rOWK~/#m}vn$rjgW$`;](yRXbs$$icd]$n~Su#U2v&}msft#%ewPz#jdpc#f&t&X~soA&a]mh#fx]Q#l'l;V]Xxs$']qYV#b^y?,?{mr_%(XVvD^rf.83y~o|$)Tkc3!:(wal}#*!!V9S+atlvk$+!Tkc3g/q%cwwZh#,^rf.XVvD}0X/VWfeT$-b^y?]qYV#X$m(cWxnC.fx]Q#a]mh#b%g1ufQpo#"),
(rowData% "w5_&5{G3e#[78!x5!:o8<&]778S:&Z#p8;%g;BT#T:n$R#z<S$}#h;AS#_>):{<Q#?r??,`>*9VA7+s?,5jBn#/WA_$p%}CIb#kBo#0YH4d#vFJc#l6^&%~7!7SJ_&<a@6,sAv#{%yLc#U&jDJc#`GIb#VJ^&;w:k$[$iKs#w$n=V%^#|Lb#V&jKr#v$!wpVV&hZST&{%P#wWo{5#iTy}%dooq%8:evmi%$eifl%`T]`%&<}aky$%a}RZ%[ix|$7V#yU`W(&]cow$|{ku$|#V$VePx0'Xw[f$xaXd$t$JcmX}0(yZ~^$tutQ$Y#'wwXW()uok{#pZbo#7/oSVw$*qTXj#lo}]#-?uVuh%+mitW#^SqU#@~%TX_[6,i}aFYh^DFS#V}Wu(/!!]##sT|f("),
(rowData% "w5P=Z;{G|#R*[7D$x55P#o84Z#]7C#S:'Fp8?!g;X#w*T:z7'z<Y+e)h;W#v*_>[(@{<Ob(r?Y-a%`>T$x<VA[,h$s?Z-`%jBv(n(WA],i$}C[$^*kBw(o(bET.|,~C]$_*b9.Y#t:R8?SJ^8y#k=Z,Q#}>X&Z<yLb0W;|ES.},rH}#Q*fR#V,z$o6j<Y<VJqF_9gR#U,{$WJb0W;|Lc0X;!X]_|%SwTp%R;]CapUWk&#yoQu%~[q^%0R#ZjmZ'$uTnc%zp^{$1X#a|Yy'%qiZQ%vUzi$EFPie`'&m}vn$himb$r6q*ecjhf$'icd]$d}YP$b,b#iWczV#(ewPz#`cvm#[)r']P`qP#)a]mh#[wc[#U+h9]Zd`t$*]qYV#W]PJNx'qnoP@+XVvDSql8e%U&cWXU=,Tkc3~UY'k&n#TQ|g:-!!a0n$Pn_ql#"),
(rowData% "w5!$[7j&s-x5f/{'o8v*V,]7d+l'S:r(i$p8d%j'g;W+s'T:Y&U6z<d,#h;X+r'_>n*h'{<e,$r?T%x1`>o*i'VAs%v&s?})o#jB,IWAR>g-}C_$[$kB+JbEg&S#~C^$]$uFy)i*cEf&T#l6m'f0~7P0U(SJl5m6c9].j&u:},m3TJY9Q/b@Q-Z0tAtAn(^NwLj)aGx)h*o6y)i*WJwLj)`NvLk)!PVhX%W}ek$!$ehs&#qiZQ%vUzi$Q4o3]|TXo$$m}vn$rjgW$[4i&yWvQ~#%icd]$n~Su#W,Q%qlvbU#&ewPz#jdpc#b/b0PtnUS$'a]mh#fx]Q#[#t'a^{m>(]qYV#b^y?u#f'VpWy=)XVvD^rf.s-`,u_rrn#*Tkc3!q-W%Zg}Q_#+!!]>m,sazWW%,!Tkc3T$b#seUm'-^rf.XVvDX$X#o{rp,.b^y?]qYV#c%m+uXTzR#"),
(rowData% "w50T${G~#o#[7$*x5+!o8)0]7/)S:)&p8%)g;I@T:G~#z<j#W#h;J?_>G){<k#W%r?97`>H*VA);s?:8jB*=WA*<}C<;kB)>bEe%c$~C;<l6%S$~7.!SJ)T$c9.'u:P#{#TJ[#t#|Ed%b$rHP$n#SQ#e#R&m=!a&gR#!`&UQ#d#Q&WJe#/hR#!a&!PVhX%zp^{$p#s%]pSq6#qiZQ%vUzi$)*ZPjX#$m}vn$rjgW$7(Zbcb$%icd]$n~Su#-%kTh_#&ewPz#`cvm#p#`#Tbi{,'a]mh#[wc[#Av#w|Sx+(]qYV#W]PJD`%]c_T3)XVvDSql80/ZitU$*Tkc3~UY'2%ie[t#+!!2#PrXu#,~UY'Tkc34$_yyw#-Sql8XVvDy$}$quvd6"),
(rowData% "[7dW#qp#x5S[&^2o8jQ$RO]7nLpx#S:UY#~'p8~#hY#g;vy#}(T:]R#b}%z<[k#nGh;wy#|(_>fKtc#{<]k#oGr?Vc$S_$`>gKuc#VADp$s?yQ)qr#jB](U(WACq$}Ca-t$kB[(V(bEk/T&~C`-u$uFbJkd'cEj/S&l6aU#vm#~7TT$P*SJdY%we#c9kS$g,u:y(cT&TJdZ$x_&`GcJjd'n6sU%V~#SQ#UP&ee%c@~d+c<gR#Pe+b<WJyd'Ry$hR#~d+c<UQ#VP&de%#m}vn$rjgW$hc'c`#uR|Q|<$icd]$n~Su#Y}$nJk~RR}0%ewPz#jdpc#U[#h`#wai`w*&a]mh#fx]Q#jHdv%an[cz4']qYV#b^y?k0lNPRpU|&(XVvD^rf.u@U=sw^k_&)Tkc3!m^%^Kqt[s{2*!!mR)Pp#ubbf[F+!Tkc3i'd%PRgg1,^rf.XVvDT'a%iRwq=-b^y?]qYV#Z$y(kgYzD.fx]Q#a]mh#|W#g`'uWoge<"),
(rowData% "[7h'];x5^##o8h$i(]7S&%S:?P-p8r1z(g;~0s(T:@~,z<b)3h;*d)_>v,'{<q)U0r?|*v'`>w,(VAs%~2s?}*w'jBu%z&WA_*m#}C*;kBk<s,bE:9~C)<uF_#$cE9:~7m+W;b9]44SJx=u:X<w0Bk=/i0yLh0Y1tAQ.c1WC`@v'pOcLj+aG^##o6_#$WJy=t:|Li0Z1rObLk+#uTnc%zp^{$v(Z;Tgdes$$qiZQ%vUzi$l(e(XZPmN%m}vn$rjgW$b2T&s[cqt#&icd]$n~Su#`0[&cgzck#'ewPz#jdpc#Y)v)VfZfU#(a]mh#fx]Q#U%[0cgaoi#)]qYV#b^y?y#p'w]QP?*XVvD^rf.q.W-TlRwt#+Tkc3!T.^%Z}STa#,!!s<X,Xr_a~$-!Tkc32$qnQo#.^rf.XVvDF<iqgg&"),
(rowData% "[7k(k1x5Q$T#o8Z#a(]7`%k#S:i&R,p8v0$g;d0s0T:h&Q,z<b*_%h;r&Y)_>d,_({<j%b7r?x-+`>e,^(VAv+f(s?y-,jBo&^5WAw+g(}Cy%Q'kBR+k#bE,E~C}9w+uFR$S#cE+F~7Y%U3b9m/b(SJb,i9X<X5h)k=}-T4yLUAj,WCp/s3jDv=t&SQ#iK|.aGQ$T#o6R$S#WJc,h9|LVAk,UQ#hK}.#yoQu%~[q^%i&o2{i~dv#$uTnc%zp^{$U${)TbunI%qiZQ%vUzi$^,T,m[Wuh#&m}vn$rjgW$|4q&PQ_hR$'icd]$n~Su#U/z%ouX_e#(ewPz#jdpc#~/S1wyllW$)a]mh#fx]Q#d#h(PWs_B*]qYV#b^y?R$[(VlZyA+XVvD^rf.g0v.g]cjQ$,Tkc3!{.f%Rj`Ze#-!!X:R+g{WXq$.!Tkc3w#/uS`^)"),
(rowData% "[7-w#x5+!o8+<]71#S:O]#p8[#Ag;?0T:1=z<I:h;'j#_>O#{<J9r?G;`>P#$VA6p#s?H<jB45WAH(}C!#kBk$NbE&%~C!$uF,!cE%&~7>t#b9g#(SJS$o#u:a#?X<F]#gKU$=tA[#k#WC|$9pOZ&Q#aG+!o6,!WJT$n#jKV$>rOY&R##uTnc%zp^{$7w#seSU+$qiZQ%vUzi$;:]rdp%%m}vn$rjgW$[$<Xta]-&icd]$n~Su#O/ot]R''ewPz#jdpc#OQ#o[~|((a]mh#fx]Q#';Xzou$)]qYV#b^y?*9VhXo$*XVvD^rf.]#U#uw|W*+Tkc3!Z#/wRbX(,!!k$LouVX/-!Tkc3&#aog..^rf.XVvD(&P[{B"),
(rowData% "[7+o#x5U#/o85<]7?1S:[#@p8M^#g;1$T:)=z<)$h;)r#_>'#{<*#r?%%`>($VA!%s?&&jBi$MWA!&}CH)kB48bEH;~C8s#uFV#0cEG<~7J^#b9c#DSJ[$<u:e##X<:q#gK|#n#WCz$8jD^#j#SQ#Z&T#aGU#/o6V#0WJ]$;jK}#o#UQ#Y&S##qiZQ%vUzi$`#a#]uqX+$m}vn$rjgW$S#,_um]'%icd]$n~Su#Y$?wTzW-&ewPz#jdpc#9;TUSr%'a]mh#fx]Q#1p#khd`*(]qYV#b^y?$%yp]6)XVvD^rf.$#oia/*Tkc3!&!Zfq3+!!i$IiYy|.,!Tkc3Z#0wRbX(-^rf.XVvD_#X#eb_f*.b^y?]qYV#0Jmejd&"),
(rowData% "[7Bi#x5W#2o8!D]7C!S:!T#p8h#Cg;l#>T:!S#z<3!h;+?_>'${<5f$r?%#`>(#VA##s?&$jB!#WA$$}Cm$Q#kB!$bEH)~C48uFX#1cE4s#~7$h#b9i#!SJj#i#X<w#$k=Hg$yLn$h$jD~$<|EY#j#SQ#Z&P#aGW#2o6X#1WJk#h#|Lo$i$UQ#Y&O#uTnc%zp^{$7y#k}h^+$qiZQ%vUzi$CDg]vQ'%m}vn$rjgW$h#2sj`h)&icd]$n~Su#l#7}siU*'ewPz#jdpc#=?_af_&(a]mh#fx]Q#;d$a[XR.)]qYV#b^y?$%yp]6*XVvD^rf.$!mZ~&+Tkc3!$!mZx*,!!m$Oubdc/-!Tkc3Z#0wRbX(.^rf.XVvDk#c#{pnU,")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo112
