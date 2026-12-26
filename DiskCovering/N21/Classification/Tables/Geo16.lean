import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo16
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "--eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8S&!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "*0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6m$}$!#$%&'()d#f#h#j#l#n#p#*+d#,d#-d#m@m@m@m@m@m@./f8") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "(.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#(d#)*+q2e#g#,j#V-V-w@m@-i?t#w#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "--~X`xT$aY`xT$rY`xT$Twdcc&Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "'.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$x#!#d#$%d#&d#'d#(d#)*+g5e#g#,j#V-V-w@-z@s#v#y#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "%-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fwdcc&k[`xT$|[`xT$_]`xT$|wxTf6U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ")3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3l$|wxTf6|[`xT$_]`xT$R^`xT$^e}ns8|xdcc&!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,]4n#-]8.q#/d#01PBe#2y#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "+0mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)`%!#$%&'d#f#h#j#l#()d#*d#]8]8]8+,-]8e#g#.m#V-V-cFXF/~@w#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "#0mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$|wxTf63Y[`xT$k[`xT$|[`xT$YjSRY)!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#t#w#,-.i.e#g#/~#V-V-") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% ".0~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6yVZfo3e&!#$%&'()*+,d#f#h#j#l#n#p#r#t#v#-m@.m@m@m@m@m@m@m@m@/") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% ")1mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8l$m$Y[`xT$|xdcc&k[`xT$!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,-./h8q#e#0h#") (by decide +kernel)
def fs : List Pattern := [[[0,1,14],[3,4,14],[6,7,16],[14,15,16]],
[[0,1,14],[3,4,14],[8,9,17],[14,15,17]],
[[0,1,14],[3,4,14],[10,11,18],[14,15,18]],
[[2,3,15],[6,7,17],[11,13,20],[20,15,17]],
[[2,3,14],[9,11,19],[0,14,20],[19,13,20]],
[[0,1,14],[12,13,0],[4,6,15],[14,3,15]],
[[2,3,14],[8,9,18],[18,12,20],[0,14,20]],
[[5,7,17],[11,13,19],[10,19,18],[8,18,17]],
[[3,4,15],[9,10,11],[11,13,19],[14,15,19]],
[[5,6,15],[11,12,13],[0,14,19],[3,15,19]],
[[0,1,14],[9,10,11],[14,3,20],[15,6,20]],
[[0,1,14],[5,6,15],[14,3,15],[11,18,13]],
[[0,1,14],[5,6,15],[14,3,15],[9,17,11]],
[[3,4,15],[8,9,16],[11,12,13],[15,6,16]],
[[1,2,14],[4,5,16],[12,0,14],[14,15,16]],
[[7,8,18],[13,0,20],[9,11,18],[18,19,20]]]
def ts : List Trace := [DiskCover.Shared.path14,
path0,
DiskCover.Shared.path0,
path1,
path2,
path3,
path4,
path5,
path6,
DiskCover.Shared.path15,
DiskCover.Shared.path16,
DiskCover.Shared.path17,
path7,
path8,
path9,
path10]
def db : List (List Row) := [(rowData% "w5R&j#{G*Bz<D0h;Km#_>(V#{<C/r?->`>;+VA-Z#s?d$j#jBEHWA.Y#}CM0kBFGbEI+~CN/uF;;cEJ,YH)AvF<<l6Q&k#SJR&j#X<Ll#TJKm#~>6Kb@q$NzLU%#VJU%#{LV%$!!!Z&ImYjo7'vpwR#k^g^#){#R|hr+(z[[e#oxyo#=H_SjX')~vnv#sd^R$G4so`m&*ScRY$w~pd$p$1V~yr/+W}ek${jTv$93ZSS_%,[ix|$PVhX%)9wx`s$-`T]`%Tqzj%&9Txqo$.dooq%X]_|%01sus_$/hZST&]wq_&4'}f_S$"),
(rowData% "w5N]&{G)$z<5P#h;`%d#_>K>{<6Or?U#$`>L=VAKx#s?V##jB!IWAL-}C'7kBc$*bE!%~C(8uF&%cE!&YH*#vF%&l6M[&SJN]&X<a%e#TJ`%d#tA!V$WCb$B^Nc$v$VJc$v$_Nb$w$!Tqzj%`T]`%F_&is~~7'icd]$tutQ$t%5Vb`^5(ewPz#pZbo#73cQ}T%)a]mh#lo}]#+;u~gR%*]qYV#hTkK,z#RoRr++XVvDdiW:LU#a|Za),Tkc3`}s(]$/elwu,-!!(4atv@.`}s(Tkc3&!Zfq3/diW:XVvD&$ur|4"),
(rowData% "w5^$V#{G1Ez</%h;V#Y&_>)){<0&r?#+`>**VA(;s?$,jB:9WA'<}C_$V#kB9:bE<:~C3@uFD:cE^#FYH2FvFC9l6_$U#SJ^$V#X<U#Z&TJV#Y&jDz#t#|ED^#pOX#T%VJX#T%qOW#S%!w~pd$ScRY$n$2yPnh/']qYV#hTkKH^&kkr~7(XVvDdiW:(%P[{B)Tkc3`}s((#ogtA*!!*1gaTK+`}s(Tkc34$_yyw#,diW:XVvDu#o#owqx--hTkK]qYV#*X#{~ZP(.lo}]#a]mh#;_#grpX)/pZbo#ewPz#3.mqga$"),
(rowData% "w5>X#{Gj$D[7'c#x5=W#o8d$B]7(b#S:Q#)p8#Q#g;b#$T:L^$z<W#Ah;c##_>2~#{<X#Br?49`>N*s?c$T#bET#a%b9g$2t:(g$fKl$v$}>^#w#a@t$;]NT&[#|ES#`%rHk$CfR#f#T&gR#g#S&iKm$w$_NS&]#!qiZQ%vUzi$|#{#_]Y[/#m}vn$rjgW$C,m]qo%$icd]$n~Su#^$AXm_n-%ewPz#jdpc#S#Y#P^sw)&a]mh#fx]Q#7[$PTRW-']qYV#b^y?,CcRop%(XVvD^rf.i#^#i]|n+)Tkc3!a#1gjVy(*!!c$T#VeR^.-b^y?]qYV#T#a%cTYQ3"),
(rowData% "w5`%N{Gn$l$[7#$x5#%o8%!]7$#S:##p8$#g;p#n#T:u%v#z<=Y$h;q#o#_>@^${<>Z$r?s#p#`>?_$VAc$;s?r#q#jBa$o%WAb$<b9$$t:r%y#SJq%z#VC`$n%RQ#a$o%n6c%IUJp%{#fR#0Q#TQ#`$n%sHo$m$gR#/R#!sd^R$tutQ$~'n#_Rf}A#ewPz#pZbo#%#Pbn7$a]mh#lo}]###ssa.%]qYV#hTkK!%TRn5&XVvDYh^DT$f%az{v6'Tkc3U|y2T#;}WT^((!!]#%sT|f()U|y2Tkc3T#>u}^c(*Yh^DXVvD@V#ej`q(+^SqU#]qYV##Z&{Wgo7"),
(rowData% "[7Pb$oj#x5bW$ak(o8}u#]u#]7x{$_-S:|P#ue%p8|u#[u#g;[x$i}$T:zk%f}$r?Wv%mX#`>Rn#[_+VAv_%`Gs?Xv%lX#jBnW$UU$WAw_%aG}CWDvr$kBoW$VU$bEgNhd%~CXDwr$uFaj*xh$cEfNid%l6|b(fR&~7y;|u#SJTw'ex'_G`j*yh$m6aj*xh$Y<]x$h}$~>Qn#]_+hKYZ#r`(VJSw'dx'w:yl&^8iKZZ#s`(#V|Xe%~[q^%m+PV*T]i`kK$RbuR%zp^{$zU#kQ${~Y|y-%}ubp$vUzi$zv$io#aQdps2&yZ~^$rjgW$We($iYuyzB)a]mh#YlUb#UX$nU*aR{m_K*]qYV#UQrOa8|~#avm[Y,+XVvDQf_>XW#t^#clvQr*,Tkc3|yz,gd#p>Zr~m{)-!!oq#pA{{TQu*.|yz,Tkc3yk)oKsj^v{E"),
(rowData% "w5d$G{G6C[77&x5&Oo833]78%S:!7p84!g;3^#T:m%6z<0S#h;4_#_>HE{</T#r?X#-`>GFVAw#}%s?W#.YH5DvFS%p#b9!4t:l%$SJm%5sAv#|%oOw#}%pOv#|%`GT%q#fR#[#]$o6a$w#VJl%6gR#]#[$!oxyo#pZbo#~#j#oyR{.#a]mh#lo}]#3Ku_[Q'$]qYV#hTkK&7Vdee$%XVvDdiW:47mSpU%&Tkc3U|y2Z%ImSbh2'!!B,Rebk%(U|y2Tkc3:0_~qT%)Yh^DXVvD2:iUpY%*^SqU#]qYV#@Z&kc[k7/xaXd$w~pd$h%M_S^s4"),
(rowData% "w5b$;{G}$Y%[7n#l#x5c$<o89~#]7o#m#S:<Q$p8:P$g;u#r#T:;R$z<X&]#h;t#s#VA<R$s?~#8jB4g#WAx#=}C`#i#kB3f#bE|#>~C9S$j=W&[#`@P$7[NX$s#{E}#=qH|$Z%RQ#P#l$jDy#<SQ#Om$pOIW%uA_#d#qOJX%_NW$r#!]qYV#UQrO<t%_dSa5#XVvDQf_>DQ#qf`i($Tkc3|yz,V#3]YTQ(%!!T##Zswk'&|yz,Tkc3Z#0wRbX('Qf_>XVvDc$P%Ti~d5*jdpc#qTXj#d#i$TZdv0+n~Su#uok{#f#JwY[t*,rjgW$yZ~^$r#$Xpzx*-vUzi$}ubp$f$f#RbUs0"),
(rowData% "w5,c#{G`%$[7;_#x5+b#o8W#H]7<^#S:z#Kp8X#Gg;=IT:HAz<Q#Oh;c%h#_>/S#{<R#P#r?,I`>0T#VAJGs?+JjBe$FWAIHbE9X$cE-P#t:T#m#W<t$c$fKq#~%VCd$E{Ee$F|En#|%rHa%#SQ#p#P&iKp#P&TQ#q#~%!m}vn$xaXd$U%e#w{sd3#icd]$tutQ$E%VUl~%$ewPz#pZbo#=7wWuz%%a]mh#lo}]#Cr#iPVk+&]qYV#hTkK,j#ZrcP*'XVvDdiW:a$h$o^XX3(Tkc3`}s(D%Pi{g%)!!:,iS^p$*`}s(Tkc3@$}[PP%+diW:XVvDk#m#ycvU--fx]Q#a]mh#9X${t^s,.vpwR#qTXj#-P#g^a~&"),
(rowData% "w5/]&{G[#%[7&.x59!o8#0]7%-S:d#1p8$/g;1.T:KY#z<9)h;2-_>)3{<0+r?IG`>k%z#VA-Is?JHjB,CWA.J}C>=kB+DbE]#&~C=>j=,4|>b%_$fKX%p${E[#%qH]#&n6H[&SQ#G]&w:a$k#iKW%q$TQ#H[&!PVhX%zp^{$j#X&{~bY8#{jTv$vUzi$5.gylh$$w~pd$rjgW$'$o|n?%sd^R$n~Su#b#?Pc`s)&ewPz#`cvm#[#MqqV})'a]mh#[wc[#)5oqia$(]qYV#W]PJ(=}i~T%)XVvDSql8q$r$gh}P5*Tkc3~UY'>#aQWv$+!!8(cgPf$,~UY'Tkc34(}f_S$-Sql8XVvD@BXwgs&"),
(rowData% "w5m%{#{GIH[7.,x5+4o82.]77*S:MZ#p81-g;$0T:b#2z<%.h;#/_>7!{<&-r?U#4`>1[&VAQ#+s?V#3jB;IWAR#,uF,IcE<JYHJGvF+Jl6b%^$~7,3SJX%q$VC<J{E;IUJW%p$v:a$j#fR#H]&P?H]&gR#G[&!iTy}%dooq%s$s$Vs|U5#eifl%`T]`%$>kurP%$a}RZ%[ix|$'6mvf[$%]cow$W}ek$^#NmZzT*&}ubp$xaXd$`#@cw]j)'yZ~^$tutQ$'#o|n?(uok{#pZbo#3-mqga$)qTXj#lo}]#f#x%_[ko6*mitW#hTkK&=e}{S%+i}aFdiW:8?Z|_S&.!!F!_m{P&/~UY'Tkc3@$}[PP%"),
(rowData% "w5i%`${G8D[72)x5.4o84)]7%<S:B_#p83*g;6(T:9c#z<(:h;5'_>+6{<1'r?+]#`>t%|#VACJs?,[#jBM2WADI}CI)kBN1bE7C~CJ*l6t%}#~7-3SJR&j#k=,3}>P&i#gKY&U#UJQ&k#v:)p$hKZ&V#}E8DsH7C!!!P&l#}[Xj6#~UY'Tkc3>,oZP]%$Sql8XVvD04cUag$%W]PJ]qYV#0g#eh`j)&fx]Q#k^g^#%i#gPmp)'jdpc#oxyo#/4Xmbf$(n~Su#sd^R$;0mtgY%)rjgW$w~pd$~%AXtZT6*vUzi${jTv$93}Zq]%+zp^{$PVhX%+9eilw$,~[q^%Tqzj%&9m`en$-SwTp%X]_|%4;Vq^e%"),
(rowData% "w5'Z&{GY#5[7%4x55!o8%6]733S:d#-p8&5g;1.T:GW#z<9)h;2-_>+3{<0+r?IG`>s%~#VA+Is?JHjB<KWA,JuFT#+cE;LYHZ#6vFS#,l6<Y&~78!SJQ#Z&k=,4}>h%c$gK_%t$UJR#Y&v:]$e#hK^%u$XC;L}E<K!PVhX%zp^{$`#u%PQV{5#{jTv$vUzi$94}Zq]%$w~pd$rjgW$7$eRed$%sd^R$n~Su#`#ATizl)&ewPz#`cvm#W#KTdzg)'a]mh#[wc[#)5oqia$(]qYV#W]PJ&=}qZT%)XVvDSql8y$v$V~xw5*Tkc3~UY'@#}[PP%+!!F#_m{P&.diW:i}aF:Bujwb&/hTkKmitW#(@Xkd^%"),
(rowData% "w5+E{GT#<[7.Ix5,Fo8JG]7-JS:s%P$p8IHg;0,T:+4z<2.h;9*_>GZ#{<1-r?&6`>d#,VA54s?%5jB5$WA#3}CY#6kB'[&bES#;~CZ#5t:h%b$W<,3fK_%u$sA8!VC<Z&yLQ#Y&|ET#<rHS#;iK^%t$P?]$d#{LR#Z&!Tkc3~UY'J+_mUd&#!!8%cgPf$$~UY'Tkc3>$aQWv$%Sql8XVvDy$w$V~xw5&W]PJ]qYV#&>}qZT%'[wc[#a]mh#)6oqia$(`cvm#ewPz#W#Nw^fm))n~Su#sd^R$`#@cw]j)*rjgW$w~pd$9#Rffn$+vUzi${jTv$71c~R~$,zp^{$PVhX%`#v%wikT6-~[q^%Tqzj%(OiScS'"),
(rowData% "[7Z#(x50c#o8>8]7/<S:k)V%p8Q+a0g;g#q-T:j)U%z<z$V(h;Q(U$_>t$u.{<j;W2r?U*u*`>u$t.VAf,V%s?V*t*jBp+b$WAg,U%}Cf(^(kBq+c$bEQ$l)~Cg(_(uF]Jd2cER$m)~7KAb9e*v0SJh)i1X<k&j+k=g>R,yLQC7`G[Je2n6/b#UJkJQ1VJQC7{LRC8#}ZeW&SwTp%i#i#yXla,$yoQu%~[q^%0R#ZjmZ'%uTnc%Qh~W%f#g3uR^z{#&qiZQ%|{ku$S(k*gdR]W#'m}vn$xaXd$|*P&o~xqS#(icd]$tutQ$`>b%q^^iV%)ewPz#pZbo#`'~%_nywC*a]mh#lo}]#`$n'qusPA+]qYV#hTkKFh'Xyj[>,XVvDdiW:Z%z%in`l;-Tkc3`}s(e&^#{ibQ9.!!_Lv*yx^_r&"),
(rowData% "w5/@{G=+[7/_#x5l$n#o8GL]70^#S:S#0p8HKg;O-T:T#/z<??h;P#._>+E{<@@r?}%p#`>,FVA&#s?$&jB,&WA!(uFF0cEKg#YH(X#vFE/`@~%m#rA%%nOT&h#qH8Mm6{$P#eR#b%#WC+%|ELf#pOAk#qOb%#gR#c%$!m}vn$xaXd$K6RYwT'#icd]$tutQ$z$1kuXx0$ewPz#pZbo#93ZSS_%%a]mh#lo}]#-=XjWa%&]qYV#hTkK&;P^~y$'XVvDdiW:23{^rm$(Tkc3`}s(6'kqW]$)!!X&Kgm]e7*!Tkc3($atv@+^rf.XVvD,,_pue#.vpwR#k^g^#'u#wsyQ+/z[[e#oxyo#?J][^g'")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo16
