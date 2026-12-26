import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo256
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "#1mX`xT$#34~X`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6aY`xT$!#$%&'()*+,-./g5e#g#i#k#m#o#q#s#0v#w=w=w=w=w=w=w=w=") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "%1~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6EU#V#!#d#$%d#&d#'d#(d#)d#*d#+d#,d#-d#./0TBj#m#p#s#v#y#|#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "!4!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)p]`xT$R^`xT$^e}ns8_]`xT$!#$%&'()*d#f#h#j#l#+o#T4,-.i.e#g#/s+s+v@m@m@m@012d#f#3i#s+") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "+4mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6~$`%a%!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.d#/d#0h#kGkGkGkGkGkG123w@t#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "/5aw^hx:^e}ns8~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$dlSRY)mX`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)_]`xT$p]`xT$R^`xT$_kSRY)f&v&!#$%&'()d#f#h#j#l#*o#T4T4+,-_1e#g#.y#V-V-ZBPBPB/01d#f#2l#s+34") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "-5TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$WVZfo3Y[`xT$k[`xT$|[`xT$YjSRY)r%S&T&!#$%&d#f#h#j#'(d#)d#*+,{/e#g#-s+s+s+PBPB./0uDe#g#1m#V-V-234qM") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "!5!#mX`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$uUZfo3~X`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)p]`xT$R^`xT$^e}ns8pkSRY)aw^hx:!#$%&'()*d#f#h#j#l#+o#T4,-.i.e#g#/s+s+v@m@m@m@012d#f#3l#s+4") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ",5mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$uUZfo3TZ`xT$fZ`xT$wZ`xT$TiSRY)a%q%r%_]`xT$R^`xT$^e}ns8p]`xT$!#$%&'(d#f#h#j#l#n#)g5g5g5*+,q2e#g#-m#V-V-mCcC./0123PBe#4h#a*") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "+4mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6~$`%a%!#$%&'()*d#f#h#j#l#n#p#r#+,d#-d#.d#/d#0h#kGkGkGkGkGkG123w@t#_B") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% "*)~X`xT$aY`xT$rY`xT$kjSRY)RlSRY)_xxTf6}$!#$%d#f#h#&'d#{/{/{/([-") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% "&)TiSRY)kjSRY)k[`xT$|[`xT$_]`xT$|wxTf6g#!#$d#%d#&d#'d#(a1h#k#n#") (by decide +kernel)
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
def ts : List Trace := [path0,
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
def db : List (List Row) := [(rowData% "w5>E{Gy#&[7$'x5o$Lo8(']7#(S:.%p8'(g;Lu#T:-&z<*R#h;7._>%P#{<I$r?!a#`>n#IVAz#Js?!`#jBK#WA%M}C[#(kBBW$bEKW#~C]#'W<5Q$j=>/xL)a$k=&E}>s#'yLv#LtAP$&WC,Z$pOY$^$}ELX#sHKW#tHMT#p6[%'hR#Z&MiR#Y&N}LP$[%sOZ$_$!Tkc3!g$Acmlr.#!!q$FRk}w/$!Tkc3&!Zfq3%^rf.XVvD($e}{9&b^y?]qYV#@y#PQoh+'fx]Q#a]mh#/_#}ewe((jdpc#ewPz#MR#mUdw()n~Su#icd]$n#8RZw^**rjgW$m}vn$z#7m`mi++vUzi$qiZQ%OOutmv(,zp^{$uTnc%;Q$ZTU[,-~[q^%yoQu%2^#uZth("),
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
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo256
