import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo96
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "+.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6`%!#$%&'()d#f#h#j#l#n#p#*+d#,d#w=w=w=w=w=w=w=-p5o#") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "$.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT${wxTf6D!#d#$%d#&d#'d#(d#)d#*d#+d#,d#w=-z=i#l#o#r#u#x#{#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "#-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf63!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "/0rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$[WZfo3V#wZ`xT$Y[`xT$k[`xT$fZ`xT$v&!#$%&'(d#f#h#j#l#n#)*d#{6+,-_1e#g#.j#V-V-PEuDuDuD/") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "&4TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#k[`xT$|[`xT$_]`xT$Y[`xT$!#$d#%d#&d#'d#(d#)d#*+,d#f#-i#s+./nCq#t#w#012}(e#g#3Q$V-V-") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8~X`xT$TiSRY)|[`xT$_]`xT$p]`xT$|jSRY)aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<012e<e#g#3m#sG4") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#!#$d#%d#&d#'d#(d#)d#*d#+,-d#f#.i#s+/0dFq#t#w#z#}#Q$") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% ".4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)|[`xT$_]`xT$p]`xT$k[`xT$e&f&!#$%&'d#f#h#j#l#()d#g5g5g5*+,g5e#g#-m#V-V-mCcC./0d#f#1i#23") (by decide +kernel)
def fs : List Pattern := [[[3,4,15],[10,11,19],[11,12,0],[0,14,19],[14,2,15]],
[[6,7,17],[10,11,13],[13,0,19],[10,19,18],[8,18,17]],
[[5,6,17],[7,9,18],[11,13,19],[7,18,17],[10,19,18]],
[[4,5,15],[5,6,16],[7,8,16],[14,3,15],[13,20,14]],
[[0,1,14],[2,3,14],[9,10,18],[16,7,18],[14,15,18]],
[[2,3,15],[7,8,17],[11,12,0],[15,4,16],[16,6,17]],
[[2,3,15],[7,8,17],[10,11,13],[6,17,16],[4,16,15]],
[[0,1,14],[14,3,15],[5,16,15],[16,8,17],[11,19,17]],
[[0,1,14],[2,3,14],[8,9,10],[7,17,20],[14,15,20]],
[[0,1,14],[2,3,14],[11,12,13],[7,17,20],[14,15,20]],
[[0,1,14],[2,3,14],[11,12,13],[9,18,20],[14,15,20]],
[[0,1,14],[2,3,14],[10,11,12],[9,18,20],[14,15,20]],
[[0,1,14],[2,3,14],[6,7,16],[10,11,12],[14,15,16]],
[[0,1,14],[2,3,14],[6,7,16],[9,10,11],[14,15,16]],
[[0,1,14],[2,3,14],[8,9,10],[10,11,18],[19,14,18]],
[[0,1,14],[14,3,15],[15,6,16],[16,8,20],[17,11,20]]]
def ts : List Trace := [path0,
path1,
path2,
path3,
path4,
DiskCover.Shared.path1,
DiskCover.Shared.path62,
path5,
DiskCover.Shared.path24,
DiskCover.Shared.path4,
DiskCover.Shared.path42,
path6,
DiskCover.Shared.path23,
DiskCover.Shared.path26,
DiskCover.Shared.path41,
path7]
def db : List (List Row) := [(rowData% "[7c#e#x5Q%c#o83e$]7b#d#S:GP$p8p#Q$g;d#FT:(l#z<x$Jh;q#n%_>r$A{<y$Ir?t#r#`>s$BVA=[$s?u#s#jBBf$WA>]$}CP&n#kBAg$bEc$0~CGR$t:B3W<-y$fK5f$iDW%3RQ#X%4|Eb$/n6c$0o6@p#VJi$T$TQ#W%3WJh$S$f9T$3jK6g$#qiZQ%zp^{$n#w${R]t2$m}vn$vUzi$t#P#mngf,%icd]$rjgW$h$#RT}z.&ewPz#n~Su#^#G{yiz)'a]mh#jdpc#W#t$Tgo_1(]qYV#fx]Q#(j#VS|P*)XVvDb^y?NQ#{m[S)*Tkc3^rf.X#9awkj(+!!_#+ypYq(,^rf.Tkc3_%HPsxt2-b^y?XVvDk#a$wQje0"),
(rowData% "w5IQ${Gc$/[7Af$x5R&o#o8>[$]7Bg$S:u#r#p8=]$g;u$AT:t#s#z<y$Jh;t$B_>q#q%{<x$Ir?(k#`>d#EVAp#P$s?G|#jBb#e#WA3d$}CQ%b#kBc#d#|>-z$`@B4[N5i$iDc$/qHb$0n6W%4SQ#X%3kD@q#TQ#W%4qOi$S$vAT$6rOh$T$`N6h$!XVvDb^y?i#`$gyy_0#Tkc3^rf.a%Gm}q}2$!!_#,ypYq(%^rf.Tkc3X#:awkj(&b^y?XVvDP#R#kxZX)'fx]Q#]qYV#&k#T[YQ*(jdpc#a]mh#W#w$acbh1)n~Su#ewPz#^#FXd|t)*rjgW$icd]$h$$RT}z.+vUzi$m}vn$t#Omngf,,zp^{$qiZQ%n#v${R]t2"),
(rowData% "w5Y(v8{G_LP,[7o'r6x5Z(w8o8e2Q2]7n's6S:s9v'p8d2R2g;i;o)T:r9w'z<k/}Ah;h;n)_>FZ/{<~-x'r?|:]4`>z)p2}CW4f&kBo'S4bEY0|/~C}0`0j=j#S<|>V)g%[Nj'm8a@k/U4VCn'T4oOz)$|EZ0}/rH^L~+SQ#T>|%c@c-'qO|2s8_Nk'l8lDZ%w4UQ#S>}%rOy:t8!Tkc3|yz,TFv.klqWY&#!!y-T$kPr}_#$|yz,Tkc3u,q&coh}^#%Qf_>XVvD_)Z,RzfTc#&UQrO]qYV#u#g/PV|}g#'YlUb#a]mh#|-_:gexdP%(^Wis#ewPz#Y-a)]pQjg#)br{U$icd]$xBk#um^Yo%,zp^{$RbuR%h.j8kvwzx$-~[q^%V|Xe%D^>R|]rV%"),
(rowData% "S:!$g;m2Z-T:l;e;z<Y+ZEh;h3r)_>#V#{<z#-r?AR#`>;Y#VAY#*s?&OjBx9X)WAc&WI}CS:z'kBy9W)bEn3Y3~CT:{'uFd(n9cEo3Z3YHqEx:vFe(o9W<Lf%j=X+T&fKS,=k=}#QI}>>&yLj$}Hb@>#tAW%PIzLk$|HVJpEy:w:m;f;iKT,>tHpEy:WJqEx:%Tqzj%Qh~W%!$Riv+&PVhX%Qh~W%~*oFa{pxY&'{jTv$|{ku$r<g=ySf|]&(m}vn$xaXd$|#J_dPx,)icd]$tutQ$[#)Pkdd(*ewPz#pZbo#U#G]~tS)+a]mh#bnTh#f5~APgidX&,]qYV#^SqU#+S/{XpZf#-XVvDYh^De(^-]Sdve#.Tkc3U|y2Z-d(k~jde#/!!VLY#ahYdq&"),
(rowData% "w5Kz${GN+[7#-x5,'o8!5]7<#S:,+p80&T:u$Lr?Lk%VA$$s?%$jB'.WA##}C#&kB%!bE+N~Cp%MuFABcE,MYHM,vFBAl6BR%~790SJ)`%c9/2u:~$ATJ_%2WC,-jDs%JpO|%=c@Gl%qOHm%WJU%P%rOV%~$!k^g^#hTkK$U%kXtd1#]qYV#diW:*3cYb~#$XVvD`}s(<7{wz`%%Tkc3!:'uWyn$&!!u$L_sh^0)Yh^D]qYV#Lk%RylX4*hTkKa]mh##&whl2+lo}]#ewPz#),eze^#,pZbo#icd]$'&sYr?-tutQ$w~pd$z%!]RWa5.xaXd${jTv$7-aRro$/|{ku$PVhX%-7T[pp$"),
(rowData% "[7q$Nx5[$X#o8i#R&]7p$MS:$k#p8d#Eg;t#{#T:C|#z<b#_#h;-^$_>^$5{<c#^#r?z#K`>R$l#VAAh#s?k#*jB=W$WA}%w#}C8t#kB>X$bE]$W#~C7u#b9%[%t:B4fK=y$a@2DsA[%/]N{$5|E[$X#n6]$W#iK>x$Z<R$4{Ln$g$|Lo$f$Q?.R$`Nz$6#uTnc%~[q^%6V$k[hs,$qiZQ%zp^{$W#T%Tglf2%m}vn$vUzi$b#FZdPX*&icd]$rjgW$h$#RT}z.'ewPz#n~Su#n#Om~ly+(a]mh#jdpc#Kr#w]uR,)]qYV#fx]Q#(h$_ly{.*XVvDb^y?J`#ZvoY*+Tkc3^rf.a%1gWbr1,!!T#4Zswk'-^rf.Tkc3u#>io|f+"),
(rowData% "w5:z#{G_#V$[7w#t#x59{#o8_&4]7v#u#S:e#Bp8`#Ng;Ne$T:S$+z<:w#h;Y$E_>d#w#{<9v#r?n#a#`>9h$VAn##s?H`#jBl$9WAc%r$}C^#U$kBm$:b9|$`#t:@7fK_$w#a@H!sAr#u$]NLt$jD_#V$rH^#U$P?}#B_NKu${LQ#f%[<]#n#|LR#g%jK^$v#!!!w#,etgb+#^rf.Tkc3_#(s_ZU($b^y?XVvDg$X$av[|1%fx]Q#]qYV#&o#{Tsf*&jdpc#a]mh#U#Z$R`{r.'n~Su#ewPz#p#R#wd}X,(rjgW$icd]$|#!ZwQP,)vUzi$m}vn$W$W#P_hn.*zp^{$qiZQ%Gb#{WT^*+~[q^%uTnc%F[%Prxc2,SwTp%yoQu%_#l#mu^b,"),
(rowData% "w5i7Q-{Gi#i'[7$!o8(#]7!&S:04p8'$g;k)]%T:Q){2z<h,yEh;j)[%_>T#c%{<l*R#r?Gc%`>S#b%VA^0h&s?Hb%WAS1U0uFr&l&cEqCl:YHh#h'vFs&m&l6h7R-~7#%SJk7|,TJj7},u:s(^3gKw0a(l=V5zFzL^&]MhKv0`({L_&[MuAc?o4_NpCm:~EpCm:`NqCl:!!!R9h'TlRbk$#!Tkc3$!mZx*$`}s(XVvD($e}{9%diW:]qYV#*6PWkW$&hTkKk^g^#:X6]rnuW$'lo}]#oxyo#S4mBiPmcP&(pZbo#sd^R$h)e&Z`QXM)tutQ$w~pd$z#!mjXf+*xaXd${jTv$f/z)VXV]p#+W}ek$ZWb}$S1U0X}qWZ$.dooq%gxkT&}>Y?yX[cd&/hZST&muff&Z%Kmn[i2"),
(rowData% "w5o%h#{G(8[72'x5,.o8@$]7$<S:.(p8'0g;P#0T:W#V$z<BFh;O/_>*R#{<AEr?r#J`>)Q#VAG:s?U$n$bE?)~CH9uF33cE@*YH'7vF44l6x%]#~735SJ]&Gc991u:L[$TJ3m$tAH9jDG:c@y%u#gR#x%t#WJx%t#hR#y%u#!!!u%Q#__vd5#!Tkc3<(ccrw$$^rf.XVvDB>shhf&%b^y?]qYV#(6qlWX$&fx]Q#k^g^#)e$Tpq^.'jdpc#oxyo#/8irzw$(n~Su#sd^R$9.oW|{$)rjgW$w~pd$z#)uYsp+*vUzi${jTv$|$U$uWab4-`T]`%eifl%*AwZ]j%.dooq%iTy}%.+isvm#/hZST&mo]a&.%_~ib#"),
(rowData% "w5q%h#{G2<[72'x5,.o8@$]7$<S:.(p8'0g;P#0T:W#V$z<BFh;O/_>*R#{<AEr?t#J`>)Q#VA;@s?U$n$jBC.WA<?}CA'kBD-bE1;~CB(l6z%]#~735SJ_&Gc991u:L[$TJ3m$|E2<rH1;c@{%u#gR#z%t#WJz%t#hR#{%u#!!!R&MTxet6#!Tkc3<(ccrw$$^rf.XVvDB>shhf&%b^y?]qYV#(6qlWX$&fx]Q#k^g^#)e$Tpq^.'jdpc#oxyo#/8irzw$(n~Su#sd^R$9.oW|{$)rjgW$w~pd$|#)yf}z+*vUzi${jTv$p$~#Vefy2+zp^{$PVhX%)3R{cW$,~[q^%Tqzj%$3wZb~#-SwTp%X]_|%25cbhu$"),
(rowData% "w5[#Y${GR#A[7%/x50)o8$=]7@#S:,-p82(g;(7T:o%i#z<63h;'8_>>){<54r?B,`>=*VA<>s?A+jB~#s$WA;=}C'T#kBx#EbEQ#B~C(S#l6Nc$~7;2SJ3r$c938u:x%[#TJ]&F|ER#ArHQ#BXCy%|#gR#x%}#WJx%}#hR#y%|#!k^g^#fx]Q#+z$mnjq0#]qYV#b^y?,7]znd$$XVvD^rf.B?Vp{j&%Tkc3!<'ccrw$&!!u%R#__vd5'~UY'Tkc30&{Yck#(Sql8XVvD*,ascc#)W]PJ]qYV#&4_jz~#*[wc[#a]mh#'4azsR$+`cvm#ewPz#j$V$ZaZs2,d}YP$icd]$~#0X{[X,-himb$m}vn$K3sP_P'"),
(rowData% "w5[#Y${GR#/[7%/x50)o8$=]7@#S:,-p82(g;(7T:o%i#z<63h;'8_>@){<54r?B,`>?*VA<>s?A+jB~#u$WA;=}C9V#kBx#GYHQ#0vF:U#l6Nc$~7;2SJ3r$c938u:x%[#TJ]&FjD:U#`G9V#XCy%|#gR#x%}#WJx%}#hR#y%|#!k^g^#fx]Q#+h$wivq.#]qYV#b^y?,7]znd$$XVvD^rf.B?Vp{j&%Tkc3!<'ccrw$&!!u%R#__vd5'~UY'Tkc30&{Yck#(Sql8XVvD,,yhwh#)W]PJ]qYV#$4iRe}#*[wc[#a]mh#'4azsR$+`cvm#ewPz#j$X$qx}w2,d}YP$icd]$b$0y}uV./|{ku$RbuR%9G_|ez&"),
(rowData% "w5k%j#{G(<[74'x5.0o8B!]7$>S:0,p8'0g;P#2T:U#k#z<@Jh;O1_>Ek#{<?Ir?E8`>A=VA=Ds?r#r$jBG0WA>C}CC3kBH/YH';vFD4l6v%]#~757SJ]&Ec9;/u:Ht#TJ-T$~>g#Mb@i$]$zL~%^#kDD4aGC3WJ~%^#|LP&_#!!!q%ORV]~4#!Tkc3@*eon`%$^rf.XVvDD>csgk&%b^y?]qYV#*:VhXo$&fx]Q#k^g^#'{#Vvoo+'jdpc#oxyo#1:{ReW%(n~Su#sd^R$d#BqatQ*)rjgW$w~pd$f#'cdig)*vUzi${jTv$`$~#ygx[1+zp^{$PVhX%+5gWvd$,~[q^%Tqzj%&A]ldi%/hZST&mo]a&>)wduV%"),
(rowData% "w5k%j#{G(:[74'x5.0o8B!]7$>S:0,p8'0g;P#2T:U#k#z<@Jh;O1_>Ek#{<?Ir?E8`>A=VA=Ds?r#r$jBM$WA>CuF55cEN#YH'9vF66l6v%]#~757SJ]&Ec9;/u:Ht#TJ-T$~>g#Mb@i$]$zL~%^#XCN#}EM$WJ~%^#|LP&_#!!!q%Q#RV]~4#!Tkc3@*eon`%$^rf.XVvDD>csgk&%b^y?]qYV#*:VhXo$&fx]Q#k^g^#'{#Vvoo+'jdpc#oxyo#1:{ReW%(n~Su#sd^R$d#BqatQ*)rjgW$w~pd$f#'cdig)*vUzi${jTv$`$~#ygx[1+zp^{$PVhX%1AsRzy%.dooq%iTy}%:7ktme%/hZST&mo]a&0%{Yck#"),
(rowData% "w5r,d2{Gi+d%[7OS$x5V$^#o8!z%]7g&%S:g#z#p8a$Jg;w#v(T:VH_2z<c(Y(h;v#w(_>y+d${<b(Z(r?Z-c%`>x+e$VAa'c6s?Y-b%bEn-c+~Cn8b(uFd(P*cEx)v0YHh+e%vFe(~)l6m*s3~7f%X$SJU'z5c9`$R%u:lIb0TJ}Ka-tA`'b6jDa'c6kD_3~/}Ei5e'qOvFk*WJvFk*rOwFj*!k^g^#fx]Q#Y#x5PjyfX$#]qYV#b^y?V#b%k]Y]3$XVvD^rf.g&~%P_}~>%Tkc3!w%Q#ezSo5&!!}Ig+wPi[f&'~UY'Tkc3k&>idiu7(Sql8XVvDg%u%wY^o;)W]PJ]qYV#a#w'VoPs?*[wc[#a]mh#x'P3{mUR}#-tutQ$yZ~^$^DP%Tyevt%.xaXd$}ubp$^0v(ony~r#/|{ku$RbuR%S%j&umcv="),
(rowData% "w5XCg7{GQ(y'[7_#Lx5C_#o8s#Z#]7b$P#S:t-{/p8r#Y#g;Ns%T:U1o&z<W#q%h;Mr%_>Q+K{<X#p%r?p)_%`>b,zEVAU)p3s?q)^%WA$#uFw#p(cET8_-YHR(x'vFv#q(l6dBt8~7T#z#SJaAq:TJ`Ap:u:{<j4gKe&]MhKd&[M~>e5wFzL~0e({LP1d(uAT)s3gR#S8^-~ES8^-hR#T8_-!gxkT&dooq%V=a={smeV&#c^Xr%`T]`%<Z$]w`_-$_rt`%[ix|$?Z$sUgd-%ZWb}$W}ek$h/q.mveq~#&{jTv$xaXd$W0c*Pqict#'w~pd$tutQ$U$#{ixf,(sd^R$pZbo#x)l&X}XSO)oxyo#lo}]#S4lBiPmcP&*k^g^#hTkK<~6uq`x[$+]qYV#diW:$#{[P,.!!{9m&qbiwo$/!Tkc3Z&Huktv6")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo96
