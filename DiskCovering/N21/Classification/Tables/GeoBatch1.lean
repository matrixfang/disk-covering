import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
import DiskCovering.N21.Classification.PatternGuard
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo96
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "+.~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$^xxTf6`%!#$%&'()d#f#h#j#l#n#p#*+d#,d#w=w=w=w=w=w=w=-p5o#")
private noncomputable def path1 := certify_kernel% (routeData% "$.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT${wxTf6D!#d#$%d#&d#'d#(d#)d#*d#+d#,d#w=-z=i#l#o#r#u#x#{#")
private noncomputable def path2 := certify_kernel% (routeData% "#-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$|wxTf63!#$d#%d#&d#'d#(d#)d#*d#+d#,g<h#k#n#q#t#w#z#")
private noncomputable def path3 := certify_kernel% (routeData% "/0rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$[WZfo3V#wZ`xT$Y[`xT$k[`xT$fZ`xT$v&!#$%&'(d#f#h#j#l#n#)*d#{6+,-_1e#g#.j#V-V-PEuDuDuD/")
private noncomputable def path4 := certify_kernel% (routeData% "&4TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#k[`xT$|[`xT$_]`xT$Y[`xT$!#$d#%d#&d#'d#(d#)d#*+,d#f#-i#s+./nCq#t#w#012}(e#g#3Q$V-V-")
private noncomputable def path5 := certify_kernel% (routeData% "!5!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8~X`xT$TiSRY)|[`xT$_]`xT$p]`xT$|jSRY)aw^hx:!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<e<e<012e<e#g#3m#sG4")
private noncomputable def path6 := certify_kernel% (routeData% "&1TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$V#g#!#$d#%d#&d#'d#(d#)d#*d#+,-d#f#.i#s+/0dFq#t#w#z#}#Q$")
private noncomputable def path7 := certify_kernel% (routeData% ".4mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)|[`xT$_]`xT$p]`xT$k[`xT$e&f&!#$%&'d#f#h#j#l#()d#g5g5g5*+,g5e#g#-m#V-V-mCcC./0d#f#1i#23")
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
private noncomputable def ts : List Trace := [path0,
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
private noncomputable def db : List (List Row) := [(rowData% "[7c#e#x5Q%c#o83e$]7b#d#S:GP$p8p#Q$g;d#FT:(l#z<x$Jh;q#n%_>r$A{<y$Ir?t#r#`>s$BVA=[$s?u#s#jBBf$WA>]$}CP&n#kBAg$bEc$0~CGR$t:B3W<-y$fK5f$iDW%3RQ#X%4|Eb$/n6c$0o6@p#VJi$T$TQ#W%3WJh$S$f9T$3jK6g$#qiZQ%zp^{$n#w${R]t2$m}vn$vUzi$t#P#mngf,%icd]$rjgW$h$#RT}z.&ewPz#n~Su#^#G{yiz)'a]mh#jdpc#W#t$Tgo_1(]qYV#fx]Q#(j#VS|P*)XVvDb^y?NQ#{m[S)*Tkc3^rf.X#9awkj(+!!_#+ypYq(,^rf.Tkc3_%HPsxt2-b^y?XVvDk#a$wQje0"),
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
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo96
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo112
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "-3mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$S&!#$%&'()d#f#h#j#l#n#p#*+d#,d#-h#Z?Z?./0o9e#g#1j#V-V-aMVMVMVM2kF")
private noncomputable def path1 := certify_kernel% (routeData% ")3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8VVZfo3l$_xxTf6_]`xT$p]`xT$!#$%&'(d#f#h#j#l#n#)*d#+d#,d#-d#.h#PBPBPBPBPB/l<q#t#0PB1u#2d#}G")
private noncomputable def path2 := certify_kernel% (routeData% "-1TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$S&!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=,-.w=e#g#/j#V-V-}KsK0")
private noncomputable def path3 := certify_kernel% (routeData% "/1TiSRY)TZ`xT$|jSRY)|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$wZ`xT$Y[`xT$k[`xT$fZ`xT$v&!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=,-.w=e#g#/j#V-V-}KsK0")
private noncomputable def path4 := certify_kernel% (routeData% "+4TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6~$`%a%!#$%&'d#f#h#j#l#()d#*d#+d#,d#-./g5e#g#0n#V-V-V-sKsKsK123{2z#")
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
private noncomputable def ts : List Trace := [path0,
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
private noncomputable def db : List (List Row) := [(rowData% "w5!#[7<&x5+Z%o862]7;%S:b$c$p851g;!$T:9&z<!$h;!#_>#!{<!#r?M0`>7^&VAG+s?N/jB99WAH,}C)=kB::bEV$z#~C*>uFX#5cE2P#zEf$LQQ#g$K_GW#6m6X#5n6Mr$UJe%w#SQ#f$LVJd%v#w:{$f$gR#:_&Q?:_&hR#9^&!X]_|%`T]`%!#Wl],#Tqzj%~[q^%2_%w}[s2$PVhX%zp^{$'.]zSf#%{jTv$vUzi$v$R$Ppsk3&m}vn$rjgW$9(anml$(ewPz#jdpc###kTh/)a]mh#[wc[#d#~%gf``7*]qYV#W]PJ(9Tpeo$+XVvDSql80/ZitU$,Tkc3~UY'2%ie[t#-!!_$^#y[hw-.~UY'Tkc3i#<TmXX*"),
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
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo112
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo128
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "$1~X`xT$4DEaY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6rY`xT$!#$%&'()*+,-./g5e#g#i#k#m#o#q#s#0v#w=w=w=w=w=w=w=w=")
private noncomputable def path1 := certify_kernel% (routeData% "#034~X`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6aY`xT$!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?Z?Z?Z?Z?Z?Z?Z?Z?")
private noncomputable def path2 := certify_kernel% (routeData% "%4mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6EU#V#!#$d#f#%&d#'d#(d#)d#*d#+d#,d#-d#.d#/d#0h#123RIn#q#t#w#z#}#Q$")
private noncomputable def path3 := certify_kernel% (routeData% "',x#y#fZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8TiSRY)TZ`xT$wZ`xT$!#$%&'()*d#f#h#j#l#+o#T4T4T4")
private noncomputable def path4 := certify_kernel% (routeData% ",,eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3kjSRY)TiSRY)q%!#$%&'d#f#h#j#l#()s+*f#a8]8]8]8]8+")
private noncomputable def path5 := certify_kernel% (routeData% "-,eiSRY)fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8fiSRY)WVZfo3S&!#$%d#f#h#&'d#(d#)V-*|6y6y6+]4n#")
private noncomputable def path6 := certify_kernel% (routeData% "+,eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8kjSRY)TiSRY)`%!#$%&d#f#h#j#'(d#)i.*f#a8]8]8]8+_4")
private noncomputable def path7 := certify_kernel% (routeData% "+,YjSRY)Y[`xT$k[`xT$dlSRY)[WZfo3V#TZ`xT$fZ`xT$wZ`xT$`%!#$d#f#%&d#'d#()*{/e#g#i*a*a*R;+o*")
private noncomputable def path8 := certify_kernel% (routeData% ",,TiSRY)TZ`xT$fZ`xT$_kSRY)uUZfo3_]`xT$p]`xT$R^`xT$[WZfo3q%!#$%d#f#h#&'(d#)d#*d#g5g5+X4j#m#")
private noncomputable def path9 := certify_kernel% (routeData% "*,YjSRY)Y[`xT$RlSRY)R^`xT$[WZfo3V#TZ`xT$fZ`xT$wZ`xT$}$!#d#$%d#&d#'d#()*q2e#g#i*a*a*+[)s#")
private noncomputable def path10 := certify_kernel% (routeData% "!,!TZ`xT$fZ`xT$okSRY)p]`xT$R^`xT$^e}ns8TiSRY)uUZfo3r%!#$%&'(d#f#h#j#l#)q2q2*U4+d#{6y6")
private noncomputable def path11 := certify_kernel% (routeData% "',TiSRY)TZ`xT$|jSRY)|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$VVZfo3x#!#d#$%d#&d#'(){/e#g#*l#V-V-V-+x+s#")
private noncomputable def path12 := certify_kernel% (routeData% "%0U#V#rY`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$_xxTf6~X`xT$aY`xT$TZ`xT$!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?Z?Z?Z?Z?Z?")
def fs : List Pattern := [[[2,3,15],[6,7,17],[10,11,19],[12,13,0],[15,17,19]],
[[2,3,15],[4,5,16],[10,11,19],[12,13,0],[15,16,19]],
[[1,2,14],[6,7,17],[8,9,18],[12,13,0],[14,17,18]],
[[0,1,14],[4,5,16],[9,10,19],[11,12,13],[14,16,19]],
[[7,8,17],[8,9,17],[12,0,19],[14,3,20],[17,19,20]],
[[2,3,15],[3,4,15],[10,11,19],[12,0,20],[20,15,19]],
[[0,1,14],[2,3,14],[5,6,16],[11,12,19],[17,9,19],[17,19,16]],
[[0,1,14],[3,4,14],[4,5,15],[6,7,15],[10,11,17],[12,13,17]],
[[0,1,14],[3,4,14],[7,8,16],[9,10,16],[11,12,18],[13,0,18]],
[[0,1,14],[3,4,14],[4,5,15],[6,7,15],[9,10,17],[11,12,17]],
[[3,4,15],[5,6,15],[9,10,17],[11,12,17],[13,0,19],[14,3,19]],
[[6,7,16],[8,9,16],[10,11,18],[12,13,18],[13,0,19],[14,3,19]],
[[3,4,15],[5,6,15],[8,9,17],[10,11,17],[13,0,19],[14,3,19]],
[[0,1,14],[2,3,14],[6,7,16],[10,11,18],[12,13,18],[17,10,16]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,16],[13,0,19],[10,18,19]],
[[3,4,15],[4,5,15],[6,7,16],[9,10,17],[12,13,0],[16,17,15]]]
private noncomputable def ts : List Trace := [path0,
DiskCover.Shared.path8,
path1,
DiskCover.Shared.path11,
path2,
DiskCover.Shared.path12,
path3,
path4,
path5,
path6,
path7,
path8,
path9,
path10,
path11,
path12]
private noncomputable def db : List (List Row) := [(rowData% "[7#%x5(&o8g$U#]7$&S:P#+p84<g;X#AT:0R$z<e#$h;W#B_>La${<d##r?%R#`>Q#(VA(e#s?b$CjB?Z#WA'd#}CW$-kB@Y#bE5+~C(IuF'%cELp$b9x$<t:^#v#fKX&]#}>(f$a@g$/]Nl$u$jDR$V#|E7{$SQ#j#Q&aG(&o6'%jKW&[#`Nm$t$UQ#k#R&#Tkc3!&!Zfq3$!!i$Q#iYy|.%!Tkc3c#2Tu~R)&^rf.XVvDg#a#Vism+'b^y?]qYV#.Dw_Pt%(fx]Q#a]mh#9_$Xgyc-)jdpc#ewPz#U#X#cjgw)*n~Su#icd]$[$B{nRd-+rjgW$m}vn$E+qi{y%,vUzi$qiZQ%h#f#mit[,-zp^{$uTnc%/S#]Sie'.~[q^%yoQu%Ft$e]W}/"),
(rowData% "[7J<x5S#2o8+o#]7I;S:5<p8?1g;[#@T:M^#z<1$h;)=_>)${<)r#r?'#`>*#VA%%s?($jB!#WA&&}Ci$MkB!$bEH)~C48uFT#1cE8s#b9J^#t:c#DfK[$<X<e##k=:q#yL|#n#jDz$8|E^#j#SQ#Z&T#aGS#2o6T#1jK]$;|L}#o#UQ#Y&S##uTnc%zp^{$+L{Xmg&$qiZQ%vUzi$S#T#{]zc)%m}vn$rjgW$S#,_um]'&icd]$n~Su#Y$?wTzW-'ewPz#jdpc#9;TUSr%(a]mh#fx]Q#1p#khd`*)]qYV#b^y?$%yp]6*XVvD^rf.$#oia/+Tkc3!&$aog.,!!i$KiYy|.-!Tkc3Z#0wRbX(.^rf.XVvDk#c#{pnU,"),
(rowData% "[7o;r+x5DZ#o8T*d#]7w%o&S:X*l'p8o&{2g;y+1T:W*m'z<q*T'h;x+2_>[#u1{<p*S'r?n%T(`>b(S%VAf.V)s?z+n.jBn%0WAU$|'}C|#BkBr$~3bEn#1~C}#AuFCY#cEo#2~7f?T'b9r.f1SJZLc,}>o)p.a@k/k(]NY7V(tAm0W#WCc(q3pO~6h2aGDZ#o6CY#WJYLb,`NZ7U(rOP7i2#!!c<h*VPVk|$$!Tkc3{-Z%TeeU`#%^rf.XVvDw._-oT}ru#&b^y?]qYV#q#]'wh|q<'fx]Q#a]mh#W#e'{h_y<(jdpc#ewPz#|+q,TVbqi#)n~Su#icd]$Q,P%eRkrT#*rjgW$m}vn$b8h'uW~ld$+vUzi$qiZQ%t'n'RfUVI,zp^{$uTnc%p&^3grRty#-~[q^%yoQu%0Q#ZjmZ'.SwTp%}ZeW&LIo}sS("),
(rowData% "w5{)V:{Gf1u%[7U#o,x5p,Lo8BZ0]7S:d*S:t(}-p8AY0g;U7d%T:u(|-z<S&f$h;s#^*_>b#1{<{+v;r?GG`>c#2VA-Ms?HHjBm:[-WA.N}Cq+z#kBP&o'bEg1t%~C]%_6l6u$Q;~7Z;Y$SJ~=]=X<c5s-k=v'_>yLj/QJWCl>m'jD|.b4SQ#kKu.}Ef1u%sHg1t%WJP>[=|Lk/RJUQ#jKt.!uTnc%zp^{$j){=a_P}Q%#qiZQ%vUzi$v-k-}|pRs#$m}vn$rjgW$b9u'uxlmi$%icd]$n~Su#f)[$RPZtG&ewPz#jdpc#`0b1T{UuY$'a]mh#fx]Q#`$t,_YYbW#(]qYV#b^y?i*W<PylXz$)XVvD^rf.<7ZPmj%*Tkc3!<'ccrw$+!!y:^,kajst$,!Tkc3q/s%RuYai#-^rf.XVvDs4i2Z]uzm$"),
(rowData% "w5$$[711x5s5t2o8'3]722S:m5j(p8(4g;k&l(T:}*_,z<w)r%h;j&m(_>e+T#{<v)s%r?u&_8`>d+S#VAY$k-s?W+BjBn&X*WAQ-h%}CU&k+kB|.t/bEY*m'~CV&j+uFS/d.cEZ*l'`@c&~8rAT+A[Nf/q9sAX&`)VCm3m']Nt7s#`GT/e.n6t5s2SQ#q(W?w:j>r%gR#k>s%`N]Ed;UQ#p(X?hR#j>r%!]qYV#njQ0$$t`i0#XVvD^rf.c5U3mZgYr$$Tkc3!,#y|fS#%!!s5W(Xt[cY$&!Tkc3i/q%idUfh#'^rf.XVvD]%y$g`qP7(b^y?]qYV#m#w&]oYk:)fx]Q#a]mh#n&Z7ywZU^$*jdpc#ewPz#b-].q^[Pt#+n~Su#icd]$p1o&iijXr#,rjgW$m}vn$S3Y&q}[Xx#-vUzi$qiZQ%S&|%ZqVg=.zp^{$uTnc%x&Q4TRZe}#"),
(rowData% "[7E#x5:S#o87Q#]7F$S:(Ap8@!g;49T:J*z<!#h;q$X#_>$#{<!$r?$!`>#$VA$!s?#!jB$$WA#!}CQ$_$kB##bE34~C/)uFY#:cEGQ#b9)R#t:=!fKFQ#u:3:X<S%?gKg%(jDa$U$|EZ#@SQ#j%g#aGZ#9o69T#gR#A;hR#B<jK[&LUQ#k%f##a]mh#fx]Q#-U#au`l'$]qYV#b^y?0OcaPQ'%XVvD^rf.FA}wvR'&Tkc3!]#1sT|f('!!q$V#Rk}w/(!Tkc3$!mZx*)^rf.XVvD!$izv%+fx]Q#a]mh#!$Z{q*,jdpc#ewPz#S$]$ge]y0-n~Su#icd]$A,sqhh%.rjgW$m}vn$Q$9_^]X,"),
(rowData% "z<q$W#_>8){<.2r?<1`>.X#VA@!s?;2jB$R$WA?!vFr%Y$l=|$H~>COzLq%*aGs%Z$TQ#r%Y$YC#Q$UQ#$R$VQ#q%*}Lp%)'!!q$W#Rk}w/(!Tkc3D*oUar%)U|y2XVvDHHakbt'*Yh^D]qYV#&2_agt#+^SqU#a]mh#=R$RU^i,/xaXd${jTv$r%Y$gYRg7"),
(rowData% "w5a#P&{Gn#]#g;G/z<d#Z#h;b$~#_>U$0{<V#f#r?n#M`>m#?VAp#l#s?a&'jB7t#WAq#m#}Co#[#kB8u#l6`#~%SJa#P&X<a#P&TJ`#~%Y<y#p#l=0.hKW$e#P?:2c@p$T#iKX$d#lDn#]#`No#[#uHo#[#aNn#]#!PVhX%Qh~W%/]'Zypk<&sd^R$fYhy#G/yPzf&'ewPz#fYhy#v%EcTRY5(a]mh#bnTh#OW#_yiv))]qYV#^SqU##l#qpY]**XVvDYh^Do$r#oPad0+Tkc3U|y2Z#)aorw',!!V$:azc|,"),
(rowData% "w5@_%{Gr#@x5%Dz<Km#h;|$Y%_>f#H{<Ll#r?x#d#`>g#GbE]$p%~Cy#e#uF_#Q#cE$y#YHw#-vF^#o#l6|$Y%SJ}$Z%X<}$Z%TJ|$Y%b@y#e#zLx#d#kDx#d#{Ly#e#~E^$w#bG!=rO_$Y#uH%3q6c$GsO^$Z#!_rt`%`T]`%S#}%e]eb6#_rt`%Qh~W%%DwQau%'sd^R$tutQ$x%l#i_U`7(oxyo#pZbo#;Eukbz&)k^g^#lo}]#3[$Phks--!!V&[$aQPZ7.U|y2Tkc3a#Hsf`U*/Yh^DXVvD:c#VYei)"),
(rowData% "w5IX&{Gd#Gg;;?z<v#0h;Q#~$_>~#G{<q#Ar?Kn#`>q#.VA;Q$s?w%T$jBw#b#WA<R$YHe#HvFv#c#l6JW&SJIX&X<IX&TJJW&Y<g$9l=(4hKl$(P?0<c@z$5iKm$'YCv#c#`Nw#b#cGw#b#aNv#c#!{jTv$|{ku$^$a%cR]j6&oxyo#bnTh#;?Xf{a&'a]mh#bnTh#x$p$iuhf5(]qYV#^SqU#/h#yR^w))XVvDYh^DFb#yaXY**Tkc3U|y2]%$wgs_0+!!c$@VeR^./lo}]#k^g^#3Z$}bmi-"),
(rowData% "S:?/g;d#Z#T:j$U$z<U$2h;V#f#_>n#M{<m#?r?p#n#`>a&'VA9v#s?q#o#jBo#^#WA:w#YHa#T&vFn#_#t:y#n#W<0.fKW$c#k=:0}>p$T#gKX$b#WCn#_#^No#^#aGo#^#_Nn#_#tH`#S&UQ#a#T&y:a#T&VQ#`#S&%sd^R$fYhy#?/Zman%&ewPz#fYhy#~%Kqhx^6'a]mh#bnTh#OU#iSsm)(]qYV#^SqU##l#qpY]*)XVvDYh^Do$t#Z^`m0*Tkc3U|y2X#)sdyn'+!!X$:ggpW-/lo}]#k^g^#/c'aYkZ="),
(rowData% "{G%Jg;Km#T:|$Y%z<h#Jh;Ll#_>x#f#{<i#I}C]$r%kBy#g#bE_#Q#~C$y#uFy#-cE^#o#YH@Z%vFt#@|>y#g#xLx#f#VCx#f#yLy#g#jD^$y#|E!=pO_$[#aG%3sHc$IqO^$]#tH|$Y%UQ#}$Z%y:}$Z%VQ#|$Y%!_rt`%Qh~W%%J}aZe&&sd^R$tutQ$x%l#i_U`7'oxyo#pZbo#=C]Z_z&(k^g^#lo}]#1`${m}U.,!!V&[$aQPZ7-U|y2Tkc3a#Hsf`U*.Yh^DXVvD<c#Tzjn)/^SqU#]qYV#U#y%{y~{5"),
(rowData% "S:5;g;x#0T:U#W%z<~#Gh;s#A_>Kn#{<q#.r?;S$`>w%T$VAy#d#s?<T$uFg#JcEx#e#YHK]&vFf#It:g$9W<(4fKl$(k=0<}>z$5gKm$'tAx#e#^Ny#d#}Ey#d#_Nx#e#tHL[&UQ#K]&y:K]&VQ#L[&%oxyo#bnTh#5;qyXn%&a]mh#bnTh#~$x$anmk6']qYV#^SqU#-h#a_Xw)(XVvDYh^DFb#yaXY*)Tkc3U|y2]%!o^}d0*!!e$@]Q`h..lo}]#k^g^#3_$Rmi}-/pZbo#oxyo#b$c%ZyPQ7"),
(rowData% "w5y#f#{GZ$o%g;i#JT:x#g#z<Lm#h;h#I_>|$Z%{<Kl#}C%=bEt#?~CBd%uF^#n#cEy#.YH$v#vF_#R#l6x#g#SJy#f#u:y#f#TJx#g#~>}$Y%zL|$Z%kDa$H}E%4qO[$Y#bG!>tH[$v#rO]$Z#mD|$Z%}L}$Y%!!!T&X$Zer~6&lo}]#k^g^#1a${m}U.'pZbo#oxyo#=D]Z_z&(tutQ$sd^R$x%m#i_U`7,Qh~W%_rt`%%=idQV%-`T]`%_rt`%S#S&i}[R7.dooq%c^Xr%<b#Tzjn)/hZST&gxkT&a#EiT]P*"),
(rowData% "w5;A[7v#0x5Q#|$o8~#G]7q#AS:Kn#p8q#.g;;Q$T:w%T$z<w#d#h;<R$jBe#HWAv#e#}CIX&kBd#Gl6g$9~7(4SJl$(c90<u:z$5TJm$'l=v#e#zLw#d#uAw#d#{Lv#e#p6IX&UQ#JW&mDJW&VQ#IX&!oxyo#bnTh#;A}[rj&#a]mh#bnTh#x$n$s~q]5$]qYV#^SqU#/h#yR^w)%XVvDYh^DFb#yaXY*&Tkc3U|y2]%$wgs_0'!!c$>VeR^.+lo}]#k^g^#3]$Phks-,pZbo#oxyo#^$a%cR]j6"),
(rowData% "S:w<Q.g;o*x#T:u%_'z<k(-h;R#}(_>]+a${<~&u,r?o%o%`>x&T$VA]&q(s?b+W#jBd*g,WA[&p(}Cx$o#kBU&b%~CS;h:t:l@s(W<v%^'fKeDd#X<x',k=j#h,gKe)_,~>b&d&b@s'f$zL`#{(XCk.S)kD}=y8_NhJt1}La#z(aNiJu1kKxKx*%!!w<Q.ezxu~$&!Tkc3e.e%]p]yb#'^rf.XVvDm)q(wenQS#(b^y?]qYV#]&V/qSete#)fx]Q#a]mh#Y#s'cWt_>*jdpc#ewPz#U'i'TcWgF+n~Su#icd]$p.u%_]SUc#,rjgW$m}vn$~(r#etXzD-vUzi$qiZQ%S;h:oTptp%")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo128
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo144
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "-,~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6S&!#$%&'(d#f#h#j#l#n#)*d#]8]8]8]8]8]8+g1")
private noncomputable def path1 := certify_kernel% (routeData% ",,~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$_xxTf6q%!#$%&'d#f#h#j#l#()d#*d#]8]8]8]8]8+x2m#")
private noncomputable def path2 := certify_kernel% (routeData% "$,mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$|wxTf6D!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#")
private noncomputable def path3 := certify_kernel% (routeData% "!,!TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8TiSRY)!#$%&'()*d#f#h#j#l#n#p#+]8]8]8]8]8]8]8")
private noncomputable def path4 := certify_kernel% (routeData% "*,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8}$!#$%&d#f#h#j#'(d#)d#*d#]8]8]8]8+Z4l#o#")
private noncomputable def path5 := certify_kernel% (routeData% ",1TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$|[`xT$a%q%!#$%d#f#h#&'d#(d#)d#*+,q2e#g#-j#V-V-mCcCcC./0")
private noncomputable def path6 := certify_kernel% (routeData% "'3mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8_xxTf6h#x#!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-d#.d#/d#0h#kGkG12zDo#r#")
private noncomputable def path7 := certify_kernel% (routeData% ")/eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8fiSRY)_xxTf6l$!#$d#f#%&d#'d#(d#)d#*d#+d#,]8-j#q@m@.c?n#q#t#w#z#")
private noncomputable def path8 := certify_kernel% (routeData% "!,!TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8TiSRY)aw^hx:!#$%&'()d#f#h#j#l#n#*g5g5g5g5g5+")
private noncomputable def path9 := certify_kernel% (routeData% "*-~X`xT$aY`xT$YjSRY)Y[`xT$RlSRY)_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$}$!#$%d#f#h#&'d#{/{/()*q2e#g#+j#V-V-R>,b;")
private noncomputable def path10 := certify_kernel% (routeData% "--~X`xT$aY`xT$YjSRY)pkSRY)p]`xT$_xxTf6TZ`xT$fZ`xT$wZ`xT$rY`xT$S&!#$%d#f#h#&'d#{/{/()*q2e#g#+j#V-V-R>,b;")
private noncomputable def path11 := certify_kernel% (routeData% "!-!TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$!#$%&'d#f#h#j#({/)*+V-e#g#,j#V-V-R>w=w=")
private noncomputable def path12 := certify_kernel% (routeData% "&-TiSRY)TZ`xT$|jSRY)|[`xT$_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$g#!#$d#%d#&d#'d#()*d#f#+i#s+s+,S>q#t#w#")
private noncomputable def path13 := certify_kernel% (routeData% ")-TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$l$!#$%d#f#h#&'d#()*V-e#g#+j#V-V-R>w=w=,b;")
def fs : List Pattern := [[[2,3,14],[6,7,16],[8,9,16],[11,12,18],[0,14,18],[0,18,12]],
[[2,3,14],[6,7,16],[8,9,16],[11,12,18],[12,13,0],[0,14,18]],
[[3,4,15],[5,6,15],[8,9,17],[11,12,13],[13,0,18],[17,11,18]],
[[0,1,14],[2,3,14],[7,8,17],[10,11,12],[12,13,18],[17,10,18]],
[[7,8,16],[9,10,17],[0,14,20],[14,3,15],[5,16,15],[15,17,20]],
[[0,1,14],[2,3,14],[4,5,15],[8,9,10],[12,13,19],[15,16,19]],
[[0,1,14],[2,3,14],[4,5,15],[6,7,16],[16,9,20],[14,15,20]],
[[0,1,14],[2,3,15],[3,4,15],[10,11,19],[12,13,0],[14,15,19]],
[[0,1,14],[3,4,14],[7,8,17],[10,11,18],[12,13,0],[9,18,17]],
[[0,1,14],[3,4,14],[5,6,16],[8,9,17],[12,13,0],[16,7,17]],
[[0,1,14],[12,13,18],[14,3,15],[15,6,16],[16,9,17],[17,11,18]],
[[0,1,14],[5,6,15],[8,9,17],[10,11,17],[12,13,0],[14,3,15]],
[[0,1,14],[5,6,15],[7,8,17],[9,10,17],[12,13,0],[14,3,15]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,17],[11,12,13],[16,8,17]],
[[2,3,14],[5,6,16],[7,8,16],[10,11,12],[12,13,18],[0,14,18]],
[[0,1,14],[4,5,15],[7,8,17],[9,10,17],[14,3,15],[11,19,13]]]
private noncomputable def ts : List Trace := [path0,
path1,
path2,
path3,
DiskCover.Shared.path13,
path4,
path5,
path6,
path7,
path7,
path8,
path9,
path10,
path11,
path12,
path13]
private noncomputable def db : List (List Row) := [(rowData% "[7<&x5/c$o82>]7;%S:':p85%g;!w#T:S&f#z<Ge#h;!v#_>|#-{<Hd#}C+CkB}#.bER%h$~C,DuFV#7cE6R#b9&9t:Z&NSJ^&5}>}#.yL|#-WC|#-zL}#.}Ef%g#qOg%f#p6Gz#WJ_&6rOf%g#q6V#7cGU#8#Tqzj%~[q^%.g$V~pj.$PVhX%zp^{$+:eilw$%{jTv$vUzi$;6ig`k%&w~pd$rjgW$S&2gr|p6'sd^R$n~Su#G3}iVm&(oxyo#jdpc#U#p#eqo],,Tkc3~UY's#7eQf|*-!!]%t#sZis2.~UY'Tkc3k#<V[`c*"),
(rowData% "[782x5f#y#o8!B]771S:14p81/g;Kk#T:t$`%z<d#Fh;Lj#_>j#Y#{<e#E}C6l#kBk#Z#bEy%;~C5m#uFZ#*cE'T#b923t:V%}$SJf%j$}>k#Z#yLj#Y#WCj#Y#zLk#Z#}Er%9qOs%:bGY#)p6Z#*q6.Q$XJg%k$sOr%9#PVhX%zp^{$OZ$u{^].${jTv$vUzi$72c~R~$%w~pd$rjgW$A&_iih%&sd^R$n~Su#p%t#Xcyp6'oxyo#jdpc#9EaTWs&(k^g^#fx]Q#'~#PmRU,,!!P$3}Ul],-~UY'Tkc3e%R#}dg{3.Sql8XVvDT#]#ipUb*"),
(rowData% "w5)S#{GZ#)[75n#x5{%<o8,I]76o#S:X$-p8+Jr?Lk#`>W$.VAt$a%s?Kj#jB10WA13}C72kB!AbEf#x#~C81t:W$.fKX$-}>X$-gKW$.tAV%|$WC24^Nf%k$}EZ#)sHY#*p6r%:rOs%9aNg%j$PF.R$sOr%:!XVvDSql8R#[#V[z[*#Tkc3~UY'g%S#cfjZ4$!!@F{wTa%%~UY'Tkc3}#>}ka[,)jdpc#oxyo#[#w#e`YX-*n~Su#sd^R$p%u#Xcyp6+rjgW$w~pd$A%_iih%,vUzi${jTv$71c~R~$-zp^{$PVhX%OY$u{^]."),
(rowData% "w5{/v,{Gq@w:g;w.Z)T:z/w,z<X*V0h;v.Y)_>'T4{<W*U0r?|Ji0`>(S4VAf&R#s?Q#|&jBt'FWAc%W(}CQ%p9kBu'EYH_&Y,vFV-o&l6z/w,SJ{/v,u:{/v,TJz/w,b@PLj+tAT#V'^NSMe&kDV-o&aGU-n&tH~Dl0rOPEm0aNTMd&mDS*R5sO~Dl0!!!mNP0uUvV~&&fx]Q#k^g^#S#R4VpQZ~#'jdpc#oxyo#n&{(Rw[RL(n~Su#sd^R$^*}%VytdP#)rjgW$w~pd$vJj%}PXxg&*vUzi${jTv$h'z%Z]hVD+zp^{$PVhX%b$b'VqPt?,~[q^%Tqzj%s$f:ur`^q$/hZST&mo]a&e1j'yn`vu#"),
(rowData% "w5rn$dS+{Giz$YJS:!$T:}P+XV#z<k^({q#jBX)Ve'WAlc&VZ$}CUJRX$kBlX$U3bEh<yZ%~Cla'xZ%uF|S$}`$cEi<xZ%YHhz$ZJvF}S$|`$rAmc&UZ$xLlc&VZ$VCeQ$~R'iDsZ(wR#]NW]*XP&n6sn$eS+UJ|y%lb&fR#Z[#vp&VJ}y%mb&w:|P+YV#iKPV'b[%n=j^(zq#|Lmc&UZ$jK}y#R|%kK|P)nAaNX]*WP&iR#Y[#wp&!k^g^#hTkKu-n|+um[}YS#%Tkc3!!$Wl],&!!}P+XV#w}Tk`P#'!Tkc3k^({q#ySmd`B+lo}]#oxyo#d[&]o)k~oU_M,pZbo#sd^R$rR%{u#o}jsj3-tutQ$w~pd$U|'!ZSqqa?.xaXd${jTv$dh#zJyl{ho*/|{ku$PVhX%jGrf#_s}Q`*"),
(rowData% "w5;}#{GU$#g;r#U#T:<|#z<9Gh;DC_>=;{<u$f#r?)=`>><VA6Cs?*>bEJ)~C5DuFi#s$cEI*YH,R#vFI6l6<|#SJ;}#u:;}#TJ<|#Y<P#y#l=[$_$hK]#W&uA5DkD6CbG?W%tH{#OUQ#[#X&kK[#X&VQ#]#W&!{jTv$vUzi$p${#PxWp2&a]mh#[wc[#W#S%{zon2']qYV#W]PJ,j#gV[|)(XVvDSql8X$Q$Zbdl0)Tkc3~UY'6#{TsQ$*!!>'u[wU%-diW:i}aF6<_T[l%.hTkKmitW#@{$q`Wp0/lo}]#qTXj#?g#mjzV*"),
(rowData% "w5IX%[7#&x5#!o8),]7)%S:%&p8%%g;S#.T:d#t#z<7%h;(9_>=M{<BMjB#!kB_&@l6LW%~7,!SJU#X%c9.'u:i#q#TJt#j#Y<N.l=+R#hKC^#P?>N{L=M|L>NYC[&?hR#o%/XJ{$l#kKD_#iR#n%0!_rt`%[ix|$IX%m]QY2#PVhX%W}ek$%&ihr:${jTv$ScRY$1(yeVr#%w~pd$~vnv#)!oa^D&sd^R$pZbo#h$h#Xe|h0'oxyo#lo}]#1=V_ze%(k^g^#hTkK&z#_nVd++Tkc3!#!Wl],,!!_&@ybTU8"),
(rowData% "w5!$[7r(b$x5m&^)o8v&|-]7Z+h#S:X#S)p8u(&g;u%`'T:T+w#h;w:X-}C~8q:bES&o%~CS%h#uFj)](cEW,l,l6}$P#~7f${%SJ7z&c9|#y-u:d(%gKc*t-v:v%a'Y<l>v'hKeB8kDT<W9}E]0}(TQ#`JZ2bGk)[(p6j)](XJ8{&kKvJ_-VQ#aJY2!ewPz#vpwR#!$Wl],#a]mh#fx]Q#U$p+cXURR#$]qYV#b^y?c&f/Pc`lg#%XVvD^rf.})~(qYc]U#&Tkc3!y.h%kkPUe#'!!w:X-et]it$,jdpc#ewPz#~8q:aVk]j%-n~Su#icd]$W)V$XseYF.rjgW$m}vn$r3`&gew`{#"),
(rowData% "w5j1|(x5Y1[)z<W-x,h;cHd6_>Y%v-{<X-y,r?].b3`>Z%w-VAT(p&s?B_)jBq-9WAr'R*}Cg-i&kBQ,q'bEq'R,~Cf+Q#uFl)oDcEn8|-l6cHd6SJbHe6X<bHe6TJcHd6b@|.T,tA1`%^N_/r(kD~#f%}E}2{#qO|0k#bGm)nDp6l)oDZCn#W'sO}0j#aN^/s(!sd^R$~vnv#j1|(_p{cy##sd^R$n~Su#Y1[)qwqTx#'XVvDdiW:Z=^A]PWei&(Tkc3`}s(})MovsqG)!!g1j'c}dhr#*`}s(Tkc3u(m$mPwvF+diW:XVvD}'i)Zw}mR#,hTkK]qYV#e#Z,yQu]V#-lo}]#a]mh#t%P+u|afS#.pZbo#ewPz#[@q8oSyrW&"),
(rowData% "w5^2[)x5W0t(z<b+U4h;}H^5_>En({<s)P&r?Z&b)`>k%T*VAg)n's?#g*jBP+0WA[&s'}Cu5R'kBh3Z-bEe1c1~Ct5Q'uFf*aCcEd1b1l6}H^5SJ|H_5X<|H_5TJ}H^5l=o#V0~>t$d#zLV#p.uAY%%XCi*h-_N^'m-bGg*`Cp6f*aC}LU#q.e@W&S#aN_'l-!sd^R$~vnv#^2[)To^e}##sd^R$n~Su#W0t(TYf^r#'XVvDdiW:k?dG_cit['(Tkc3`}s(}(n${reqG)!!u)B_k~}I*`}s(Tkc3e)w${fp]J+diW:XVvDs&R(y~izH,hTkK]qYV#]$]2V|_Yv#-lo}]#a]mh#`&a,ojRyZ#.pZbo#ewPz#z9}3onTk^%"),
(rowData% "w5XCU1{Gi'y(g;P$:T:U#ZDz<e#g#h;~#9_>bFu9{<d#f#}Cf'P#kBj'zHbES&f&~Cg'OuF^$n%cEw)z#YH4l$vFk$w#l6WCV1SJXCU1_G-w#qHz'[&oOX(e$UJWCV1v:V#YDhKRBT5iKQBS5P?cFt9{L`&yL|La&xLYCk'{H`Nz+}%aN{+|%PFr%c(sOW(d$!!!qH[*R{kt_&&hTkKk^g^#JsDmfdvr%'lo}]#oxyo#;N}qqe'(pZbo#sd^R$vG_8u_pUr&,[ix|$_rt`%Q-zGZkm[[&-`T]`%c^Xr%c#f'wPl|=.dooq%gxkT&i'j'}[xsH/hZST&muff&}$E_TwU1"),
(rowData% "[7^'].x5|AQ%o8p'i+]7t'|.S:f7d)p8q'h+g;d(P#T:e#z/z<b'b'h;e(O_>%^({<k'-r?Q%[,`>sLc&VAa*d(s?R%],uF]6oBcE`*e(l6q-l?~7T-BSJt8{>k=)o'}>nL{#gKwLj)tA`*e(^Na*d(}Ea*d(_N`*e(bG[6nBp6]6oBXJu8z>y:R6a7kKvLk)#w~pd$himb$[GZ+qq^S^&$sd^R$d}YP$f-d%]Vlh`#%oxyo#`cvm#t1|2unw{k$&a]mh#[wc[#~&z.wRSyh#']qYV#W]PJR#b(ugbpB(XVvDSql8g'j(e^hVM)Tkc3tT`1qIx'sncPW&*!!c-w%Viqh]#.[wc[#k^g^#{-TITxjlz%"),
(rowData% "[7P#Jx5W#P%o8DH]7b#*S:^#w#p8CGg;%@T:^#9z<?2h;&?_>='{<(9r?E=`>m#~%bE2U#~CF>uFq%Q#cE1V#l6h$|#~74Q#SJV$P%k=:*}>OV&gK8^&b@F>^NE=kDE=_NF>bGp%R#p6q%Q#XJU$~$y:m$^#kK7_&#_rt`%~[q^%)y%Pbry5$ZWb}$zp^{$?P#im{U(%Vl}k$vUzi$Q$P#}mUp-&w~pd$rjgW$b#(ZzSR)'sd^R$n~Su#;/mtgY%(oxyo#jdpc#7?k{[R&)k^g^#[wc[#Hl&ezpz7-!!V#9a`Uv'.tT`1Tkc3a%&iaTR1"),
(rowData% "w5e#U#{GP#m#g;i#JT:d#V#z<C_&h;h#I_>%.{</%r?'0`>)1VA=#s?(/jB`#&WA#Y$}CIAkBH7bEOl#~Ca%El6d#V#SJe#U#u:e#U#TJd#V#l=R#Y&~>.&zL^#V&XC:4kDf$g#_N}#x#~EP#m#tHOl#}L_#U&wA@]$aN|#y#!!!e$8]Q`h.&[wc[#k^g^#&P$cxRx+'`cvm#oxyo#[$e%y[nq6(n~Su#sd^R$3*aRzV$)rjgW$w~pd$/#RPji#*vUzi${jTv$71c~R~$+zp^{$ZWb}$b#U$icxR/,~[q^%_rt`%#W#yWcQ(-SwTp%c^Xr%a$b$eP^a2"),
(rowData% "w5[k&^S'{Go}$|X$[7`'[$x5P)|)o8Q$`(]7a']$S:T%b'p8V&s$g;qT#SR&T:yv)}^'z<{~(vKh;pT#TR&jBcr$kq&WAz~(wK}Cvs${`(kBbr$jq&YHpT%]U#vFz>zU'b9S$m%t:|y)jX'SJR|)}T'k=z~(wKyL{~(vKtA{~(vKzLz~(wKkDws$z`(aGvs${`(bGsb%~Y#tHR(qS#rOth%_(q6]d&]['XJQ|)|T'sOuh%^(!k^g^#[wc[#ll#[])RXU^YH#]qYV#W]PJo#Y,kw}ZV#$XVvDSql8_%S&{|Xf<%Tkc3~UY'Z)n$aVVtH&!!k{*y[#ocfPxO'tT`1Tkc3Zz']V%VR|i]D+`cvm#oxyo#h]&cm'_{fg|E,d}YP$sd^R$Yg'an#gU`gb?/|{ku$]cow$lr%nP&VYq[V>"),
(rowData% "w5|$Z%{Gb#f#[7+*x5+-o8/*]7$3S:93p80)g;W#?T:X#x#z<1Q#h;N$_>5j#{<]%X#r?c#S#`>6k#bEc#g#~Cb#T#l6X%|$~7*,SJ`%s$X<,>k=z$'gKq$7b@b#T#^Nc#S#kDc#S#_Nb#T#WJa%r$x:?]$jKp$8PFb#f#uHc#g#!w~pd$himb$`&s#qkjq9#icd]$d}YP$5%q|iY$$ewPz#`cvm#-+aucq#%a]mh#[wc[#+;u~gR%&]qYV#|ZVT#!h$ore|.'XVvDxorB>OZhcP((Tkc3tT`1w$3PYai/)!!w#8etgb+-[wc[#k^g^#!k$Vfkt.")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo144
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo160
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% "'/TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8x#uUZfo3k[`xT$|[`xT$!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#,PB-v#.d#")
private noncomputable def path1 := certify_kernel% (routeData% ",-TiSRY)TZ`xT$fZ`xT$wZ`xT$Yxdcc&uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,")
private noncomputable def path2 := certify_kernel% (routeData% "(-TiSRY)TZ`xT$fZ`xT$_kSRY)_]`xT$|wxTf6~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#()*{/e#g#+j#V-V-R>w=,s<t#")
private noncomputable def path3 := certify_kernel% (routeData% "&-TiSRY)TZ`xT$fZ`xT$_kSRY)_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$g#!#$d#%d#&d#'d#()*d#f#+i#s+s+,S>q#t#w#")
private noncomputable def path4 := certify_kernel% (routeData% "(-TiSRY)TZ`xT$fZ`xT$_kSRY)_ydcc&^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#()*{/e#g#+j#V-V-R>w=,s<t#")
private noncomputable def path5 := certify_kernel% (routeData% ",-TiSRY)TZ`xT$fZ`xT$wwdcc&|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,")
private noncomputable def path6 := certify_kernel% (routeData% ",-TiSRY)TZ`xT$fwdcc&k[`xT$|[`xT$uUZfo3~X`xT$aY`xT$rY`xT$mX`xT$q%!#$%&d#f#h#j#'()*a*e#g#+j#V-V-R>w=w=w=,")
private noncomputable def path7 := certify_kernel% (routeData% "/5aw^hx:^e}ns8rY`xT$TZ`xT$fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$mX`xT$~X`xT$aY`xT$TiSRY)Y[`xT$k[`xT$|[`xT$YjSRY)f&v&!#$%&'()*d#f#h#j#l#n#+q#,d#-d#.w#w=w=/01R;e#g#2n#VI}H34")
private noncomputable def path10 := certify_kernel% (routeData% "&,TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8g#!#$d#%d#&d#'d#(d#)d#*d#+q9h#k#n#q#t#w#")
private noncomputable def path11 := certify_kernel% (routeData% "*/eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8#_xxTf6}$!#$%d#f#h#&'d#(d#)d#*d#+d#,T4-j#q@m@m@.Q>o#r#u#x#")
private noncomputable def path12 := certify_kernel% (routeData% "&-TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3g#_]`xT$|wxTf6_kSRY)!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+w=e#,v#a*")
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
private noncomputable def ts : List Trace := [path0,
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
private noncomputable def db : List (List Row) := [(rowData% "w5b$/{GA^&g;-OT:c$0z<4d#h;.P#_>a#^#{<3e#r?o%g#`>`#_#VANDs?AJ}C!$bE,<~CY$JuF3>cE+;YH7(vF'5l6c$0SJb$/u:b$/TJc$0b@|$`$^N}$a$uAMCkDNDbG:)tHX#X&rOp#~%mD]#n#sOq#P&aN|$`$!oxyo#jdpc#S%l&ybT~=&Tkc3~UY'V$ARUY[-'!!@5{wTa%(~UY'Tkc3N(yfck&)Sql8XVvD_$u$PmoZ4*W]PJ]qYV#.m#{ccZ*,bnTh#ewPz#!$ehs&-pZbo#uok{#~#e#{XZd..tutQ$yZ~^$=$Rc[S%/xaXd$}ubp$=/{pdd%"),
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
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo160
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo176
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
private noncomputable def path0 := certify_kernel% (routeData% ")2mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)l$!#$%d#f#h#&'d#(d#)d#*d#+d#,d#w=w=w=-./d#f#0l#1REr#u#x#")
private noncomputable def path1 := certify_kernel% (routeData% "*3TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$_xxTf6m$}$!#$%&d#f#h#j#'(d#)d#*d#+d#,d#-./]8e#g#0n#V-V-V-sKsK12T0")
private noncomputable def path2 := certify_kernel% (routeData% "!1!#mX`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#/w#Z?0Z?Z?Z?Z?Z?")
private noncomputable def path3 := certify_kernel% (routeData% "',TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_ydcc&^e}ns8x#!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#")
private noncomputable def path4 := certify_kernel% (routeData% ".0TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&R^`xT$^e}ns8rY`xT$mX`xT$~X`xT$aY`xT$e&!#$%&'(d#f#h#j#l#n#)*d#+a*,f#-d#.d#kCcCcCcCcCcC/u<")
private noncomputable def path5 := certify_kernel% (routeData% "',TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8x#!#d#$%d#&d#'d#(d#)d#*d#]8+`8i#l#o#r#u#")
private noncomputable def path6 := certify_kernel% (routeData% "!.!fZ`xT$wZ`xT$Y[`xT$k[`xT$dlSRY)^e}ns8eiSRY)_]`xT$p]`xT$R^`xT$_kSRY)!#$%&'(d#f#h#j#l#)q2q2q2q2*+,g5e#g#-m#V-V-w@")
private noncomputable def path7 := certify_kernel% (routeData% "'.eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3x#p]`xT$R^`xT$^e}ns8pkSRY)!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,Z?e#g#-x#V-V-")
private noncomputable def path8 := certify_kernel% (routeData% "--~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wwdcc&|[`xT$_]`xT$p]`xT$_xxTf6S&!#$%&'()d#f#h#j#l#n#p#*+d#R;R;R;R;R;R;R;,z2")
private noncomputable def path9 := certify_kernel% (routeData% "&-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$kxdcc&p]`xT$_xxTf6g#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#")
private noncomputable def path10 := certify_kernel% (routeData% "&-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Yxdcc&_]`xT$p]`xT$_xxTf6g#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#")
private noncomputable def path11 := certify_kernel% (routeData% "'-~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|xdcc&_xxTf6x#!#$%d#f#h#&'d#(d#)d#*d#+d#R;R;R;,b8k#n#q#t#")
private noncomputable def path12 := certify_kernel% (routeData% "*.mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$tUZfo3TZ`xT$fZ`xT$wZ`xT$TiSRY)}$!#$%&d#f#h#j#'(d#q2q2q2)*+g5e#g#,m#V-V-w@-u<")
private noncomputable def path13 := certify_kernel% (routeData% "+.mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$tUZfo3TZ`xT$fZ`xT$wZ`xT$TiSRY)`%!#$%&'d#f#h#j#l#(q2q2q2)*+q2e#g#,m#V-V-w@m@-")
def fs : List Pattern := [[[0,1,14],[10,11,18],[11,12,18],[14,3,20],[15,6,20],[14,20,18]],
[[0,1,14],[2,3,14],[5,6,16],[6,7,16],[12,0,19],[16,17,19]],
[[0,1,14],[2,3,14],[3,4,15],[8,9,10],[10,18,20],[14,15,20]],
[[0,1,14],[9,10,18],[10,11,12],[12,13,19],[14,3,20],[18,19,20]],
[[6,7,16],[9,10,11],[0,14,19],[14,3,15],[5,16,15],[11,18,19]],
[[8,9,10],[10,11,18],[12,13,19],[0,14,19],[14,3,20],[18,19,20]],
[[0,1,14],[3,4,14],[6,7,16],[8,9,16],[9,10,17],[11,12,17]],
[[0,1,14],[3,4,14],[7,8,17],[9,10,17],[10,11,18],[12,13,18]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[6,7,8],[12,13,0]],
[[0,1,14],[2,3,14],[5,6,16],[7,8,16],[8,9,10],[12,13,0]],
[[0,1,14],[2,3,14],[7,8,9],[9,10,17],[11,12,17],[12,13,0]],
[[0,1,14],[2,3,14],[6,7,17],[8,9,17],[9,10,11],[12,13,0]],
[[0,1,14],[2,3,14],[3,4,5],[8,9,17],[10,11,17],[11,12,13]],
[[0,1,14],[2,3,14],[4,5,16],[6,7,16],[7,8,9],[12,13,0]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[9,10,17],[17,11,13]],
[[0,1,14],[2,3,14],[3,4,15],[5,6,15],[12,13,18],[16,9,18]]]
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
DiskCover.Shared.path18,
DiskCover.Shared.path19,
path12,
path13]
private noncomputable def db : List (List Row) := [(rowData% "w5l9w*{GIl.[7n'4x5f$Q)o8l'L]7_$z+S:U$b4p8m'KT:})n4`>qLZ*}C_*e5bET$s+~Cn%]$uF7q+cE`*o#YHJm.vF~2Y(l6T<t#~7a%i+SJd?r)iDn&p7{E{'p%oO[#c;|E2p)`Gg3f%pOv3X-VJ_5f-w:v'RGgR#f/j;Q?pLY*hR#qLZ*XJV,Z5iR#Y?a3sOT5jF!w~pd$~vnv#f:t%s`~mh$#sd^R$z[[e#U*n(wcVRS#$oxyo#vpwR#^%~*{SQuN%k^g^#rUeAg%^5ggqi~#&]qYV#diW:})n4qSirR$)!!qLZ*RXt_t&,diW:]qYV#_*e5ig]qV$-hTkKa]mh#j#P.Za|hZ#.lo}]#ewPz#v*a-Z]RWf#/pZbo#icd]$U2c(inhRt#"),
(rowData% "w5!$[7?y(x5U>,o8^&e']7Cx(S:U(R#p8c$S'g;h.U#T:X,l+z<~'W7h;i.V#_>X#Q*{<X+Q#r?c%z'`>V.q#s?P1g*uFf)}Cl6DY*~7c#!SJU$Z*c9{#1u:Q&k*TJV$Y*l=W%Z8~>`,Z#zLi/d9P?|$V'c@b4j${La7j$bGg)|Cp6c=})UQ#xDP<}LxDP<VQ#yD~;!{jTv$ScRY$!$Wl],#m}vn$rjgW$t>T)Tm~dU%$icd]$n~Su#Q'd#ckS];%ewPz#jdpc#r%Q&gyXn<&a]mh#fx]Q#`$r,R^gXW#']qYV#b^y?i(Q6ydR~Y$(XVvD^rf.a,S+sPrle#)Tkc3!i1Y&o~Uqr#*!!P1g*}fdRp#.fx]Q#a]mh#f)}CiUs]o%"),
(rowData% "w5sS&S~#[7y8`*x5Z.}3o8kS#X%]7n#VIS:c=g6p8n.s:g;wQ$qh$T:rf$]h&z<_|#{|#h;rX&]b#_>w>qk${<^|#z|#r?lERf$`>v>pk$VAdT%{Fs?mEQf$~Cmh#W`+l6|`&Vl#~7Y7t@SJXv&`Lc9zFz=u:R^$pe&TJUg#mR'v:p4Q9Y<{V$|y%hKYs#Pc&uAeT%zFkDdT%{FlDwk#]i*hR#vk#[i*XJQ`%[V&kKZs#~b&iR#wk#]i*!!!sS&S~#Xrub}6#!Tkc3TEm+Z}xZ{%$^rf.XVvD{Q#_Lchx_r(%b^y?]qYV#s0ZOe|nVP'&fx]Q#k^g^#z5}P){Zd]hE'jdpc#oxyo#d[$X`%X_~z]6(n~Su#sd^R$f_#u>acyQa))rjgW$w~pd$dc#n'wk]gT)*vUzi${jTv$v_$Uo#XshTc0-`T]`%eifl%mh#W`+kXTmqQ#"),
(rowData% "w5~U%Sb#{Gs?W_$g;j'b6T:ZR+rr$z<Z1xY#h;k'c6_>}OtN{<Y1yY#r?Rh#|2`>|OuNVAen#m8s?Qh#}2jBd&w|&WAdn#l8}CS`#su$kB[]$g#YH^h#wJvFxa#x[$l6PV%Tb#SJ~U%Sb#VCqa$^~&iDwv#Y#oOhX&iP'jDr8ht$`Gs8it$aGVJn9sHkIad#TQ#pr#pKWJPV%Tb#x:YR+sr$hR#Z{'vT&sOiX&hP'VQ#qr#qKiR#Y{'wT&!oxyo#jdpc#[g$[p%a}hvc8&Tkc3~UY'o{*UX%RUWmuQ#'!!u6fE_{vs_$(~UY'Tkc3s@T-clm{k%)Sql8XVvDT9w=iZkg}%*W]PJ]qYV#c(kIy^m]c&+[wc[#a]mh#xr#Zf&c}whW:,`cvm#ewPz#`l%Zw$k]]`T9/xaXd$}ubp$Wy$Qb#i{rVS2"),
(rowData% "w5c9k={G)*S:#!g;s#y+T:dEX(z<d+y*h;r#x+_>l+T({<W$d0r?p*Q#`>a'j(VA[2f's?T4h,jBQ'b6WA]2g'uF!#cEm9]&YH*)vF!$|>]&8`@b+k-xLV'Q.VCR'c6{EQ'b6n6b9j=UJ}Ke-SQ#j4V2VJ|Kd-w:gEW(iKg(m3n=m-k'|LU'R.jKf(l3PFj4V2VQ#k4U2!iTy}%dooq%Z9s=]b~e}%%RbuR%W}ek$#!kVS&&}ubp$xaXd$pCR2ZeoaT&'yZ~^$tutQ$W-Om]{lZ#(uok{#pZbo#t-`*wtywk#)qTXj#lo}]#`%l)Xhe{K*mitW#hTkKw#~1igv]t#+i}aFdiW:Z-z0wtlXR$.!!m9Z&u[m]n$/~UY'Tkc3*'{ht5"),
(rowData% "w5d.Q*{GV$W)g;Y#f&T:aLx+z<R$d)h;Z#g&_>e(^({<Q$e)r?q+b$`>d(_(VAP.k-s?p+c$bEn%e-~Cj2}$uFf)g,cEU-v*YHp%_$vFh#v&rA~-j-hDP.k-iDk&h0{Eu0l$oO`5V3`GP+n'rHk#y&SQ#j,Fo6e.R*VJp2Y%TQ#]&v&WJq2Z%x:`Ly+hR#o;S/sOa5U3VQ#_(R&iR#n;T/!oxyo#jdpc#^,Y1wuQsP$&Tkc3~UY'VK`0VbTft&'!!]%|$sZis2(~UY'Tkc3c&V#PUpb8)Sql8XVvD]%{%Xy_q;*W]PJ]qYV#_$}/ivraj#-pZbo#uok{#Y6c0}yX[r$.tutQ$yZ~^$l4o#ynu]R$/xaXd$}ubp$Y'h$V^VZ?"),
(rowData% "w5]#M{G6k#z<e#Hh;[#N_>F]&{<d#Gr?)]#`>Y#OVAGT#s?-j#jBh#CWA:[#}Cb#,kB/l#bEf#=~C_#;uF?d#cE]#(YH5j#vF}%w#l6[#NSJ]#MX<]#MTJ[#N~>6[%b@60zLI}$uA0*XCW#u${LJ|$YCP%5lD&2`NS%&PF,8cG^%3aNT%%!!!q#>RPpq*'lo}]#k^g^#*u#}UZo*(pZbo#oxyo#?e%XZYz0)tutQ$sd^R$b#.oRX[)*xaXd$w~pd$S#7yjXQ(+|{ku${jTv$O~#{WT{,,[ix|$ZWb}$p#b#i~am,-`T]`%_rt`%)W#P^uQ(.dooq%c^Xr%>^#}`ya)/hZST&gxkT&i%.ayuz0"),
(rowData% "w5Y#M{Gs$W%z<2[#h;Z#N_>_#Y#{<1]#r?a&6`>^#Z#VAX#:s?^#LjBHV#WAl#+}CQ#X#kBS#IbE)a#~Cp#'uFOX#cE)b#YHf#,vF8U#l6Z#NSJY#MX<Y#MTJZ#Nb@Q%`#tA6/^Nm$o#XC.-kDa${#_Nl$n#lD4|$~E2$rOC{$cG:#uH[#}$sODz$!k^g^#lo}]#i#U&P]tn4'!!k#/oZxQ*(U|y2Tkc3N$Zy}`&)Yh^DXVvDR%o#ejZP1*^SqU#]qYV#'e#o{_b)+bnTh#a]mh#ELsoZT(,fYhy#ewPz#U$0Rqza,-tutQ$sd^R$x#Z#}vky,.xaXd$w~pd$W#+Rb|T(/|{ku${jTv$OKXi]|("),
(rowData% "[7{1y(x5S1];o8]-k1]7S4Y%S:U,y:p8Q/Y-g;j']2T:[7[2z<|/}-h;w#U5_>v;U0{<],~/jBp3U3WAmLl*}Cf'U6kBq3V3bEP(p7~Cg'V6uFTKY0cE~'q7l6~;Q-~7X$n%SJw9q0c9u#`&u:R8R5TJv9p0v:a+n=Y<s%y$hKS/u:m=q%R$P?t2s8iKT/t:Q?mLl*vAlLm*cGSKZ0q6TKY0#V|Xe%~[q^%HVB{X`^k%$RbuR%zp^{$v(a.TPPUk#%}ubp$vUzi$W9o/w[Rg~$&yZ~^$rjgW$v<!_ZoU~$'uok{#n~Su#U.W)wlSQk#(qTXj#jdpc#j1U>Tql_k%+XVvDQf_>{:r;]yRqx%,Tkc3|yz,Z.~$ZRaz`#-!!g-j#cq[}]#.|yz,Tkc3TEg)uvyuu%"),
(rowData% "[7O5x5Z#n$o8=K]7V#(S:,Mp8B:g;:|#T:g$P%z<o%^#h;9}#_>J%{</Lr?T#6`>O8VA/y$s?S#%bEIZ%~Cz$Y%uFU&_#cEJY%l6{$a#~7'0SJt$n#c9%4u:p$Q$TJu$o#l=`%4~>(3zLZ%!c@!1uAZ%2{LY%!vAz$Y%lD{$Z%cGV&^#q6U&_##]qYV#UQrO,S%sgcv1$XVvDQf_>:Eovru&%Tkc3|yz,L5otgW'&!!P%R#}pyc1'|yz,Tkc3V%@]mlj1(Qf_>XVvD<HRPZU')UQrO]qYV#&L_sVp&*YlUb#a]mh#b#u$iXVz1-rjgW$yZ~^$t%!Zyc`5.vUzi$}ubp$[%z#yju_5"),
(rowData% "[7M7x5Z#|$o8;I]7T#*S:*Kp8@:g;8v#T:e${$z<i#f#h;7w#_>Z$9{<h#g#r?k$X$`>Y$:}C,q#kBb$3bECs#~C9r#uFl%'cE6r#l6w$a#~7'0SJp$n#c9%2u:l$~#TJq$o#b@j$W$WCk$X$XC)t#kD0$_N's#~E0!bG5s#`N(r#cGR&l#q6Q&m##]qYV#UQrO.d%qWtl3$XVvDQf_>:AZVjd&%Tkc3|yz,H3s|qo&&!!{$T#qh`}0'|yz,Tkc3R#2Z|Wi'(Qf_>XVvDBN}pbQ()UQrO]qYV#2q$Xfnu/,n~Su#uok{#W$_#wbl|.-rjgW$yZ~^$[#!smfe(.vUzi$}ubp$W%x#okUw4"),
(rowData% "[7S#&x5/z$o8O7]7R#5S:/Kp8J&g;9t#T:o%_#z<:t#h;:u#_>o%^#{<9u#r?J%`>/LVAR#6s?O8jB/{$WAS#%uFx$]%cEx$[%l6X%1~7$2SJY%!c9(4u:`%3TJZ%!~>`%4b@(3^NZ%!uA$1XCX%2_NY%!YCx$[%~Ey$]%cGy$[%q6x$]%#a]mh#YlUb#b#v$uekT2$]qYV#UQrO$Kcx^o&%XVvDQf_><GRPZU'&Tkc3|yz,V%7{csT1'!!R#!TWka'(|yz,Tkc3V%8{csT1)Qf_>XVvD<HRPZU'*UQrO]qYV#$Lcx^o&+YlUb#a]mh#b#w$uekT2.rjgW$yZ~^$r'!gqe`?"),
(rowData% "w55T&{GU&`#[73Nx5GMo8OF]7&^#S:U$l#p8BO_>b#`#{<P&Mr?5p#`>c#a#VAg$~$s?6q#jBB9WA,N}CV#'kB=LbEZ#o$~CO8l6]#U%~702SJj#u$c90,u:x#k$TJk#t$v:P&Ml=~%NuAp$R$XC%3_Nu$n#lD'1~E{$^#`Nt$o#PFU&`#uHV&a#!}ubp$vUzi$j&s$qhsX=#yZ~^$rjgW$Y#!ma[Z($uok{#n~Su#K9kc{a'%qTXj#jdpc#d#l$_WuY1(XVvDQf_>m$^$y_Wx2)Tkc3|yz,N1PgfV'*!!{$^#qh`}0+|yz,Tkc3L6otgW',Qf_>XVvD:Fovru&-UQrO]qYV#,V%XRiQ2"),
(rowData% "[7o-X'x5v,Z<o8s)]-]7S/n#S:^$P/p8l*j(g;S<iDT:S<hDz<l*k(h;^$~._>S/o#{<s)[-r?v,Y<`>o-W'}C['v4kBiK{.bE]'v4~C]'w4uFiKz.cE['w4l6p@^/~7e#h%SJ]?w2c9Jp&u:c>i7TJ[?v2Y<c>h7l=Jq&zL[?w2P?e#i%c@p@_/{L]?v2d@iK{.YChKz.cGhK{.q6iKz.#V|Xe%~[q^%HcAXtZhg%$RbuR%zp^{$`'m+}R^YZ#%}ubp$vUzi$z,e(Tdpsc#&yZ~^$rjgW$WV#!ehrpu''uok{#n~Su#z,d(Tdpsc#(qTXj#jdpc#`'l+}R^YZ#)mitW#fx]Q#HbAXtZhg%,Tkc3|yz,]Fz'eZ[{v%-!!i,!irZRX#.|yz,Tkc3]F{'eZ[{v%"),
(rowData% "w5DV&{Gn#,[7)Z#x5W#Mo8IV#]7+h#S:h#Ep8:[#g;b#,T:/h#z<f#=h;_#;_>?d#{<]#(r?7n#`>}%w#VA.Os?8o#jBo#+WA-P#l66W%~740SJGy$c92(u:W#s$TJHx$v:P%5Y<&2hKS%&m=,8P?^%3iKT%%YCn#,`No#+aNn#,uHo#+!{jTv$|{ku$Ka&y{yW5#w~pd$xaXd$`#.XT^Q)$sd^R$tutQ$S#3gX|z'%oxyo#pZbo#OQ$yPcS-&a]mh#bnTh#p#^#PctZ,']qYV#^SqU#)W#P^uQ((XVvDYh^D>^#}`ya))Tkc3U|y2g%*c[b|0*!!D@XQou%+U|y2Tkc3c#FauUY*"),
(rowData% "w5s$X%{GW#L[76V#x5f#+o8)a#]7MW#S:p#*p8)`#g;S#JT:Q#W#z<l#,h;HU#_>[#K{<X#9r?^#Y#`>_&5VA1[#s?_#Z#jBX#KWA2]#l6[#|$~7:$SJD{$c92!u:4{$TJCz$v:a$z#Y<..hKl$o#m=60P?Q%a#iKm$n#tHX#KrOW#LZCW#LsOX#K!PVhX%Qh~W%k#T&yR^b4#{jTv$|{ku$Q#LTqbT)$w~pd$xaXd$U#*cj]w'%sd^R$tutQ$x#W#]V}v,&ewPz#fYhy#U$/Rqza,'a]mh#bnTh#EKsoZT((]qYV#^SqU#%d#VXZb))XVvDYh^DP%n#w_[z0*Tkc3U|y2N#Zy}`&+!!i#2inkv)")]
theorem excludedAll : ∀ f ∈ fs, Excluded f := excludeAll_kernel% (fs) (ts) (db)
theorem excluded : Safe fs := safeOfExcluded excludedAll
end DiskCover.FaceProjection.Geo176
