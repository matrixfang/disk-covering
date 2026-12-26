import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo32
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "!0!#mX`xT$aY`xT$rY`xT$TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8~X`xT$TiSRY)!#$%&'()*+,-d#f#h#j#l#n#p#r#.u#e</e<e<") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "&,TiSRY)TZ`xT$fZ`xT$okSRY)p]`xT$R^`xT$^e}ns8g#_ydcc&r%!#$d#%d#&d#'d#(d#)V4h#k#n#q#*a*+r#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "+,TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$|wxTf6p]`xT$R^`xT$[WZfo3`%!#$d#f#%&d#'d#(f#)d#*d#y6+|6i#l#q#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "),TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)|wxTf6p]`xT$R^`xT$[WZfo3l$!#$%d#f#h#&'d#(f#)d#*d#y6y6+k5j#m#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "&,TiSRY)TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8g#|wxTf6T&!#$d#%d#&d#'d#(d#)V4h#k#n#q#*e<+p#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "!,!TZ`xT$^kSRY)_]`xT$p]`xT$R^`xT$^e}ns8TiSRY)|xdcc&a%!#$%&'(d#f#h#j#l#)q2*V-i5+d#_8]8]8") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "-*eiSRY)fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$^e}ns8S&!#$%d#f#h#&'d#(d#q2q2q2)Q0k#") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% ".*eiSRY)fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8e&!#$%&d#f#h#j#'(d#q2q2q2q2)o.") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% ",*eiSRY)fZ`xT$_kSRY)_]`xT$p]`xT$R^`xT$^e}ns8q%!#$d#f#%&d#'d#(d#q2q2)c1j#m#") (by decide +kernel)
def path9 := DiskCover.AngleDag.certify (routeData% "**eiSRY)fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8}$!#$%d#f#h#&'d#(d#q2q2q2)Q0k#") (by decide +kernel)
def path10 := DiskCover.AngleDag.certify (routeData% ",*eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3q%!#$%&'d#f#h#j#l#(q2q2q2q2q2)") (by decide +kernel)
def path11 := DiskCover.AngleDag.certify (routeData% ".*TiSRY)TZ`xT$^kSRY)_]`xT$p]`xT$R^`xT$^e}ns8e&!#$%&d#f#h#j#'(d#q2q2q2q2)o.") (by decide +kernel)
def path12 := DiskCover.AngleDag.certify (routeData% ")*TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$R^`xT$[WZfo3l$!#$d#f#%&d#'d#(d#q2q2)c1j#m#") (by decide +kernel)
def path13 := DiskCover.AngleDag.certify (routeData% "(*TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8Z$!#$d#f#%&d#'d#(d#q2q2)c1j#m#") (by decide +kernel)
def fs : List Pattern := [[[1,2,14],[6,7,17],[12,0,20],[14,17,20]],
[[3,4,15],[8,9,18],[12,0,20],[18,20,15]],
[[0,1,14],[2,3,14],[5,16,20],[16,8,20],[14,15,20]],
[[0,1,14],[2,3,14],[6,7,16],[10,11,12],[17,10,16]],
[[5,6,16],[7,8,16],[11,12,13],[13,0,19],[14,3,19]],
[[7,8,17],[9,10,17],[11,12,13],[13,0,19],[14,3,19]],
[[0,1,14],[2,3,14],[7,8,17],[11,12,13],[11,19,17]],
[[0,1,14],[2,3,14],[5,6,16],[9,10,11],[9,18,16]],
[[3,4,14],[7,8,16],[9,10,16],[12,13,18],[0,14,18]],
[[0,1,14],[3,4,14],[4,5,15],[8,9,16],[6,16,15]],
[[3,4,14],[6,7,16],[8,9,16],[12,13,19],[0,14,19]],
[[3,4,14],[8,9,17],[10,11,17],[12,13,19],[0,14,19]],
[[0,1,14],[5,6,15],[10,11,18],[12,13,18],[14,4,15]],
[[0,1,14],[4,5,15],[8,9,16],[5,7,16],[14,3,15]],
[[4,5,15],[7,8,17],[9,10,17],[14,3,15],[13,20,14]],
[[2,3,14],[11,12,19],[12,13,20],[0,14,20],[8,18,19]]]
def ts : List Trace := [DiskCover.Shared.path5,
DiskCover.Shared.path12,
path0,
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
path13]
def db : List (List Row) := [(rowData% "[7WV$Pp$x5hn%`[#o8vb#V@]7vEx^#S:vy#gT#p8t.pd%g;tV$t%T:wy#fT#z<lt#^Z#h;uV$u%_>_R#xq%{<mt#_Z#r?XHhP#`>qt#w/VAV#W&s?Ph'mS$jBk%f%WAU#X&}Cy'd#kBj%g%bEP)T$~Cx'e#uFQMs~&cE~(S$~7P{$Ub#b9mo#kt$SJlk&dc#}>~v$Rd%a@W`(SS#]NXW+|`$`GRMr~&n6in%a[#fR#jk&cs%VJmk&ec#_NWW+}`$gR#kk&bs%#m}vn$rjgW$pt'od#Zwxpu>$icd]$n~Su#nW$r?kZWa|,%ewPz#jdpc#lW$Y`$_kRac1&a]mh#fx]Q#|-[X#cVVzw'']qYV#b^y?X3hV#mp}dv'(XVvD^rf.{v$jg$q`c`Z4)Tkc3!yl$pBkRksb/*!!Vi'e~#a`rdb>+!Tkc3e$B]Q`h.,^rf.XVvD_$R$ZPUz0-b^y?]qYV#V#i%VcPy3.fx]Q#a]mh#QT#o|&ujqWi:"),
(rowData% "[7t/*x5_(QDo8d-Q)]7u/)S:a%Q6p8e-R)g;}%j'T:k+y#z<,Eh;u:Z-_>@?{<+Fr?T#-`>?@VA{+o<s?S#.jBq#V*WA~%g$}Cs(m-kBU7y%bE;u/~Cr(l-uFdDe'cE<t/t:z.X4W<r>n'fKoKh.sAz'U?VCe5~-oOh/VK`GeDd'n6^(RDfR#U>l>qOi/UKgR#V>m>iKnKi.#a]mh#fx]Q#f)xCq_awn%$]qYV#b^y?a$Y)wuTrF%XVvD^rf.u0~.eVlZS$&Tkc3!i/p%idUfh#'!!P;e,}Ubdu$(!Tkc36(]zrZ$)^rf.XVvD64Vftv$*b^y?]qYV#w*{<uykQ~$+fx]Q#a]mh#^$m,k_zgV#,jdpc#ewPz#b0g1q}R^Z$-n~Su#icd]$^)X$mTcyF.rjgW$m}vn$xC`*{nXvo%"),
(rowData% "w5k%S#[7*#x5&(o80!]7!,S:&$p8#(g;<(T:9i#z<7T$h;;'WAW%~$l6n%N~7))SJw%Ec9-'u:6j#TJ)q#l=8S$fR#7T$uAX%P%gR#W%~$WJn%KhR#o%L!!!k%S#oae_4#!Tkc3.&sin`#$`}s(XVvD0,X~ur#%diW:]qYV#$*}e]E&hTkKk^g^#$o#ZS{W*'lo}]#oxyo#Q#}#avP{,+W}ek$ZWb}$W%~$_Utk7"),
(rowData% "w5I?{GX#Ag;,ET:J@z<DAh;+F_>k%Z${<CB}Cp#FbE!2~Cr#HuFA8cE!1YHW#BvF<^&l6J@SJI?u:I?TJJ@~>j%Y$zLk%Z$kD'v%aG(w%lDk%Z$|Lj%Y$!k^g^#lo}]#0`#ZtR`(&!!T#'Zswk''U|y2Tkc3:&}aoi$(Yh^DXVvDw${$i^xU6,d}YP$sd^R$p#Fw[me+-tutQ$sd^R$r#X#cbWX,.xaXd$w~pd$A(c{z[%/|{ku${jTv$=l%kUXb1"),
(rowData% "{G^#e#g;G8T:S#Q&z<G?h;H7jB.KWAH@}CR#MkB-LbE_&@~CQ#NuF2&cE?<YH[#c#vF1%j=H@xLG?sAG?yLH@|En%Y#rHo%Z#sHS#Q&TQ#T#R&x:T#R&UQ#S#Q&!ZWb}$zp^{$^#e#Rxet+&oxyo#pZbo#z#j%azq{5'k^g^#lo}]#!U#{w{m'+!!T#-Zswk',U|y2Tkc3F#VaVa%-Yh^DXVvD]%m#XeWa1.^SqU#]qYV#/@]sva%/bnTh#a]mh#l#_#wmWP,"),
(rowData% "{G|#(g;Q#+T:P$r%z<A?h;R#,_>+E{<B@r?J?`>,FbEm$g%~CI@uF*.cEE#YHx#*vF)-`@I@[NJ?iDJ?]NI@|Ev#d%rHw#e%sHP$r%TQ#~#s%x:~#s%UQ#P$r%!w~pd$himb$|#(mSdx+&]qYV#^SqU#N|%_ltX6'XVvDYh^D25ekqv$(Tkc3U|y28'X|Pf$)!!T#(Zswk'-lo}]#k^g^#s#V&cvVb4.pZbo#oxyo#=,qin}$/tutQ$sd^R$Q$%us^~+"),
(rowData% "w5I?{Gm$f%g;,ET:J@z<B?h;+F_>R#+{<A@r?P$s%`>Q#,bEx#'uF)0cE|#)YHE$vF*/l6J@SJI?u:I?TJJ@b@~#r%^NP$s%}Ew#d%sHv#e%~EP$s%`N~#r%!k^g^#lo}]#s#U&cvVb4&!!T#'Zswk''U|y2Tkc38(X|Pf$(Yh^DXVvD26ekqv$)^SqU#]qYV#N}%_ltX6-himb$w~pd$x#'mVnd+.xaXd$w~pd$U$(mw^a,/|{ku${jTv$=-PkRV%"),
(rowData% "w5H?{G.Lg;H8T:G@z<S#R&h;G7jB[#b#}C1&kB^#d#bE?;~C2%uFQ#McE_&?YH-KvFR#Nl6G@SJH?u:H?TJG@l=T#Q&zLS#R&XCo%Y#}En%Z#YCS#R&|LT#Q&!!!T#.Zswk'&lo}]#k^g^#!V#{w{m''pZbo#oxyo#z#k%azq{5+zp^{$ZWb}$[#b#oWaf+,[ix|$ZWb}$n#`#X_]_,-`T]`%_rt`%/?]sva%.dooq%c^Xr%]%l#XeWa1/hZST&gxkT&F$VaVa%"),
(rowData% "w5BZ${G~#Nz<?X#h;W%|$_>S#>{<@W#r?`#Q#`>T#=bE8l#~Ca#R#uFq%r#cE7m#YHk#%vFEm#W<X%}$SJW%|$a@a#R#yL`#Q#jD`#Q#zLa#R#aGz$(sH6IqOg$Dp6AY$WJX%}$rOf$C!_rt`%`T]`%^#X%kwQb2'sd^R$tutQ$v%t#RWp`7(oxyo#pZbo#5;qyXn%)k^g^#lo}]#-n#Tqkj*-!!w#;etgb+.U|y2Tkc3Z%'kofz//Yh^DXVvDFi#iZzt*"),
(rowData% "w5iHy3{Gl3X3z<j#T6h;YI|*_>YEu,{<n#v6}C[4t3kBVI|4bEn(f:~C]4u3uF_(U9cEo(g:YHm3W3vF^(V9l6hHx3SJiHy3X<iHy3TJhHx3Y<Bz*l=Z%DhKz%X*XCUI}4{LVI|4Q?ZEt,|LUI}4jK{%W*!c^Xr%dooq%{6REmxYij&'w~pd$xaXd$tJV-TrwVr&(sd^R$tutQ$xFQ,mw[^]&,XVvDYh^Dy6rFi[mQr&-Tkc3U|y2m-p(Pyhwg#.!!}.a#wsjje#/U|y2Tkc3_-}'on{jd#"),
(rowData% "w59]${GY$)z<S#@h;[#W&_>`#Q#{<T#?}C4b#kBa#R#bEa#^#~C3c#uFT&2cE`#_#YHc#DvFf#P#W<]#X&SJ[#W&}>a#R#yL`#Q#WC`#Q#zLa#R#aGl$`#sHH;TQ#u#{#p6:[$WJ]#X&UQ#t#z#!ZWb}$[ix|$r$T$}|ce2'oxyo#pZbo#`$h%o{p`7(k^g^#lo}]#-p#Vvit*,!!s#1Xl|{*-U|y2Tkc3N&RpXf&.Yh^DXVvDs$o#{{`[0/^SqU#]qYV#%s#aVV|*"),
(rowData% "w5|#]#{Gf#l#z<`#/h;}#x%_>KK{<a#0r?1Y#`>LLVAc#S#s?2Z#uFo$P%cEb#T#YH:g#vFp#-W<|#y%SJ}#x%sAb#T#]Nc#S#|Ec#S#^Nb#T#aGMr$sHN(TQ#!m$p6}#[#WJ|#y%UQ#!l$!w~pd$xaXd$d%1mlUh2']qYV#^SqU#>W&mV[a7(XVvDYh^D6=yUmv%)Tkc3U|y2</qlk^%*!!s#(Xl|{*.lo}]#k^g^#]#T&sp|s4/pZbo#oxyo#W#Z#_ykp*"),
(rowData% "w5V[$cX+{Gzj$}}#z<nQ&iw$h;le%Qm%_>r{%^,{<cx#~}$r?SU&dN`>g_)jY'VAnj$bg$s?TU&eNjB^EYv$WAoj$cg$}C{j$|}#kB_EZv$l6U[$bX+SJV[$cX+k=]X$g(}>rb%yd'gKgY#`k'jDzj$}}#pO{j$|}#sH{j$|}#qOzj$}}#WJU[$bX+[<me%Rm%jKfY#ak'!PVhX%Qh~W%t0aW-aVvw}Y#'ewPz#fYhy#[g)hEcSXzpE(a]mh#bnTh#`S$^Y%VXXzk5)]qYV#^SqU#cY%~W(kkby]A*XVvDYh^Dej#|h#cjT[q,+Tkc3U|y2au#v0ov{Vt*,!!Z`%]HmdgRU3"),
(rowData% "w5{%{#{Gv#u#g;'R$T:h%S#z<|%Lh;)~#}Ct#r#kBy%t#bE?`$~Cu#s#uF@d$cE@a$YHw#t#vF?e$l6z%z#SJ{%{#X<0#k=&JgK3GWCx%u#zLy%t#m=y%t#{Lx%u#WJz%z#x:i%T#jK4H!c^Xr%dooq%T$q%wTxu7&w~pd$xaXd$n%Nu}|b5'sd^R$tutQ$U&S#oWT|7,XVvDYh^DT$h%yW{P7-Tkc3U|y2V#=cYWl(.!!_#%ypYq(/U|y2Tkc3X#@wZZz("),
(rowData% "g;~#MT:BY$z<El#h;k#&_>7n#{<q%s#r?a#S#`>8o#bET#>~C`#T#uF@X#cES#=YHW%}$vF?W#W<6Jj=z$'fKg$Ca@`#T#]Na#S#jDa#S#^N`#T#VJX%|$w:AZ$iKf$DtHX%|$WJW%}$&]qYV#^SqU#^#W%kwQb2'XVvDYh^DFh#iZzt*(Tkc3U|y2Z%&cfpP0)!!w#<etgb+-lo}]#k^g^#-q#Vvit*.pZbo#oxyo#5<qyXn%/tutQ$sd^R$v%u#RWp`7"),
(rowData% "w5YEu,{Gn#v6g;[4t3T:VI|4z<p(f:h;]4u3_>Z(x8{<q(g:r?g3Q3`>Y(y8VAkHy3s?f3R3YHj#T6vF[I|*t:UI}4SJVI|4_GkHy3RQ#jHx3`GBz*rHZ%DfR#z%X*o6ZEt,VJUI}4gR#{%W*vAjHx3UQ#kHy3!sd^R$tutQ$xFQ,mw[^]&&XVvDYh^Dy6rFi[mQr&'Tkc3U|y2k-p(qknng#(!!{.m#qW^`e#)U|y2Tkc3]-w'kPeQd#*Yh^DXVvDT7{Dm}Xbj&/tutQ$sd^R$vJV-antar&")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo32
