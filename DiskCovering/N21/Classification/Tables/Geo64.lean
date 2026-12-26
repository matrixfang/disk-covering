import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo64
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path1 := DiskCover.AngleDag.certify (routeData% "%-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3U#!#$d#f#%&d#'d#(d#)d#*d#+d#R;R;,s9j#m#p#s#v#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "$-mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8D!#d#$%d#&d#'d#(d#)d#*d#+d#R;,U;i#l#o#r#u#x#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% ",-eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$R^`xT$^e}ns8q%!#$%&'d#f#h#j#l#()d#*d#+d#R;R;R;R;R;,n5m#p#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "!.!fZ`xT$wZ`xT$Y[`xT$RlSRY)R^`xT$^e}ns8eiSRY)|[`xT$_]`xT$p]`xT$k[`xT$!#$%&'(d#f#h#j#l#)q2q2q2*+,q2e#g#-j#V-V-w@m@") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "'.eiSRY)fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$uUZfo3x#p]`xT$R^`xT$^e}ns8_]`xT$!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,Z?e#g#-r#V-V-") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "#.3aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$VVZfo3~X`xT$TZ`xT$fZ`xT$wZ`xT$rY`xT$!#$%&'(d#f#h#j#l#)q2*+,V-e#g#-j#V-V-w@m@m@m@") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "(.TiSRY)TZ`xT$fZ`xT$wZ`xT$QlSRY)R^`xT$^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$Z$!#$d#f#%&d#'d#(d#)*+q2e#g#,j#V-V-w@m@-i?t#w#") (by decide +kernel)
def path8 := DiskCover.AngleDag.certify (routeData% "*.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$clSRY)^e}ns8~X`xT$aY`xT$rY`xT$mX`xT$}$!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<") (by decide +kernel)
def fs : List Pattern := [[[4,5,15],[8,9,18],[10,11,18],[12,0,20],[14,15,20]],
[[0,1,14],[5,6,16],[9,10,19],[11,13,19],[14,15,16]],
[[7,8,18],[9,10,19],[13,0,20],[11,13,19],[18,19,20]],
[[6,7,17],[7,8,18],[12,13,19],[9,11,18],[18,19,17]],
[[0,1,14],[3,4,14],[5,6,15],[13,0,20],[14,15,20]],
[[0,1,14],[3,4,14],[6,7,16],[10,11,17],[8,17,16]],
[[0,1,14],[3,4,14],[8,9,17],[12,13,18],[10,18,17]],
[[3,4,15],[7,8,16],[10,11,18],[12,0,18],[15,6,16]],
[[0,1,14],[4,5,15],[9,10,18],[11,13,18],[14,3,15]],
[[0,1,14],[4,5,15],[12,13,18],[9,11,18],[14,3,15]],
[[2,3,14],[7,8,17],[12,13,19],[9,11,17],[0,14,19]],
[[0,1,14],[4,5,15],[9,10,11],[12,13,0],[14,3,15]],
[[0,1,14],[4,5,15],[8,9,18],[11,12,18],[14,3,15]],
[[2,3,14],[7,8,17],[10,11,17],[12,13,19],[0,14,19]],
[[0,1,14],[4,5,15],[11,12,18],[8,10,18],[14,3,15]]]
def ts : List Trace := [DiskCover.Shared.path34,
DiskCover.Shared.path36,
path1,
path2,
path3,
path4,
path5,
path6,
DiskCover.Shared.path60,
DiskCover.Shared.path60,
path7,
DiskCover.Shared.path20,
path8,
DiskCover.Shared.path61,
path8]
def db : List (List Row) := [(rowData% "w5!#[7*]#x5l$+o89V#]7)[#S:Q#Dp8:U#g;n#KT:R#Cz<9Gh;DA_>CA{<T%j#r?)=`>DBVA@7s?*>uFN]&cE?8W<Lm#j=j$c$fKo#~%sA?8oO@7|E@7pO?8aGM[&o6m$.gR#n#P&jKn#P&hR#o#~%!qiZQ%xaXd$!#Wl],#m}vn$himb$d$R#qqVa/$icd]$d}YP$A'ybki%%ewPz#`cvm#93Pjq]%&a]mh#[wc[#=n#ex`x*']qYV#W]PJ,h#gukr)(XVvDSql8a$[$go]P2)Tkc3~UY'<&]co]$*!!H(eYY[&.fx]Q#k^g^#0s&R_xY9"),
(rowData% "w5a#_%{GA:[7&V#x5S#.o8.e#]7|#?S:9a#p8-d#g;W#JT::`#z<z#Ih;X#I_>=K{<JEr?CA`>]%f#VA)=s?DBjBB9WA*>l6-j%~7y#7SJl#R&k=R#o#}>n$c$yLm#Q&WCA:SQ#B9sHB9TQ#A:WJm#Q&|Ll#R&!uTnc%Qh~W%@w%]^iZ4#qiZQ%|{ku$Oc#csVp*$m}vn$xaXd$p#Fw[me+%icd]$tutQ$E%VUl~%&ewPz#pZbo#?7_yZT&'a]mh#lo}]#Cr#iPVk+(]qYV#hTkK.p#Px|o*)XVvDdiW:i$W$PR[R2*Tkc3`}s(<&]co]$+!!J&kuff&"),
(rowData% "w5Mj#{Gc#t#[7U#S#x5e%r#o81^#]7V#T#S:2[#p82_#g;R#OT:1]#z<k#3h;Q#P#_>q#:{<j#4r?0}%`>p#9VA)Ls?M%jBn#a#WAb#Q#`@@x%rAk#(nOY$s%VCo#`#RQ#n#a#n6f$_%fR#g$^%sHb#u#TQ#c#t#rOZ$r%UQ#.6hR#f$_%!]qYV#hTkK6`%gjVT3#XVvDdiW:_$v$q}Se4$Tkc3`}s(F+TWdQ&%!!B$Rebk%&`}s(Tkc3B.qg{s%'diW:XVvD:>XlkQ&(hTkK]qYV#(Lakyo&)lo}]#a]mh#b#e%c_ls4*pZbo#ewPz#U#H]~tS)+tutQ$icd]$Q%0iouf1"),
(rowData% "w5W#W#{Gk%p#[73b#x5X#X#o80U#]74c#S:NKp8/V#g;e#1T:MLz<i#8h;d#2_>(y%{<h#7r?KV$`>t#%uFl#CcE4U$YH9EvFD;|>o#t%[Nn#u%a@LU$oOKV$`GJ_#rHQ%g$SQ#X$t%}E3V$qO4U$rO:!UQ#W$u%`No#t%!XVvDdiW:c$x$iqQx4#Tkc3`}s(F+TWdQ&$!!B.Rebk%%`}s(Tkc3@,]fxe%&diW:XVvD8<PTmr%'hTkK]qYV#&Hq~jX&(lo}]#a]mh#b#c%Vcyj4)pZbo#ewPz#p$R$ueRV3.[ix|$PVhX%Y#x$wfTu1/`T]`%Tqzj%,`#mjRz("),
(rowData% "w50_${Gl#Hz<p#*h;CQ$_>I3{<0Ir?l#3`>Z$[%VAS#Q#s?m#4jB1^#WAT#R#}C0U#kB2_#bEP#O~C/V#uFi#3cEOP#YHT$]%vFh#4l6/^$SJ0_$X<DR$TJCQ$l=c#B~>`#o%hK#`&sH7S&gR#8T&WJ6-jK$a&hR#7S&!PVhX%[ix|$^#V%ZfqX3'ewPz#pZbo#d$x#yWci1(a]mh#lo}]#;[#Xxp}()]qYV#hTkK>n%m|~o4*XVvDdiW::?qxjZ&+Tkc3`}s(D-_rt|%,!!@*{wTa%-`}s(Tkc3B(ZT^d%.diW:XVvD:>XlkQ&/hTkK]qYV#<o%kU]p4"),
(rowData% "w5Z#M{G0X#z<e#Hh;Y#N_>D]&{<d#Gr?/g#`>b#S#VAp#8s?5Q$jB/.WA-A}C7'kB0-bE+1~C0)uFQ#OcEs%r#YH/W#vFR#P#l6Y#NSJZ#MX<Z#MTJY#N~>@W%b@D<zLb#m$kD*0}Eh%T$_Na%b$vA}#,`N`%c$|Lc#l$!!!i#,inkv)'lo}]#k^g^#,u#wQql*(pZbo#oxyo#Ae%kqdR1)tutQ$sd^R$p#4kbs{**xaXd$w~pd$U$j#_xWn.+W}ek${jTv$;5im{l%,[ix|$PVhX%)3qceW$-`T]`%Tqzj%&9Txqo$.dooq%c^Xr%q$r$gh}P5/hZST&gxkT&D)oUar%"),
(rowData% "w5S#G{Gi#v%z<0W#h;T#H_>R#Q#{</X#r?u#3`>Q#R#VAg%m$s?t#4jBF_#WAt#(}CIi#kBr#Y#bE#4~C?/uF3.cE$3YH5'vF&1l6T#HSJS#GX<S#GTJT#HtAp#r$WCN%^NDw$aG0&sHS#}%qOFQ&lDi#Y#rOER&`NCv$!k^g^#lo}]#6n&mvam8'!!c#1VysV)(U|y2Tkc3D(w_Vm%)Yh^DXVvDD@{Pgt&*^SqU#]qYV#q#P%uU`X1+bnTh#a]mh#Oe#{o`}*,fYhy#ewPz#l$0av]i.-tutQ$icd]$A&crTj%.xaXd$m}vn$1'TTkx#/|{ku$qiZQ%17u}m~$"),
(rowData% "[70W#x5Z#No8R#O]7/X#S:s%q#p8Q#P#g;0*T:+4z<0.h;7(_>-D{</-r?5R$`>p#9VAb#V#s?/f#jBd#HWAD^&}CY#MkBe#Gt:h%S$W<*/fKa%c$a@D;sA@X%yLb#l$jDZ#NpOY#Mo6Y#MqOZ#NjK`%b$Q?}#+|Lc#m$#!!i#+inkv)$U|y2Tkc3D*oUar%%Yh^DXVvDq$q$}Z~v4&hTkK]qYV#&<P^~y$'lo}]#a]mh#)4qceW$(pZbo#ewPz#;8PVpq%)tutQ$sd^R$U$i#mWjk.*xaXd$w~pd$p#1ei}x*+|{ku${jTv$Af%kjrY1,Qh~W%PVhX%,t#wQql*"),
(rowData% "w5i#w%{GS#J[7(2x55(o8$4]75-S:?0p8#3g;r#Z#T:Ih#z<t#'h;F^#_>t#3{<g%l$r?Q#Q#`>u#4VA/W#s?R#R#jBT#IWA0X#l6S#|%~70%SJFR&X<N&k=p#s$gKDv$WCS#JpOT#IsHT#IqOS#JWJEQ&x:i#Z#jKCw$!PVhX%Qh~W%6q&m{_w8#qiZQ%|{ku$/8irzw$$m}vn$xaXd$3(sdVR$%icd]$tutQ$A%crTj%&ewPz#fYhy#l$/av]i.'a]mh#bnTh#Od#{o`}*(]qYV#^SqU#q#~$uU`X1)XVvDYh^DD?{Pgt&*Tkc3U|y2D'w_Vm%+!!c#0VysV)"),
(rowData% "w5i#w%{GU#J[7(2x55(o8$4]75-S:?0p8#3g;r#Z#T:Ih#z<t#'h;F^#_>t#3{<g%l$r?Q#Q#`>u#4VA/W#s?R#R#jBV#IWA0X#l6S#|%~70%SJFR&X<N&k=p#s$gKDv$rHV#IpOU#JXCU#JqOV#IWJEQ&x:i#Z#jKCw$!PVhX%Qh~W%4q&sPxy8#qiZQ%|{ku$/8irzw$$m}vn$xaXd$3(sdVR$%icd]$tutQ$A%crTj%&ewPz#fYhy#l$/av]i.'a]mh#bnTh#Od#{o`}*(]qYV#^SqU#q#~$uU`X1)XVvDYh^DD?{Pgt&*Tkc3U|y2D'w_Vm%+!!e#0]fQb)"),
(rowData% "w5r#:{G5S$[71.x5-Ao87']72-S:+3p80)g;S#Q#T:u%r#z<1^#h;T#R#_>.M{<2_#r?o#+`>-NuFD_&cEn#,YH/g#vFb#S#b9*0t:j%V$SJc%d$a@n#,]No#+`G@Y%rHD>SQ#b#m$}Eo#+_Nn#,p6P$*WJb%e$UQ#c#l$!sd^R$tutQ$W$j#mtTx.#ewPz#pZbo#=5Vpqt%$a]mh#lo}]#'3azsR$%]qYV#hTkK&;P^~y$&XVvDYh^Dq$t$Pu|Y5'Tkc3U|y2D-_rt|%(!!>2u[wU%)U|y2Tkc3c#Di~zS*.pZbo#oxyo#Ki&q_Tv5/tutQ$sd^R$p#4kbs{*"),
(rowData% "[7h#m/x5~Bi&o8|%u-]7U)^.S:v2c%p8}%t-g;v2NT:Z(f8z<W,Q*h;X-h'_>h0|/{<iHQ(r?z%^0`>i0}/VAo%^/s?{%_0jBT4`+WAn%_/uFk?{AcES4a+l6e%dF~7o*^#SJS.sGX<o'k&k=`>T0gKq8n4WCS4a+|ET4`+aGj?zAo6k?{AWJT.rGx:m,T5jKp8o4#m}vn$f^`h$hDV4}Ps^`&$icd]$br{U$S-9oPlrZ#%ewPz#^Wis#x.b*Vfphq#&a]mh#YlUb#l,h7mUeno$']qYV#UQrOP#j/VU[ih#(XVvDQf_>P:~5}Rhn[%)Tkc3|yz,m,1ZpuxQ#*!!k)P#ommxH+|yz,Tkc3e0}%gdiYm#.fx]Q#mitW#g-]KRyXRh&"),
(rowData% "w5;T&{GW#A[7%2x55'o8)4]7-5S:C!p8*3g;U$(T:!t#z<d#Q#h;a#A_>[#Y#{<_&7r?1[#`>]#Z#VAZ#Ms?2]#YHX#BvFY#Nl6P#|%~72&SJ`#y%X<F<k=x$i#gKT$S$tAY#NpOZ#MaGZ#MqOY#NWJa#x%x:Du#jKS$T$!{jTv$|{ku$r#c%wjlo4#m}vn$xaXd$9,kaXx$$icd]$tutQ$5#RipY$%ewPz#pZbo#;3}fXf%&a]mh#bnTh#U$n#RmX{.']qYV#^SqU#%r#aVV|*(XVvDYh^DR%p#PwYY1)Tkc3U|y2L#mnUW&*!!k#0oZxQ*/lo}]#k^g^##o#g[}]*"),
(rowData% "w5[#a#{Gb#j#[7'4x5;7o87(]7(3S:3+p8*/g;f#1T:c$d%z<OOh;g#2_>1Y#{<P#P#r?]#M`>2Z#uFu$_%cE[#NYH8e#vFr#+b90*t:~#o%SJq#v%a@[#N]N]#M|E]#M^N[#NaGQ#S%sHL(TQ#(}$p6w#IWJp#w%UQ#'|$!w~pd$xaXd$n$+Zsdv.#icd]$tutQ$A%crTj%$ewPz#pZbo#1-gbbY$%a]mh#lo}]#+9iSux$&]qYV#^SqU#Lt%mQ}^5'XVvDYh^D8?RnkU&(Tkc3U|y2@+]fxe%)!!m#.uvU]*.lo}]#k^g^#i#]&Vln^5/pZbo#oxyo#[#Z#gsw~*"),
(rowData% "w5;T&{GW#A[7%2x55'o8)4]7-5S:C!p8*3g;U$(T:!t#z<d#Q#h;a#A_>^#Y#{<_&7r?1[#`>_#Z#VAZ#Ms?2]#YHX#BvFY#Nl6P#|%~72&SJ`#y%X<F<k=x$i#gKT$S$`GZ#MpOY#NuAY#NqOZ#MWJa#x%x:Du#jKS$T$!{jTv$|{ku$r#c%wjlo4#m}vn$xaXd$9,kaXx$$icd]$tutQ$5#RipY$%ewPz#pZbo#;3}fXf%&a]mh#bnTh#U$n#RmX{.']qYV#^SqU#%r#aVV|*(XVvDYh^DP%p#alZT1)Tkc3U|y2N#Zy}`&*!!k#0oZxQ*/lo}]#k^g^##o#g[}]*")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo64
