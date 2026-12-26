import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo32
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "-.TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$S&!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% "!.!TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$]e}ns8TiSRY)wZ`xT$Y[`xT$k[`xT$fZ`xT$!#$%&'(d#f#h#j#l#)q2*+,V-e#g#-j#V-V-w@m@m@m@") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% "&.TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$]e}ns8g#k[`xT$|[`xT$_]`xT$Y[`xT$!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,s+e#g#-v#V-V-") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "-.TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$S&!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% ").TiSRY)TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$l$!#$%d#f#h#&'d#(d#)*+{/e#g#,j#V-V-w@m@m@-W>u#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% "&.TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$RlSRY)]e}ns8g#|[`xT$_]`xT$p]`xT$k[`xT$!#$d#%d#&d#'d#(d#)V4h#k#n#q#*+,V-e#g#-t#V-V-") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% "+.TiSRY)TZ`xT$|jSRY)|[`xT$_]`xT$p]`xT$]e}ns8~X`xT$aY`xT$rY`xT$mX`xT$`%!#$d#f#%&d#'d#(d#)*+q2e#g#,j#V-V-w@m@-i?t#w#") (by decide +kernel)
def fs : List Pattern := [[[2,3,13],[6,7,15],[11,12,18],[0,13,18],[9,20,15]],
[[0,1,13],[2,3,13],[7,8,15],[5,15,19],[3,14,19]],
[[0,1,13],[2,3,13],[5,6,15],[9,10,16],[15,8,16]],
[[0,1,13],[2,3,13],[7,8,16],[11,12,17],[16,10,17]],
[[0,1,13],[4,5,14],[9,10,17],[13,3,14],[18,12,17]],
[[0,1,13],[4,5,14],[7,8,16],[13,3,14],[17,10,16]],
[[2,3,13],[7,8,16],[11,12,19],[0,13,19],[17,10,16]],
[[2,3,13],[10,11,18],[11,12,19],[0,13,19],[8,17,18]],
[[2,3,13],[5,6,15],[11,12,19],[0,13,19],[16,8,15]],
[[2,3,13],[8,9,17],[11,12,19],[0,13,19],[11,20,17]]]
def ts : List Trace := [DiskCover.Shared.path72,
path0,
path1,
path2,
DiskCover.Shared.path60,
path3,
path4,
path5,
path6,
path5]
def db : List (List Row) := [(rowData% "e4p#8VE5Q$x5/.f4-A]77'y50-p8+1^70)T:Q#Oq8s%r#h;/W#U:R#P#{<Z#Mi;0X#kBe#HXAY#N~CD]&lBd#GcE/g#PDb#S#}7*0a9h%T$]Ga%b$j=Y#NSJZ#MiD@W%{ED<]Nb#m$[5}#,`G`%c$^Nc#l$uAZ#MVJY#N!sd^R$tutQ$U$j#_xWn.#ewPz#pZbo#;5im{l%$a]mh#lo}]#)3qceW$%]qYV#hTkK&9Txqo$&XVvDYh^Dq$r$gh}P5'Tkc3U|y2D)oUar%(!!i#,inkv),lo}]#k^g^#,u#wQql*-pZbo#oxyo#Ae%kqdR1.tutQ$sd^R$p#4kbs{*"),
(rowData% "e4qFq1VEz3e3x5@.f49B]7<Fy5K&p85X#^7A1T:'y6q8~Gf,h;jF{,U:(x6WAb4~3t?ZIt4kBr(t:XAc4P4~Ci(|9lBs(u:cE{3d3PDh(}9X5WFb2k6.1]G{Es2~7(5b9uEX3^GzEr2a@YIu4TJZIt4Y<kFz,UJYIu4pOo$x)e9o$x)qOn$y)!c^Xr%dooq%u4VCkirm[&#Tqzj%`T]`%(NXTRz&$PVhX%[ix|$1JoRwr&%{jTv$W}ek$U#H]~tS)&w~pd$xaXd$UHc,Vq_Pd&'sd^R$tutQ$dF|+cXqPZ&+XVvDYh^Dw6tFe^mUr&,Tkc3U|y2o-t(]Zo[h#-!!]/HsyfUg#.U|y2Tkc3c-i(ohcdf#"),
(rowData% "e4Z#MVE2]#T:Z#Bq8Y#Nh;;T&U:Y#A{<%2i;5'`>)4|<-5s?C!a>*3WAU$(t?!t#kBd#Q#XAa#A~C^#Y#lB_&7cE1[#PD_#Z#X5Y#N]GZ#Mb9Z#M^GY#NX<P#|%k=2&TJ`#y%tAF<WCx$i#hKT$S$VJa#x%c@Du#iKS$T$!!!k#0oZxQ*&lo}]#k^g^#!o#aWeZ*'pZbo#oxyo#t#c%]Rwv4(~vnv#sd^R$9,kaXx$)ScRY$w~pd$5#RipY$*W}ek${jTv$;3}fXf%+[ix|$ZWb}$U$n#RmX{.,`T]`%_rt`%%r#aVV|*-dooq%c^Xr%P%p#alZT1.hZST&gxkT&N#Zy}`&"),
(rowData% "e4[#OVEw$^%T:0W#q8]#P#h;P#OU:/X#{<i#1i;OP#`>c$e%|<h#2s?*0a>3,WA(4t?7'kB=6XA'3~Cd#k#lBY#^#cEr#,PD8d#X5]#P#]G[#Ob9[#O^G]#P#}>~#n%a@0)gKq#w%jDN'|ES#T%zL(|$iKp#v%XCw#J{L'}$!k^g^#lo}]#k#^&RmSf5&!!k#)oZxQ*'U|y2Tkc3B*Rzgi%(Yh^DXVvD:@qxjZ&)^SqU#]qYV#Ju%kYZ_5*lo}]#a]mh#+:iSux$+pZbo#ewPz#1.gbbY$,tutQ$icd]$C$i^{q%-xaXd$w~pd$n$.Rzns..|{ku${jTv$[#Y#gsw~*"),
(rowData% "e4i#w%VES#Hx5(2f45(]7$4y55-p8?0^7#3T:r#Z#q8Ih#h;t#'U:F^#{<t#3i;g%l$`>Q#Q#|<u#4s?/W#a>R#R#WAT#Gt?0X#X5S#|%k60%]GFR&t:N&W<p#s$pHDv$sAS#HyLT#G`GEQ&d9i#Z#rHCw$}ET#G{LS#H!PVhX%Qh~W%6o&mvam8#qiZQ%|{ku$/8irzw$$m}vn$xaXd$3(sdVR$%icd]$tutQ$A%crTj%&ewPz#fYhy#l$/av]i.'a]mh#bnTh#Od#{o`}*(]qYV#^SqU#q#~$uU`X1)XVvDYh^DD?{Pgt&*Tkc3U|y2D'w_Vm%+!!c#2VysV)"),
(rowData% "e4s%q#VEQ#P#x50*f4+4]70.y57(p8-D^7/-T:5R$q8p#9h;b#V#U:/f#{<f#Ji;D^&`>Y#M|<g#I~C0W#lBZ#NcER#OPD/X#X5h%S$k6*/]Ga%c$t:D;W<@X%pHb#l$}>Z#NgKY#M`G`%b$d9}#+rHc#m$XCY#MiKZ#N!c^Xr%dooq%q$q$}Z~v4#Tqzj%`T]`%&<P^~y$$PVhX%[ix|$)4qceW$%{jTv$W}ek$;8PVpq%&w~pd$xaXd$U$i#mWjk.'sd^R$tutQ$p#1ei}x*(oxyo#pZbo#Cd%PYoY1)k^g^#lo}]#.v#sRVt*-!!i#+inkv).U|y2Tkc3D*oUar%"),
(rowData% "e4[#a#VEb#j#x5'4f4;7]77(y5(3p83+^7*/T:h#1q8c$d%h;OOU:i#2{</W#i;P#P#`>]#M|<0X#~Cu$_%lB[#NcE8e#PDr#+}70*a9~#o%]Gq#v%|>[#NfK]#MiDQ#S%{EL(oO(}$[5w#I`Gp#w%pO'|$XC]#MiK[#N!w~pd$xaXd$n$+Zsdv.#icd]$tutQ$A%crTj%$ewPz#pZbo#1-gbbY$%a]mh#lo}]#+9iSux$&]qYV#^SqU#Jt%kYZ_5'XVvDYh^D:?qxjZ&(Tkc3U|y2B)Rzgi%)!!k#,oZxQ*-lo}]#k^g^#i#]&Vln^5.pZbo#oxyo#[#Z#gsw~*"),
(rowData% "e4j$h$VEq#U#T:@b$q8k%g$h;u#r#U:?c${<e$=i;t#s#`>c$D|<d$>s?4P&a>b$CWA$&t?'!kB#&XA#%~C)!lB!%cEt#FPDMl%a9j%f$]Gk%g$UC$!hD,P&[N-~%iDL3{E&2oOO$[5k$i$`Gj%f$pOP##c@-~%_N.P&!k^g^#lo}]#In%i~P^5&!!Z&&mYjo7'U|y2Tkc3V#@ZPbq((Yh^DXVvD@V#ej`q()^SqU#]qYV##a#i^k{(*bnTh#a]mh#~#]%uiyn5+pZbo#ewPz#%&mTr=,tutQ$icd]$%!}{t5-xaXd$m}vn$)%iR~N.|{ku${jTv$r$v$Vt{Y6"),
(rowData% "e4!s#VEU$'x5*4f4C$]7+6y5)3p85(^7%1T:Y#Bq8=S&h;Y#KU:Z#AWA2[#t?Z#LkB]#Y#XA1]#~C_&8lB[#Z#cEa#BPDd#R#}70%a9R#}%]G`#x%W<Z#LSJY#KiDx$h#{EF;oOT$T$[5Dt#`Ga#y%pOS$S$c@Y#KVJZ#L!ZWb}$[ix|$U$m#]vbr.#{jTv$W}ek$;6im{l%$w~pd$ScRY$3$kju~#%sd^R$~vnv#9+kaXx$&oxyo#pZbo#v#b%qiR~4'k^g^#lo}]#!l#_RgP*+!!k#1oZxQ*,U|y2Tkc3L$mnUW&-Yh^DXVvDR%q#PwYY1.^SqU#]qYV#%s#aVV|*"),
(rowData% "e4j$h$VEq#U#T:@b$q8k%g$h;u#r#U:?c${<e$=i;t#s#`>c$D|<d$>s?4P&a>b$CWA!&t?%!kB!&XA#%~C+!lB!%cEt#FPDMl%a9j%f$]Gk%g$`@/~%rA$!xL.P&iDL3{E&2oOO$[5k$i$`Gj%f$pOP##kD.P&{L-~%!k^g^#lo}]#In%i~P^5&!!Z&&mYjo7'U|y2Tkc3V#@ZPbq((Yh^DXVvD@V#ej`q()^SqU#]qYV##a#i^k{(*bnTh#a]mh#~#]%uiyn5+pZbo#ewPz#%&mTr=,tutQ$icd]$#!g}y+-xaXd$m}vn$+%VmXX#.|{ku${jTv$r$v$Vt{Y6")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo32
