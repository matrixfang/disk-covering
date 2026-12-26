import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo0
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% ",.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT${wxTf6q%!#$%&'()*+d#f#h#j#l#n#p#r#t#,w=w=w=w=w=w=w=w=w=-") (by decide +kernel)
def path1 := DiskCover.AngleDag.certify (routeData% ").mX`xT$~X`xT$aY`xT$rvdcc&wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8l$!#$%&d#f#h#j#'(d#)d#*d#+d#,d#w=w=w=w=-u9l#o#r#u#") (by decide +kernel)
def path2 := DiskCover.AngleDag.certify (routeData% ",1mX`xT$~X`xT$aY`xT$YjSRY)Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8TZ`xT$fZ`xT$wZ`xT$TiSRY)q%!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;,-.]8e#g#/m#V-V-XI}H}H0cBx#") (by decide +kernel)
def path3 := DiskCover.AngleDag.certify (routeData% "(.mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT${wxTf6Z$!#$%&'d#f#h#j#l#()d#*d#+d#,d#w=w=w=w=w=-d8m#p#s#") (by decide +kernel)
def path4 := DiskCover.AngleDag.certify (routeData% "*2mX`xT$~X`xT$aY`xT$rY`xT$kjSRY)k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8fZ`xT$wZ`xT$Y[`xT$TZ`xT$m$}$!#$%&d#f#h#j#'(d#)d#*d#+d#R;R;R;R;,-.d#f#/i#s+01rCu#x#{#") (by decide +kernel)
def path5 := DiskCover.AngleDag.certify (routeData% ")2mX`xT$~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$pkSRY)p]`xT$]e}ns8l$m$Y[`xT$|[`xT$_]`xT$k[`xT$!#$%&'(d#f#h#j#l#n#)*d#+d#R;R;R;R;R;R;,-./0{9r#e#g#1j#V-") (by decide +kernel)
def path6 := DiskCover.AngleDag.certify (routeData% ".2Pw^hx:]e}ns8~X`xT$aY`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$mX`xT$yVZfo3e&!#$%&'()*+,-.d#f#h#j#l#n#p#r#t#v#/y#PB0PBPBPBPBPBPBPBPB1") (by decide +kernel)
def path7 := DiskCover.AngleDag.certify (routeData% "#2mX`xT$#34~X`xT$rY`xT$TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$|[`xT$_]`xT$p]`xT$]e}ns8aY`xT$!#$%&'()*+,-./0y6e#g#i#k#m#o#q#s#u#1x#m@m@m@m@m@m@m@m@m@") (by decide +kernel)
def fs : List Pattern := [[[8,9,17],[11,12,0],[11,19,17]],
[[10,11,12],[12,0,19],[13,2,19]],
[[0,1,13],[2,3,13],[5,19,3]],
[[5,6,14],[0,13,18],[3,14,18]],
[[3,4,14],[10,12,19],[0,13,19],[13,2,14]],
[[0,1,13],[4,5,15],[7,17,15],[14,15,13]],
[[7,8,17],[12,0,20],[10,19,17],[17,19,20]],
[[1,2,13],[4,5,15],[19,12,13],[13,14,15]],
[[0,1,13],[2,3,13],[7,16,19],[18,13,19]],
[[6,7,16],[11,12,19],[0,13,19],[17,19,16]],
[[0,1,13],[1,2,13],[7,8,17],[19,13,17]]]
def ts : List Trace := [DiskCover.Shared.path63,
path0,
path1,
path2,
path3,
path4,
path5,
path6,
DiskCover.Shared.path64,
path7,
DiskCover.Shared.path65]
def db : List (List Row) := [(rowData% "x5Ls$f4Y&U#]7;o$y5Kr$p8r#y#^7<n$T:`$Bq8s#x#h;[$;U:a$A{<j#j#i;]$<`>;Q$|<k#k#s?q$W%a><R$WAB;t?,P#kBR#/XA=P#~CZ#y$lBQ#0_@z$X$qA%5wLP%r#hDY&U#Y5Z&V#iDP%r#yL~$s##m}vn$vUzi$^%m#iqPr4$icd]$rjgW$f#%iRuj)%ewPz#n~Su#W#E}[fY)&a]mh#jdpc#=W#ksft(']qYV#fx]Q#&[#oY_f((XVvDb^y?BOi}aZ()Tkc3^rf.P#7TU}o'*!!]%U#sZis2+^rf.Tkc3L6RxQX',b^y?XVvD6B}fzX&-fx]Q#]qYV#*X%T{o]2"),
(rowData% "e4T#%VE:y$x5P#.f4O8]76X#y5O-p8Jo$^7|%W#T:;k$q8In$h;p#w#U:<j${<^$Bi;q#v#`>[$;|<_$As?j#h#a>]$<WA;Q$t?k#i#kB{$[%XA<R$TCz$]%yE{$[%zEd%4Y5%3nOi%!P8i%!oOh%!!yoQu%SwTp%m#u$ehre2#uTnc%~[q^%!DTRVu%$qiZQ%zp^{$;Laggg'%m}vn$vUzi$S%g#enWd3&icd]$rjgW$d#%ZTi`)'ewPz#n~Su#U#Coqlz((a]mh#jdpc#=U#iyZk()]qYV#fx]Q#$[#ZRze(*XVvDb^y?BM}pbQ(+Tkc3^rf.P#9icYt',!!g%Y#cXzx3"),
(rowData% "e4t$P%VE;p$x5C:f4)M]7U#(y5@Kp8Mn$^7P#5{<?^$i;V&_#`><Q$|<@_$s?k#j#a>;R$WA]$;t?j#k#kBa$BXA[$<~Cs#y#lB`$AcE<q$PDr#x#X5}$Q$k6&4]GQ%o#~7(0b9W%a#^GR%n#X<U&^#c9V&_#!yZ~^$ScRY$`%0{s_T3#uok{#~vnv#K5VqnV'$qTXj#z[[e#7ERmtp&%mitW#vpwR#$S%wiqu1(Tkc3^rf.g%OsxUP4)!!Z#.mho[(*^rf.Tkc3P#8TU}o'+b^y?XVvDBP#i}aZ(,fx]Q#]qYV#&]#oY_f(-jdpc#a]mh#=X#ksft(.n~Su#ewPz#W#HetY_)"),
(rowData% "e4V$o%VES#.x50.f4;4]7(4y5/-p8b#<^7'3T:)8q8f#?h;=(U:*7{<7/i;*3`>W#-|<Z$b%s?CAa>X#.WA+Et?DBkB,EXA,F~CB?lB+FcET#-PDA@V<6.i=r#q%oH_#|%Y5j#Q&[Nk#R&c9y$&qH^#}%]Nj#Q&!Tqzj%`T]`%R#{%gv}|5#PVhX%[ix|$-@PRbj%${jTv$W}ek$)(sppT#%w~pd$ScRY$h#*q`~s)&icd]$tutQ$n#)_W}c*'ewPz#pZbo#51TgTv$(a]mh#lo}]#/A_Xiw%)]qYV#hTkKR#n%}Yam4*XVvDdiW:65sQpQ%+Tkc3`}s(:%}aoi$,!!6!]zrZ$-`}s(Tkc38(X|Pf$.diW:XVvD44kiqr$"),
(rowData% "e4f#i#VEd#l#x5W#T#f4/~#]7|#3y5X#S#p8l#C^7s#d#T:=[#q8a#(h;9x#U:a%i#{<6j#i;:y#`>Z#Y#|<5k#s?w#5a>Y#Z#WAP$>t?v#6kBN]&XA~#=a9.>s:r$-oHg$1UCM[&zEe#m#nO7o$Z5u#8_G[$X$oO8n$`G]$W$Q8,w#rHf$2!icd]$rjgW$z$%yva{0#ewPz#n~Su#f#K}X_z*$a]mh#jdpc#Ef#PU~j*%]qYV#fx]Q#(W$}UrV-&XVvDb^y?DU#T|W{('Tkc3^rf.w$1XcVd/(!!N0w}P{&)^rf.Tkc3F2kjRb&*b^y?XVvD>FkVgQ'+fx]Q#]qYV#*R#Xqd`',jdpc#a]mh#Q#o%ZZos4"),
(rowData% "e4d#s$VE?Cx5ABf4E9]7?Ly5Gl#p8Q#4^7@KT:Y#v#q8R#3h;'-U:.+{<)-i;>'`>43|<*.s?(;a>w%i#WA85t?'<kBB)XA76~CF.lBA*cE@DPDE-X5Z$Y$k6i#L]Gr%_#t:NR$W<74SJ7d$}>Y&U#TJZ&V#UJr%_#`Gs%^#!{jTv$W}ek$S$P$obt[0#w~pd$ScRY$f#*cbri)$sd^R$~vnv#f#A}]q[*%oxyo#z[[e#39sVb^%&k^g^#vpwR#)Y$_|~[-']qYV#rUeA(7PT_c$(XVvDnjQ063Ztpw$)Tkc3!<'ccrw$*!!}%Nwoz_6+`}s(Tkc32(a[fy#,diW:XVvD,.cuvq#-hTkK]qYV#&6Z~WZ$.lo}]#a]mh#'8yrXe$"),
(rowData% "e4z$V(VEQ(U$x5t$w.f4Y;Q2]7U*u*y5u$v.p8f,V%^7V*t*T:p+b$q8g,U%h;j(b(U:q+c${<U$z)i;k(c(`>wIb2|<V${)s?<+a>28WA@1t?!NkBR#JXA?2~Cm)V%lBU+o0cEi#q-PDl)U%{>WJ{1_@;CwLsJW1zEi&j+Y5V>{+QQ#nB1VCT*h1yLS*i1zLnB1SQ#oB2!m}vn$xaXd$|*P&o~xqS##icd]$tutQ$~=Y%o|_uT%$ewPz#pZbo#`'Q&]a[}C%a]mh#lo}]#`$n'qusPA&]qYV#hTkKFh'Xyj[>'XVvDdiW:V%~%i[ar;(Tkc3`}s(e&h#Rjel9)!!}Kf*wVUip&*!Tkc3L.qbsp&+njQ0XVvD@>oP~`&,rUeA]qYV#4Z#PkXY(-vpwR#k^g^#h#u3V{hf}#.z[[e#oxyo#S(k*gdR]W#"),
(rowData% "e46;VEBLx5]#,f45<]7B<y51<p8q)X%^7Y+m0T:i#w-q8p)W%h;z$Z(U:S(W${<t${.i;h;[2`>Y*y*|<u$z.s?j,X%a>Z*x*WAt+b$t?k,W%kBl(d(XAu+c$~CW$~)lBm(e(cE{If2PDX$P*k6KE}7i*W1]Gl)}1t:k&n+W<e>R,SJ~B3{ElJk1_GmJj1`G~B3UJPC4!muff&hZST&V#2a`Uv'#}ZeW&dooq%HFPiei'$yoQu%`T]`%2V#Vyzs'%uTnc%Qh~W%h#u3V{hf}#&qiZQ%|{ku$W(o*etixW#'m}vn$xaXd$~*R&qbVPT#(icd]$tutQ$^>`%}oj_V%)ewPz#pZbo#d'Q&aPi_D*a]mh#lo}]#`$p'}qfYA+]qYV#hTkKFj'V_wf>,XVvDdiW:X%Q&TyxQ<-Tkc3`}s(e&j#y`oq9.!!TLf*Z{{Xq&"),
(rowData% "e4k%l#VE*>x54'f4.0]7F$y5$Bp82,^7)2T:V#4q8`#T$h;DLU:U#3{<*X#i;CK`>|#L|<)W#s??Ba>z#x$WAG.t?@AkBC)XAH-~C77lBD*cE)=PD88X5v%_#k65;]G]&C~7=3b9P#^$^G3q$}>y%}#oOx%|#`Gx%|#pOy%}#!!!s%OXriY5#!Tkc3@*eon`%$njQ0XVvDHD]Qdb'%rUeA]qYV#*<R|ey$&vpwR#k^g^#+g$utyl.'z[[e#oxyo#3:sVb^%(~vnv#sd^R$;.{SyV%)ScRY$w~pd$U$-kVkx,*W}ek${jTv$j$W$qx}w2+[ix|$PVhX%)5_Q{a$,`T]`%Tqzj%&5Z~WZ$-dooq%X]_|%./k^uP$.hZST&]wq_&0'wpqo#"),
(rowData% "e4g'[*VEq-k%x5,Cf4w8V-]7>=y5+Dp8P#-^7=>T:Z#2q8O.h;P#T#U:Y#1{<d7V:i;OS#`>x&]&|<t%z#s?j&P*a>~,Y.WAS*a&t?k&~)kB^+?XAT*`&~C~&Q1lB_+@cE.|&PDw'Ai=Z;Y8{>y1})eKSK]0hDGs1zE|-c#nOu.U3Z5^>x$oO_>y$pOSK]0hKTK[0!Tkc3!X3p&g}TZ{##!!R9c,TlRbk$$!Tkc34(V_fP$%njQ0XVvD42R]ri$&rUeA]qYV#,>PYfT%'vpwR#a]mh#+DVmWq%(z[[e#ewPz#d8R9q~V{c%)~vnv#icd]$n*a$i`qrM*ScRY$m}vn$j1Y&ZRZoq#+W}ek$qiZQ%h%n%RTzq:,[ix|$uTnc%Y#~&PjlT;-`T]`%yoQu%_&b0oxi]l#.dooq%}ZeW&T(n'VbmhJ"),
(rowData% "e4'u#VE-%x55P#f4;#]7=Fy5I1p8;T#^7f#n#T:Q#>q8<S#h;W##U:R#={<O?i;X#$`>>U$|<P#@s?29a>L*WA$%t?Z$NkB('XA#&~C,#lB'(cE.&PD+$X5Br#k6B$]Gb#q#l6>A~7T$J^Gp$)}>h#}#a@j$5yLT&h#`GT&h#zLS&i#!uTnc%[ix|$3q#]rxe*#qiZQ%W}ek$ON}exo($m}vn$ScRY$f#6Tajf)%icd]$~vnv#Q$;Vx``,&ewPz#z[[e#77ozW^%'a]mh#vpwR#'?{cRY%(]qYV#rUeA*=aUfS%)XVvDnjQ0m#f#{vwn,*Tkc3!]#1sT|f(+!!]$JsoZm-,!Tkc3&#aog.-njQ0XVvD&&osZ=.rUeA]qYV#$(uUj@")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo0
