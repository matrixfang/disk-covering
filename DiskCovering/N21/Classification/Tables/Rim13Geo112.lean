import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.RimProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Rim13Geo112
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "*2TiSRY)TZ`xT$fZ`xT$wZ`xT$Y[`xT$k[`xT$tUZfo3~X`xT$aY`xT$rY`xT$mX`xT$}$_]`xT$p]`xT$]e}ns8|[`xT$!#$%&d#f#h#j#'(d#)*+V-e#g#,j#V-V-w@m@m@m@-u<./0PBe#g#1|#V-V-") (by decide +kernel)
def fs : List Pattern := [[[0,1,13],[5,6,15],[7,8,17],[10,11,18],[11,12,0],[9,18,17],[13,2,14],[14,4,15]],
[[0,1,13],[11,0,19],[13,2,14],[14,4,15],[15,6,16],[7,17,16],[17,9,18],[10,19,18]],
[[0,1,13],[2,3,13],[7,8,16],[10,11,17],[9,17,16],[5,15,20],[13,14,20],[15,16,20]],
[[0,1,13],[3,4,14],[6,7,16],[7,8,16],[12,0,19],[13,3,14],[13,14,19],[14,15,16]],
[[0,1,13],[2,3,13],[3,4,14],[8,9,16],[9,10,17],[11,12,17],[7,16,15],[5,15,14]],
[[0,1,13],[2,3,13],[3,4,14],[4,5,14],[6,7,15],[10,11,17],[9,17,20],[14,15,20]],
[[0,1,13],[4,5,15],[6,7,16],[9,10,17],[13,3,20],[15,6,16],[16,8,17],[15,16,20]],
[[5,6,15],[11,12,18],[0,13,19],[13,3,14],[4,15,14],[8,17,20],[17,10,18],[18,12,19],[14,15,20]],
[[2,3,14],[4,5,15],[5,6,15],[8,9,17],[9,10,17],[11,12,18],[0,13,20],[14,4,15],[17,10,18],[14,15,20],[15,16,17]],
[[0,1,13],[1,2,13],[4,5,15],[11,12,18],[12,0,19],[15,6,20],[6,16,20],[16,8,17],[17,10,18],[13,14,15],[13,20,19]]]
def ts : List Trace := [DiskCover.Shared.path66,
DiskCover.Shared.path1,
DiskCover.Shared.path64,
DiskCover.Shared.path67,
path0,
DiskCover.Shared.path64,
DiskCover.Shared.path64,
DiskCover.Shared.path64,
DiskCover.Shared.path69,
DiskCover.Shared.path70]
def db : List (List Row) := [(rowData% "x5q9^%f4f'VD]7m:q4y5h:a*p8q/P0^7Q9}#T:|#q8q8p/~/h;Y*y4U:^/b5{<j0g)i;o#h1`>SEV&|<s3^Gs?n4U(a>c5^+WAU0l3t?R9R&kB`&f7XAw4e0~Co=Y:lBq(g5X5z3i$k6HQ']GT3i$W<k(`%j=W%w?SJb%f<}>q1X'a@b&T$yL^-[)WC`$P$jD[&d.^Nm(e,kDb9oF]5c9nFvAp&X%`Nl(d,|L_-])cGS3h$T8j#n6uHo4X9vHn4W9z:]1^%YJc%g<#yoQu%SwTp%Z4w@idqc~%$uTnc%~[q^%&R=VhfhP%%qiZQ%zp^{$`+}1un]rR$&m}vn$vUzi$n1q*{ijq~#'icd]$rjgW$h79kfb]c$(ewPz#n~Su#z.Q*eZ`{p#)a]mh#jdpc#`3WCc}_sW&*]qYV#fx]Q#Dd1PkfVr#+XVvDb^y?{*j/V}`Vv#,Tkc3^rf.g0Q)wgheu#-!!aDr&P|Yew%"),
(rowData% "x5V{&yR$f4fz&uo']7cn$q`(y5[n'hZ#p8gR#yd&^7Sr&xb$T:he%{_&q8fR#xd&h;S]%]Z%U:f@fo'{<dW'b4i;T]%[Z%`>^~'nl$|<_`(Yc&s?lv%vt%a>i|'P;WAx9bc't?mv%wt%kBRT$Yw'XAmo$uu'~Cgj)Sq$lBQU#ux'X5tk%Uh#k6VC`H]Gox$g`$hDfj)Tq$Y5]g*nW&nOtLkf#_Gnx$f`$P8qS$v|%qH}E_^(rH|E^^(v:PU&k`#UJQ`%s|&VJR`%r|&m=xW#mu&iKWW$V)Q?u#oR$|L|X$hz#jKXW$U)}L}X$iz#wArV$b4aNY$Uh#[C~Nj#tOuLjf#bNZ$Vh##uTnc%~[q^%@or)V~wrlI$qiZQ%zp^{$x~$XU'ukeaa@%m}vn$vUzi$lo%PR$wbTug7&icd]$rjgW$~g&|&stvlR9'ewPz#n~Su#j{%Ye$Zc`}o9(a]mh#jdpc#`z#nm%]UYt|6)]qYV#fx]Q#P2x~(TrhryE*XVvDb^y?{U$vZ%_kZhw5+Tkc3^rf.s^%jm#a{uPw4,!!os&d#{RcXd:-^rf.Tkc3ee(qW%o[[ztF"),
(rowData% "e4c^*t[&VEoNXk%x5R3x)f4o+X1]7cE8y5p%w>p8g6_0^7^-a2T:yZ%mg#q8bs%Vf&h;m-sp'U:xZ%lg#{<g?eT&i;fg'l{#`>tg%Xn%|<f?dT&s?py#}Ca>j&bZ$WAdg%bP#t?yt#xS%kBli$UY#XAmT%Yz$~CtHvs#lByR${+cEnNWk%PDwm&RW$X5Qh*m{%k6`/|6]Gcu*nf%~7S:v2b9{^%dt&^Gvt$]V'}>al%tc#a@w&{`$gKWq%UMWCs7ZOjDQu%Y4zL__%~<uAw3mz%{L^_%P=iKg{$lg&[<yZ'Ut%UQ#xZ'Vt%cGjP(lo#VQ#kP(mo#lKqEsd'WQ#pErd'!!!R]+lATbzhkQ##!Tkc3q<_)RVRV~$$njQ0XVvDqA_?u_Wmk&%rUeA]qYV#X+o@kTtSc%&vpwR#k^g^#h9s|'Pq}m]@'z[[e#oxyo#[~$VY&qSf~T<(~vnv#sd^R$~w&wW$PxRf{<)ScRY$w~pd$[V&[7Zb^dT7*W}ek${jTv$[~#dg#ysvYk.+[ix|$PVhX%jq#[T&mheQg8,`T]`%Tqzj%P<`T&mYms|6-dooq%X]_|%TZ#zi#Pwn^}+.hZST&]wq_&Xo%Ud#asaWy5"),
(rowData% "e4e7sCVE~0}.x5P#m#f4l#J]7T#c$y5t$=p8Y'T&^7S#b$T:r3X0q8bF[6h;W1R.U:x$l;{<b7v$i;X1Q.`>x,n-|<]/z's?n$U/a>g0v#WAd'Q6t?cIk*kB]&j1XAe'R6~Cm.^.lB[&k1cE}<w'PDl._.X5l6zCk6u#O]Gw4{Db9y#h#t:m6e-pHf8z+k=V*s*}>v'm$gK^$`-~>Z$y,b@rFk&hKiDd1}E|-t4]5FAqOX-g5bGW5nDf9sIq3tHj6}2cG2-uHw,s5sOW-f5vHZBt<lKYBu<!Tqzj%`T]`%e(qP#uy~{X'#uTnc%[ix|$=g$Zcse.$qiZQ%W}ek$p#u#ufQ}-%m}vn$ScRY$^(q#oUxvA&icd]$tutQ$UX#S(iYqSP('ewPz#pZbo#Q4j/oricg$(a]mh#lo}]#Y(x0gijpt#)]qYV#hTkKc$j3}`bw|#*XVvDdiW:w-|0PxwnT$+Tkc3`}s(}Cf-Rg_Z{%,!!q+g&RiQvS#-`}s(Tkc3a*]%o^qcO.diW:XVvDa0V4Z}yXj$"),
(rowData% "e4v&XMVEhLa'x5)P#f4W#3]7EP#y55W#p8l#'^7*Q#T:lAu)q8?SJh;zHb1U:kA`,{<t;h;i;gGw&`>U'dG|<u;i;s?g(h5a>y1yHWAsI4t?Y&i5kBL'XA(e#~CR#4lBIBcE4T#PDI(X5P(tLk6>*]Gl(mL~7>$b9Y)kL^Gm(lLc9g+`$u:$k$qHh++b@[$!tAR$`+hK,a+uAzKi)XC#;{L}K|(lD)9~EVLd(|L|K}(R?r,d#kK+`+XJ},u,^<e#k,YJ|,t,vHi+,!{jTv$|{ku$`Q#iR#RrR[k)#m}vn$xaXd$`#>qVog)$icd]$tutQ$Y#)qlWY(%ewPz#pZbo#d#W#XTy_+&a]mh#bnTh#[B^BXm_o|&']qYV#^SqU#`)r;e{Wly$(XVvDYh^Dq-p6wz}To$)Tkc3U|y2o6z-}zffo$*!!a8a5PWpug$+U|y2Tkc3iE{5gTaVj&,diW:XVvDR#_#crUf*-hTkK]qYV#*T#TVqj'.lo}]#a]mh#7Z#uQyl("),
(rowData% "e4{1U0VEP&o0x5s#^#f4@{#]7e%7y5`#e$p8m(V-^7t$k#T:q+_4q8~.{5h;g$_,U:S-w#{<']1i;p1U*`>^'s*|<Y%p+s?h-{*a>X%W1WA^6W.t?i-z*kBn/|'XAZ4S=~C~&r*lB},Z#cE~%n0PDo4],X5j2Z.k63U#]G}2S-~7?S#b9m3~+^G|2T-c9Y-Q7u:k&~(qHo(R>v:W%U/Y<Z/W$rHQ,_1m=a%j'P?V$e(VJf'IYCq$s&lDn/h#|L},Y%wAT$]I}L|,Z%VQ#y*fLvHc%`MYJg'JWQ#x*gL!!!{5:qUa^Z$#!Tkc3c$>RzyW.$njQ0XVvDT$}#}Wu{/%rUeA]qYV#w%q._Ynpc#&vpwR#k^g^#^%ZHqg`dZ&'z[[e#oxyo#l*V.yvUcn#(~vnv#sd^R$v1V)mnz|z#)ScRY$w~pd$h*Mc[`fM*W}ek${jTv$`*[(sUSzV#+[ix|$PVhX%t*S7ZTwth$,`T]`%Tqzj%k&QC_zmSp%-dooq%X]_|%}'h)Zw}mR#.hZST&]wq_&o0b&uk{^o#"),
(rowData% "e4wDb6VEV&X1x5N9f4:N]7c#=y53i#p8m$k%^7b#>T:V1V.q8[5mFh;e&X+U:|+f#{<p(}3i;v,U,`>Q(s)|<f(U+s?t3]$a>Nz0WAU0P#t?s&h9kB|)h'XA_+`&~Cb/Q/lBR<|$cEU&W1PDc/R/X5`Ee5k6;O]G{Ed4t:W'n,W<c(NSJY#q+k=c(Y*}>T'X)gKf-R#tAw&a%WCS4g*zL]/v-aGzEe4e9o2WJTQ#]5s7WJp$n&n=u(=jKS&]'kK,SCe@R/]7}L[/w-YJ{%Q'lKa1u<WQ#[5r7!!!}HY'weZUa&#!Tkc3g#6cR_l)$njQ0XVvDP#LPR^l(%rUeA]qYV#Z#X&avaW7&vpwR#k^g^#U&sR#c[pzb''z[[e#oxyo#h'q)gfu}Q#(~vnv#sd^R$h3w)oT|[U$)ScRY$w~pd$h.b#sudxb#*W}ek${jTv$v2n.ezqp_$+[ix|$PVhX%b+h8calpp$,`T]`%Tqzj%a#x+gTYgT#-dooq%X]_|%o.~1eQYc[$.hZST&]wq_&]+U$]aTjP#"),
(rowData% "e4_~)|T&VEuq$qy%x5}$~%f4s%y']7P'Q$y5|$P&p8],s1^7~&R$T:sX%Rb%q8`X&{W*h;Rh#XX%U:js%;{<Q1yb$i;rr#jf#`>lk#ot%|<js#xV&s?Yb(X*a>mk#nt%WAl`%_Dt?_V#`Q(kBvz$pa$XAm`%^D~Cvs#U^$lBuz%|5cER,p_$PDVw#_i#V<q,lq#i=mS$Pt#RJ^_$b$hD^%wDzEQb#hV#[Nae#q3Z5QS*T~%_GmW*~s&oOj&{E`GlW*Pt&d9T}%nh*rHiY&os%w:w;fa%VJZJcq#sHQe#To#d@{Z'Xx'|Lhz%kY#UQ#b`#rR)}Liz%jY#ZC|Oou$aNjz$Sl#bNZf#cY#QFtj#f5tOk&zEwHft$rc'ZJTe#~n#XQ#c`#sR)!!!Tq,[,Z]nt|X##!Tkc3q(y#RwVcD$njQ0XVvDR$}#Reer/%rUeA]qYV#]'u3Th~a}#&vpwR#k^g^#lO}i-RbtYr]#'z[[e#oxyo#h[$mW%axcjp5(~vnv#sd^R$tR$_L]zgQe-)ScRY$w~pd$W`%Y3unoZ~2*W}ek${jTv$lu&fl%cW]xb@+[ix|$PVhX%^Y$Q^'PQRoP?,`T]`%Tqzj%u5~T%Vajqz1-dooq%X]_|%}V$Sr$kdffk3.hZST&]wq_&XR$bFmnkqU-"),
(rowData% "e4sd'l]%VETe#cV$x5_j#~|#f4uh#iu$]7Zj%v&y5^j#P}#p8Tv#ZE^7l[#oS#T:ea#{l(q8`R%V0h;n=cZ&U:fp%y){<bi#Xi$i;p|$~^#`>do#ke%|<dU&SQ's?j]&]Ea>eo#je%WAYR$`Lt?]_#dT$kBn]#[Q$XA]e$~w#~CjOtd#lBcw'dR%cE{$YR#PDeQ#gD}7l^$vNa9][#`S#oHaR#XR$t:y:bv%W<Vw#z%SJ~a$_z%X<Zr#fw$k=wn'{g$TJQb)k1b@_}$X`#tAzR#]q#zLbz#dQ%uAy@TS#XCWj$s{#{L_y#v~$lDx#_A~E~g#WT#`Nyi#y4_5h|(T8VQ#i|(S8vHf_#x-z:Xu#b}$YJp7]Z%PMej%Ss$]CjP$}V%cNxi#x4xHV.^u#[Jcp(Z_#YQ#h|(T8]Jai%`t*RM`i%at*!!!wx(YV#e[Ta]E#!Tkc3TS%iHZyUss1$njQ0XVvD{~#Xx#mohb^/%rUeA]qYV#g;yw#P|tbc+&vpwR#a]mh#zp#R{(afUyrD'z[[e#ewPz#U^&]c&TT_[}?(~vnv#icd]$Sg&XZ#X`Tbo8)ScRY$m}vn$xt'hk#mzrrZ?*W}ek$qiZQ%Um$^p$wWaQ]4+[ix|$uTnc%|CtP%VycVW1,`T]`%yoQu%mW#[y%exx^s5-dooq%}ZeW&ww&Yg&RWajYB.hZST&muff&aT#r/P~{mm'"),
(rowData% "e4xP&VV%VEpT$bf#x5``${X#f4pu#r_$]7xw#c.y5|(n_$p8U_$y$^7{p#[k$T:|n#jU$q8V_$x$h;Q+xW#U:m_#X({<eX$vi$i;eU${a#`>e&[2|<i{*XU%s?uEb0a>d&]2WAiEU,t?f/i@kB]OV8XAhEV,~C}P#aT#lB`]#t%cEd^$}e&PDYS#WP#X5{P&pR$k6eQ#e`#]G`R']Cl6ye#p+~7}(y^$^Gvl#WT$u:a1c~#X<b{#Q+TJRl#`u#jD]$W&|Ei-w,^Nt/n(}EmV&bZ%]5ou#_[#qO[|'T~#WJac$sf#n=lp(vJUQ#]^&z<o=`d&g0kKk&v=VQ#u_&a/lKj&w=f@^8U2~Ly<p-PMx<q-]CT/`4cNu/o(fGc~%l0[Jb~%m0gGuo$ip#ZQ#Qm*k/wO]|'S~#!m}vn$ScRY$jU(so#{cwU}@#icd]$~vnv#QV&vU#qzQZz6$ewPz#z[[e#v~#[R$kbyU}/%a]mh#vpwR#Y>bh$Vwcll.&]qYV#rUeAX@dX$gRqsU-'XVvDnjQ0kU#pQ#m_wre)(Tkc3!y^&zW#o`fbT8)!!}P+{s$w}Tk`P#*!Tkc3aAy#qqRnU%+njQ0XVvDR8c6iTUiX%,rUeA]qYV#s+]Beh]bk%-vpwR#a]mh#b-kP#_SjzS'.z[[e#ewPz#na%ue%PXiih9")]
theorem verified : RimProjection.verifyAll 13 21 fs ts db = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, RimProjection.Excluded 13 f := RimProjection.excludeAll verified
#print axioms excluded
end DiskCover.FaceProjection.Rim13Geo112
