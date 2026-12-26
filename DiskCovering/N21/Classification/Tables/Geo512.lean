import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.FaceProjection
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.Geo512
open LocalProjection
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
def path0 := DiskCover.AngleDag.certify (routeData% "!3!~X`xT$aY`xT$YjSRY)Y[`xT$kxdcc&p]`xT$R^`xT$^e}ns8mX`xT$TZ`xT$fZ`xT$wZ`xT$TiSRY)|[`xT$uUZfo3k[`xT$!#$%&'()*d#f#h#j#l#n#p#+]8]8,-.{/e#g#/s+s+~DuD01d#2g#}(]MVMVM") (by decide +kernel)
def fs : List Pattern := [[[1,2,14],[4,5,15],[5,6,15],[7,8,16],[9,10,17],[13,0,20],[0,14,20],[14,3,15],[15,6,16],[16,8,17],[18,12,20],[20,15,16],[20,16,17]],
[[0,1,14],[2,3,14],[3,4,15],[7,8,16],[8,9,10],[10,11,17],[12,13,17],[10,17,19],[17,13,18],[0,14,18],[14,3,20],[15,6,16],[16,8,19],[15,16,20]]]
def ts : List Trace := [DiskCover.Shared.path56,
path0]
def db : List (List Row) := [(rowData% "w5{Ur)sal${Gbt'c`P%[7_gX%_t1x5[z(ykt(o8Thd#odU#]7~Xp#RnHS:j[s#omf(p8bkR%fx/g;z}AZtr&T:~pU)o_p#z<hk]$u|e$h;zpQ$[~t#_>hgr'iWR#{<SUR$zyU&r?[Yf'l[*`>dyf%WP_-VAxU_#[rEs?w^JSRj$jBfT>xb5WAop{%~da)}C[`&|l,kBXx5UHbEpb&YT2~C}V>Zm+uF}lz-jy]&cEqb&ZT2YHXfj&|xh#vFwp}$ZZk%~7^^h#`cX#b9_Sn#WkGSJ~t'i}~#X<wor$|t|$k=]P`$ToQ$gKSpR'yULl=ap~#|q2~>PXx#Zur%hK`xw%[Sb%c@ezk&q^r$uA[dp$}eu){LWgz#nsh,YC_[*PZ6lDpv9sO`Nck1rY7uHtpd&dfg#q6go&hod$iR#_Q`&}U{%r6Uzo)S^|(YJkf|)X~4jR#dk.{^i(ZJjpv)p|c${:k|x*^|V*mK~[R#Pzj,nKQZf%Shy(U?}Xa)eRi(QMz}y%oe2RMsZ&`^.{Agx$_q1eNYT)|c%hGt^y0aoBnR#u^y0`oBoR#^ph4nyz*qKgPd/heZ#TMwoT'X`V,pR#`S5xyGUMij=X]/hNWg*qm:!]wq_&dooq%ial)Vql'gmPzSTN#X]_|%`T]`%RlQ%XaU)exV[iVF$Tqzj%[ix|$zp-qR}#Rj_}[Z+%PVhX%W}ek$|vu&XtW(yffPuhF&qiZQ%xaXd$zov)ySd(V^d]d[Q#'m}vn$tutQ$d]_&i}@k_~lfb6(icd]$pZbo#llt)brS%msQ_PSI)ewPz#lo}]#pS|*t[g-ggxYR~f#*a]mh#hTkKQw5`t_%XY}_on1+]qYV#diW:Xl_%xvt)}R[P^hI,XVvD`}s({h1Se-}i]RR}#-Tkc3!]t9~f(s_}zSo$.!!o~~-`u{%y]v~gn`#/!Tkc3PWi)]aR${|m~UoH"),
(rowData% "w5q_a-WTi+{Gicn.]di-[7otd$Ytr#x5elY#_PR%o8]jw%^iP#]7dop#gll%S:wks'qPR.p8b^i%ybo#g;}x|%}Zc%T:l{o&gV]*z<TpR%P|^&h;jZd'jTG_>|Ys%{Tj){<SpR%~{^&r?Yxk'TPQ+`>`g_*S~Z,VAtn[6paf%s?oTx#hbo+WA!#}C#!bE|Vm&rcV$~CPjo)lyo2uF~``$`Uf&cER[R'RrX#YH]x_#rbx%vFP~S%}a]$l6|zr'o_T&~7YUD[wx#SJXQg(bgZ$c9x[0jx?u:RQNhq6TJWt?TkT#v:h[U+YYw)Y<maf#bVl$hK{yn)m`d,c@ksr%eb?uAhYAP{i%{LQjR%d^X&vAioP2W{u(lDhoP2X{u(mDRxq#ujFPFST6qpMaN|s]#f[s#dG~mDcsX$vHrkr(bg|&bNsYg)Pss$oDi]n(ocS+cN^Tc/~aY(XQ#uvs(nQy$dNinX)gyX'xHQpZ)Ujr$vOiQ$``f$u6WPw(Ztb$]JqQy(jTx&wOhQ$a`f$^Jp^q.yP~'~:]kS)d[Q.nR#erm'kZR(qKbX})`^y+X?_qR.Xyp$TMzhT&XdX)UMPnw#jcl+~AuX{&{ar(^Q#tvs(oQy$sKg^0[R;VM}d_'w]l(qR#drm'jZR(!!!Zr~9T`P$glizn[p$#~UY'Tkc3Tbn%T[_#TwW_yh5$Sql8XVvDwyV$XSl$wnaQ]~2%W]PJ]qYV#e^Z$kcq/abmUpSi#&fx]Q#k^g^#nRCebo-iUZ~k}]#'jdpc#oxyo#fja$ewg%gmdfe^7(n~Su#sd^R$Qzu({W[%qzx}oQH)rjgW$w~pd$j`z/~}Y#Vbiehdi#*vUzi${jTv$Ujc4YsU/yyokfTg$+|{ku$PVhX%!#}w^),Qh~W%Tqzj%#!Wl],-`T]`%eifl%RcR%`^v4R~jUvXT$.dooq%iTy}%Rzq$^c]%}bvxte7/hZST&mo]a&]wc&tPl#gRRdVo9")]
theorem verified : verifyAll fs ts db = true := by decide +kernel
theorem excluded : Safe fs := safe verified
#print axioms excluded
end DiskCover.FaceProjection.Geo512
