import DiskCovering.N21.Classification.ProbeCode
import DiskCovering.N21.Classification.Probe
namespace DiskCover.Probe
set_option maxRecDepth 5000
set_option maxHeartbeats 20000000
theorem block49000000 (z : Layout 5) (cov : Cover 49000000 50000000 z)
    (v0 : Hit (z 0) (80901699, 58778525))
    (v1 : Hit (z 1) (-30901699, 95105651))
    (v2 : Hit (z 2) (-99999999, 0))
    (v3 : Hit (z 3) (-30901699, -95105651))
    (v4 : Hit (z 4) (80901699, -58778525))
    : False :=
probeTree% "!yPe}CUheP?W/$%&'!cUuuIs[w]66!fuYh%VlciNb%8!^{WgLVo|u/_($d%!UheP?xPe}C[+$%a(!vtod,[d}dMd,$%&!S^eUNvxd~(g)$%!xgl`9Vv|SHj&$!R]s[<Xn_VFm#!s[w]6bUuuIX.$%&^+!RU`ULfmmy0WBo#%&'!opi`$fd{lNV-$%&!vhk_J`QlZ5Y*$%!di}XCgxyy?]'$!Xsyz0ZjyTL`$!RU`ULgmmy0VB!opi`$gd{lNR%XB!vhk_JaQlZ5~'$T%!di}XCfxyy?{*$%Q(!Xsyz0YjyTLx-$%&}*!z~{x$!Y3#6`$Tm]P)[u{s'rkWk+!yrlR'mbibNz$!pWWYEPSQh=e'$#R%Y3]g{o)wmTP*}x`o(!h`vV%^iqV#RB#!z$imnS)_Wv}'ZY{]+#]'R%SzVS(Ylpk)vgip*#Y*e'soez)i^]^*uPoV(!Uv|SHxgl`9f*$%g'#V-RB[T{V*crzp(dWjg)(#X.WBY~ki'W_mZ)qpWk+'(#]'Y3Rt{k(minT*bpun)&'(!U|eQGft~}:k*$%#~'Y3qsTp)qVU{(pSWs)!YcWv$tQer#^3#!`$ztwh(sVlk'cR|Z,#]'R%wcRR(Qj]i)YQRt*!fXd[GP}So:n'$!QT[x$VVsIW3#`$VBrWrV(U[Za)Zkdw*#R%n'kTh|)r~h[)ty`V)!_yRi*Zc~wMq$!fXd[G~|So:j*$%#~'W3_UZg)Qc`Q)sfvv)!_yRi*Yc~wMg-$%&l*!z~r[I^Se_7`*$%!pddgHigxo8t'$!lS{j$wfVy%P3#VBq$USbY*mWjq(_sed)#R%t'U^q^*[ctX*q^zw'!W[ayHPyu~7v'$!lkPd$PU^r&}2#VBq$_Xz_*~rfq(tRP_)#R%v'j|xe*Pshg*h^~b'!`]USI{YWo7w'$!W_R`$w~sV'|2#VBq$}olb*Xlnq({qU[)#R%w'auwi*Zpen*ghSW'!z~r[I_Se_7x'$!YPUV$Tjg~'z2#VBq$cR{g*}pdr(pZQU)#R%x'^alo*acey*dZ`u&!bUuuIs[w]6{'$!rtvz#Xoyv(x2!qwce'Ped`Ny$#VBx2|Tsx*t]nT(al~a)x'&'(#R%{'qnf|*vh[[+jvnV&#~'`*UhXk'v~hc*Ugoa*'(#`*z2gXo_*g{qP*Ty~~''('(#`*|2bU~[*iyio)V~wc('(X-(#`*}2VpgZ*Ypai)smhk('(X-Y/#`*P3gPmV*Wn^a)d`fw('(#[+V-VQf['{e_c)Qhlp+#&X.onmj'sqXV(pmjn,#^3`*X_ZR)daga)f_o{)'(!YPUV$Sjg~'h3$%!kvto&YXgdN]-$%&b*!r{[b#p}ff*n3$%#Y*~'aPgq&ioXo*X_q}*!bUuuIr[w]6]*$%!z~r[I_Se_7x'$!kvto&ZXgdN{$![YYo#RXzn)v2#VB{$UawR+XYWn)tdbn'!tekmIoitm6z'$#R%v2xlp|*hjxQ&qvv`+!rtvz#Woyv(j3$%#]*z'dsPo'T`Rd*jz^]*!hcZeIpgn}6_*$%!fTVQ$morc(y2#VBq$wWij*xgRs(b_uQ)!hcZeIqgn}6y'$#R%y2WvZt*l}ti&_YaQ+#h3_*gam{)k__S(~^e`*'(#z'_*_P~y'X]db*jq}R*'(#V-j3mvyu*uvYd&o`]U+(#WB]-bsX|*R|di)n^sx''(#~']*iYwV'azph*Xywo*'(z'&'(#h3]*g{qP*Ty~~'gXo_*'(#V-n3PT|T+Vxdo%{QPk+(#WB]-owjX+jqus)ydPc'#V-`*^alo*acey*dZ`u&#WBg-cR{g*}pdr(pZQU)((p'&'(#V-k*dt|y)V[fy(h}|j)#X.WBpX_P(beVr(Pa{l+#Y*^3Xet_)TaeS)uXW|)'(#V-k*_pi{)]]ya)gQ}Q)#WBx-y]_h)k^~Q(mcSu*(!yrlR'lbibN^-$%&#{*Y3Rt{k(minT*bpun)!pWWYE~RQh=s*$%!h`vV%_iqV#wA#`$VBsk~Q(Z[Ze)TWWx*!Uv|SHygl`9r'$#R%wA[T{V*crzp(dWjg)u*'(#~'s*soez)i^]^*uPoV(#V-{*Ylpk)SzVS(vgip*#&^-imnS)_Wv}'ZY{]+#V-Y3]g{o)wmTP*}x`o((#X.WBgiZw'Zih{(a{mk+('(&'(%&'Z._'&'([*'(X-(YBl&&'(i)'(f,((('(&'(%&'Y/"
#print axioms block49000000
end DiskCover.Probe
