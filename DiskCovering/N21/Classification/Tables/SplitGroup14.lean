import DiskCovering.N21.Classification.CommonTrails
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.AngleSplit
open DiskCover.ProjectionWords
namespace DiskCover.FaceProjection.SplitGroup14
open LocalProjection
set_option maxHeartbeats 80000000
set_option maxRecDepth 18000
def fs : List Pattern := [[[0,1,14],[1,2,14],[2,3,14],[3,4,15],[4,5,15],[5,6,15],[6,7,16],[7,8,17],[8,9,17],[9,10,18],[10,11,18],[11,12,19],[12,13,19],[13,0,20],[0,14,20],[14,3,15],[15,6,16],[7,17,16],[17,9,18],[18,11,19],[19,13,20],[14,15,16],[14,16,19],[14,19,20]],
[[0,1,14],[1,2,14],[2,3,14],[3,4,15],[4,5,15],[5,6,15],[6,7,16],[7,8,17],[8,9,17],[9,10,18],[10,11,18],[11,12,19],[12,13,19],[13,0,20],[0,14,20],[14,3,15],[15,6,16],[7,17,16],[17,9,18],[18,11,19],[19,13,20],[14,15,16],[14,16,20]]]
def leaf0 : Tree := (.leaf DiskCover.Shared.path85 (rowData% "w5v6w&{Gv/Y4[7f%4x5Cv%o8U&Y#]7c#^(S:t#t(p8q%h%g;t#~#T:P)[,z<-W#h;c#0_>u&f%{<Z$m#r?q7b-`>s0_%VA_)`+s?o-m1jBe/S#WA[(Z+}Co,]$kBt*i)bEo'T5~CS.S#uF^#Z/cEW0/YHz'c*vF[,r'l6g0h#~7Z#q'SJp1W&P8J,c93o#TJ7x#d9HT%v:S$}#UJ]#Q'[<4q#n=|#5jKk#[#S?z%{#f@h/h%~Le3m#zAQ#(^C>IdN6D_C`$5qDe#W#wOLm#VFFQ+iGR(*]Q#v(y*jGi'n)|Ha1k*^Q#x6Kz6T):bJS)9cJm-S,T;U%T1uKf*~&vK{(](^?l1r#YMq*h&q@v5AmNk$v&ZM]3i'nN~$T&hCz$U'QP#{'R#RP#v(n$_Fs)r+eQ#Kc.fQ#b&[#UIc&]#jJc,q7`MbMl$hQ#PCS5!{zoU$~vnv#nDb/Vh^eR&#sd^R$z[[e#Y&d%}]|a;$oxyo#vpwR#r$h)uZeaG%k^g^#rUeA{#^,RPZzR#&]qYV#diW:Z'[.akhZa#'XVvD`}s(V#IRqll((Tkc3!P)x#mjfxE)!!eFS*][aWS&*Wgb%Tkc3}4]({wRXX$+[Ru6XVvDX)V*sU^cX#,`mXH]qYV#y#u+T~d~S#-dXlY#a]mh#d(P4ug^|S$.hs~k#ewPz#f1{.grvWY$/l_c}#icd]$W2o$yZy[u#"))
def leaf1 : Tree := (.leaf DiskCover.Shared.path86 (rowData% "w5[%i#{Gh#[#[7G,x55Go8A#]7(GS:Ef#p8B=g;=5T:P#j#z<)=h;<(_>HO{<@6r?R#)`>o%u#VA25s?P#FjB@)WA-6}C>&kB36bE6{#~CA!uF'Z#cEM(YH+>vF?-l6V$9~70>SJd$%P84!c9%:TJ/9d9&(v:%$UJ!)w:!#iK!$[<$0n=-%jK,+o=+.R?E9kKP#.S?G.f@M5~Lu#*g@!#cN!$zA%!^C$#dN$$_C)!qD&%wO&&VF&Q#iG4#]Q#7T#jG4K|Hs#@^Q#U$.z6k#)bJj#*cJo$x#T;'R%uKh$W#vK_#T#^?x$9YMk#;q@S#'mN&-ZMP#4nN'*hC'+QP#.$RP#1'_F6OeQ#%V#jJo#g$`M`&!hQ#q$f$!w~pd$zzoU$t&.RhnP:#sd^R$v`]s#[#=sRk~($oxyo#rtxa#;I{^zX'%k^g^#nYfO%S$Tcdf,&]qYV#`mXH4~#iaRZ,'XVvD[Ru647asgS%(Tkc3Wgb%g#;yWZx))!!q&m#RqjU:*!Tkc3a#2gjVy(+`}s(XVvD4.PrsV$,diW:]qYV#,:aRPn$-hTkKa]mh#-{#{wp~*.lo}]#ewPz#S#a#cWTQ*/pZbo#icd]$I2Zj}a&"))
def leaf2 : Tree := (.leaf DiskCover.Shared.path85 (rowData% "w5d;V%{G`4S6[7b$0x5=t$o8t$1]7Ll&S:`#r'p8s$v#g;9=T:}&r+z<'/h;4&_>JG{<B6r?}=l/`>e1R&VAs)n,s?g/o3jBP2=WAU)o,}CV.T#kBv+{,bER*k.~CW.OuFg'P.cEp1f%YHl0e1vFv'S.l6m1S$~7NZ&SJj2U$P8:&c9+X#TJ/[#d9.P#v:92UJ.`#w:!$iK!#[<(:n=;'jK63S?=.f@l+b$~LZ,V$zA=!^C07dN08_C%!qD$%wO$&VF'/iG2&]Q#+,}HP&7y6HLqR#v&5z6m+HbJW*FrR#d#l#cJa/|*T;S%T1uK[,U(vKw+k(^?p1f%YMy'S%q@vAn#mNm'[+ZMZ<{,nNz'u*hCb(v+QP#_.R#RP#`.U#_Fu)t*eQ#k&{+fQ#`&U,UI}>V'xR#l:P'jJe-{.`M^L|+zR#y@|$!{zoU$~vnv#tM|2oexnU'#sd^R$z[[e#~$f$uq{V4$oxyo#vpwR#x#|&igln:%k^g^#rUeAc#j)]XT{E&]qYV#diW:e&`,_c`jV#'XVvD`}s(.+aWyi#(Tkc3!k#3ahm|))!!cMj+VmVzw&*Wgb%Tkc3Z7P)k]fUe$+[Ru6XVvDy*R,_V|Yf#,`mXH]qYV#_$P.]`k_`#-dXlY#a]mh#U&k-TbTn`#.hs~k#ewPz#Y,i*Tbute#/l_c}#icd]$d6a%gUe{[$"))
def leaf3 : Tree := (.leaf DiskCover.Shared.path84 (rowData% "w5w%U${G6([76+x528o86%]7#:S:Da#p852g;4(T:5]#z<(4h;1#_>-2{<1'r?Q#8`>^%Y#VA+2s?CCjB1&WA(1}C-!kB,5bE)-~C.!uF')cE2!YH.-vF(*l6W$P#~7-1SJe$?P8'$c9!-TJ(,w:!#iK!$[<#%n=&!jK#&o=(-R?g#<kKl#/S?,#f@:*~LC'zA&!^C#$dN##z6~#@bJw#CrR#*&cJr$u#T;/j$uKR%FvKf#;^?y#2YM3,q@]#&mN%4ZMW#7nN(1hC*0QP#/$RP#0#_F).eQ#'+fQ#(,UIA(xR#<1iJ3%{K&#_M0(jJ[#9`MP$.zR#C.!!!]&~#suvy7#Wgb%Tkc3F.kt^V&$[Ru6XVvD46Tvp{$%`mXH]qYV#0q#_ktm*&nYfOk^g^##c#]lY~('rtxa#oxyo#+2uYjR$(v`]s#sd^R$=,}wtU%)zzoU$w~pd$`&Ca|Ug7*ScRY${jTv$M3]V}u&+W}ek$PVhX%+-Zovj#,[ix|$Tqzj%#5]clP$-`T]`%X]_|%&-_aqZ#.dooq%]wq_&,)Vnq]#/hZST&muff&4%VpT}#"))
def ts : List Tree := [(.fork ⟨0,7,4753500⟩ leaf0 leaf1),
(.fork ⟨0,7,4753500⟩ leaf2 leaf3)]
theorem verified : treeBatch fs ts = true := by decide +kernel
theorem excluded : ∀ f ∈ fs, Excluded f := trees verified
#print axioms excluded
end DiskCover.FaceProjection.SplitGroup14
