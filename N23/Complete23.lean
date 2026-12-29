import ZonePart0
import ZonePart10
import ZonePart20
import ZonePart30
import ZonePart40
import ZonePart50
import ZonePart60
import ZonePart70
import ZonePart80
import ZonePart90
import ZonePart100
import ZonePart110
import ZonePart120
import ZonePart130
import ZonePart140
import ZonePart150
import ZonePart160
import ZonePart170
import ZonePart180
import ZonePart190
import ZonePart200
import ZonePart210
import ZonePart220
import ZonePart230
import ZonePart240
import ZonePart250
import ZonePart260
import ZonePart270
import ZonePart280
import ZonePart290
import ZonePart300
import ZonePart310
import ZonePart320
import ZonePart330
import ZonePart340
import ZonePart350
import ZonePart360
import ZonePart370
import ZonePart380
import ZonePart390
import ZonePart400
import ZonePart410
import ZonePart420
import ZonePart430
import ZonePart440
import ZonePart450
import ZonePart460
import ZonePart470
import ZonePart480
import ZonePart490
import ZonePart500
import ZonePart510
import ZonePart520
import ZonePart530
import ZonePart540
import ZonePart550
import ZonePart560
import ZonePart570
import ZonePart580
import ZonePart590
import ZoneLast23
namespace DiskCover.Tight23
open Project23B15 Zone23 AngleDag ProofDag
set_option maxHeartbeats 100000000
set_option maxRecDepth 32000
noncomputable def zone : List Bound := [⟨0,1,485950⟩,⟨0,2,1218708⟩,⟨0,3,1936712⟩,⟨0,4,2360083⟩,⟨0,5,3132288⟩,⟨0,6,3706354⟩,⟨0,7,4494690⟩,⟨0,8,5112562⟩,⟨0,9,5885368⟩,⟨0,10,6523088⟩,⟨0,11,7298139⟩,⟨0,12,7912758⟩,⟨0,13,8689629⟩,⟨0,14,9282325⟩,⟨1,0,-372577⟩,⟨2,0,-1074535⟩,⟨3,0,-1812870⟩,⟨4,0,-2248387⟩,⟨5,0,-3014946⟩,⟨6,0,-3607043⟩,⟨7,0,-4388115⟩,⟨8,0,-5003002⟩,⟨9,0,-5779202⟩,⟨10,0,-6415005⟩,⟨11,0,-7191589⟩,⟨12,0,-7808569⟩,⟨13,0,-8588519⟩,⟨14,0,-9195000⟩]
-- A one-edge path needs only its primitive or previously proved bound.
private theorem project {ctx : List Bound} (old : Derived 15 faces ctx)
    (ok : zone.all fun e => primitive faces e || decide (e ∈ ctx)) :
    Derived 15 faces zone := by
  intro n z u θ s lt a lap m e he
  have h := List.all_eq_true.mp ok e he
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.elim (primitive_ok (lt.trans_le (by norm_num [Independent23.cutoff])) a lap m e)
    (old lt a lap m e)

theorem confined : Derived 15 faces zone :=
  project (step600 (step590 (step580 (step570 (step560 (step550 (step540 (step530 (step520 (step510 (step500 (step490 (step480 (step470 (step460 (step450 (step440 (step430 (step420 (step410 (step400 (step390 (step380 (step370 (step360 (step350 (step340 (step330 (step320 (step310 (step300 (step290 (step280 (step270 (step260 (step250 (step240 (step230 (step220 (step210 (step200 (step190 (step180 (step170 (step160 (step150 (step140 (step130 (step120 (step110 (step100 (step90 (step80 (step70 (step60 (step50 (step40 (step30 (step20 (step10 (step0 (Zone23.start (F:=faces))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
#print axioms confined
end DiskCover.Tight23
