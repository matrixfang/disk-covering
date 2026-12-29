import Mechanics23
namespace Cover23
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 72000000
set_option maxRecDepth 20000
theorem mb112 : Minor (-(radial 13+(6/125:ℝ)^2/40)) (1/10) (arc X 13) (743809267) (-413520384) (181667319) := by
  have h := rimClose (narrow (i:=233) (a:=36685702559421439598008596171422200979747997785662957988468948673922223871152253622537) rfl) (by norm_num)
  refine verifyMinor (oneClose (narrow (i:=72) (a:=8837821982794944231167398874475962951031684999445773008207058603793386683410880886995031) rfl) (by norm_num)) (oneClose (narrow (i:=73) (a:=-4678985210537263546268909552929830717012140744015747899152730794310595760300386913725325) rfl) (by norm_num)) h.1 h.2 ?_ ?_ ?_ <;> norm_num [Independent23.Stress.budget]
#print axioms mb112
end
end Cover23
