import DiskCovering.N21.Exact.Coords21
import Lean

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid Real
noncomputable section

private theorem sq_le_of_near {v : ℝ} (a : ℤ) (hv : |v - (a : ℝ) / 10000000| ≤ 2 / 10000000) :
    v^2 ≤ (|(a : ℝ)| + 2)^2 / 100000000000000 := by
  have h1 : |v| ≤ (|(a : ℝ)| + 2) / 10000000 := by
    have htri := abs_add_le (v - (a : ℝ) / 10000000) ((a : ℝ) / 10000000)
    rw [sub_add_cancel, abs_div] at htri
    norm_num at htri
    linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg v) h1 2
  rw [sq_abs, div_pow] at h2
  norm_num at h2
  exact h2

private theorem inside_var (x : Z) (u v : Fin 173) (a b : ℤ)
    (hu : |x u - (a : ℝ) / 10000000| ≤ 2 / 10000000)
    (hv : |x v - (b : ℝ) / 10000000| ≤ 2 / 10000000)
    (ok : intLeBool (((a.natAbs : ℤ) + 2) * ((a.natAbs : ℤ) + 2) + ((b.natAbs : ℤ) + 2) * ((b.natAbs : ℤ) + 2)) 100000000000000 = true) :
    (x u, x v) ∈ D := by
  change (x u)^2 + (x v)^2 ≤ (1 : ℝ)
  have ha := sq_le_of_near a hu
  have hb := sq_le_of_near b hv
  have hok : (|(a : ℝ)| + 2)^2 + (|(b : ℝ)| + 2)^2 ≤ 100000000000000 := by
    have hi := (intLeBool_iff _ _).mp ok
    have hcast : (((a.natAbs : ℤ) + 2 : ℝ)^2) + (((b.natAbs : ℤ) + 2 : ℝ)^2) ≤ 100000000000000 := by
      simp only [pow_two]; exact_mod_cast hi
    simpa only [← Int.cast_abs, Int.natCast_natAbs] using hcast
  linarith

private theorem inside_const (a b : ℤ)
    (ok : intLeBool (a * a + b * b) 100000000000000 = true) :
    ((a : ℝ) / 10000000, (b : ℝ) / 10000000) ∈ D := by
  change ((a : ℝ) / 10000000)^2 + ((b : ℝ) / 10000000)^2 ≤ (1 : ℝ)
  have hok : (a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ) ≤ 100000000000000 := by
    exact_mod_cast (intLeBool_iff _ _).mp ok
  rw [div_pow, div_pow]
  norm_num [pow_two]
  linarith

private theorem slack_var (x : Z) (h : Root x) (a b : ℤ) (u v : Fin 173) (cu cv : ℤ)
    (hu : |x u - (cu : ℝ) / 10000000| ≤ 2 / 10000000)
    (hv : |x v - (cv : ℝ) / 10000000| ≤ 2 / 10000000)
    (ok : intLeBool ((((a - cu).natAbs : ℤ) + 2) * (((a - cu).natAbs : ℤ) + 2) + (((b - cv).natAbs : ℤ) + 2) * (((b - cv).natAbs : ℤ) + 2)) 6900000000000 = true) :
    d ((a : ℝ) / 10000000, (b : ℝ) / 10000000) (x u, x v) ≤ x 92 := by
  have hdu : |((a : ℝ) / 10000000 - x u) - ((a - cu : ℤ) : ℝ) / 10000000| ≤ 2 / 10000000 := by
    rw [Int.cast_sub, ← abs_neg]
    convert hu using 2; ring
  have hdv : |((b : ℝ) / 10000000 - x v) - ((b - cv : ℤ) : ℝ) / 10000000| ≤ 2 / 10000000 := by
    rw [Int.cast_sub, ← abs_neg]
    convert hv using 2; ring
  have ha := sq_le_of_near (a - cu) hdu
  have hb := sq_le_of_near (b - cv) hdv
  have hok : (|((a - cu : ℤ) : ℝ)| + 2)^2 + (|((b - cv : ℤ) : ℝ)| + 2)^2 ≤ 6900000000000 := by
    have hi := (intLeBool_iff _ _).mp ok
    have hcast : ((((a - cu).natAbs : ℤ) + 2 : ℝ)^2) + ((((b - cv).natAbs : ℤ) + 2 : ℝ)^2) ≤ 6900000000000 := by
      simp only [pow_two]; exact_mod_cast hi
    simpa only [← Int.cast_abs, Int.natCast_natAbs] using hcast
  unfold d
  dsimp only
  linarith [(rangeSq h).1]

private theorem slack_14 (x : Z) (h : Root x) (a b : ℤ)
    (ok : intLeBool ((a - 4400000) * (a - 4400000) + b * b) 6900000000000 = true) :
    d ((a : ℝ) / 10000000, (b : ℝ) / 10000000) (44 / 100, 0) ≤ x 92 := by
  have hok : ((a : ℝ) - 4400000) * ((a : ℝ) - 4400000) + (b : ℝ) * (b : ℝ) ≤ 6900000000000 := by
    exact_mod_cast (intLeBool_iff _ _).mp ok
  have heq : d ((a : ℝ) / 10000000, (b : ℝ) / 10000000) (44 / 100, 0) =
      (((a : ℝ) - 4400000) * ((a : ℝ) - 4400000) + (b : ℝ) * (b : ℝ)) / 100000000000000 := by
    unfold d; dsimp only; ring
  rw [heq]
  linarith [(rangeSq h).1]

open Lean in
local elab "inside_var_k%" "(" xS:term ")" "(" uS:term ")" "(" vS:term ")" "(" aS:term ")" "(" bS:term ")" "(" huS:term ")" "(" hvS:term ")" : term => do
  let finTy := mkApp (mkConst ``Fin) (mkRawNatLit 173)
  let xE ← Elab.Term.elabTerm xS (some (mkConst ``Z))
  let uE ← Elab.Term.elabTerm uS (some finTy)
  let vE ← Elab.Term.elabTerm vS (some finTy)
  let aE ← Elab.Term.elabTerm aS (some (mkConst ``Int))
  let bE ← Elab.Term.elabTerm bS (some (mkConst ``Int))
  let huE ← Elab.Term.elabTerm huS none
  let hvE ← Elab.Term.elabTerm hvS none
  let ok := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``inside_var) #[xE, uE, vE, aE, bE, huE, hvE, ok]

open Lean in
local elab "inside_const_k%" "(" aS:term ")" "(" bS:term ")" : term => do
  let aE ← Elab.Term.elabTerm aS (some (mkConst ``Int))
  let bE ← Elab.Term.elabTerm bS (some (mkConst ``Int))
  let ok := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp3 (mkConst ``inside_const) aE bE ok

open Lean in
local elab "slack_var_k%" "(" xS:term ")" "(" hS:term ")" "(" aS:term ")" "(" bS:term ")" "(" uS:term ")" "(" vS:term ")" "(" cuS:term ")" "(" cvS:term ")" "(" huS:term ")" "(" hvS:term ")" : term => do
  let finTy := mkApp (mkConst ``Fin) (mkRawNatLit 173)
  let xE ← Elab.Term.elabTerm xS (some (mkConst ``Z))
  let hE ← Elab.Term.elabTerm hS none
  let aE ← Elab.Term.elabTerm aS (some (mkConst ``Int))
  let bE ← Elab.Term.elabTerm bS (some (mkConst ``Int))
  let uE ← Elab.Term.elabTerm uS (some finTy)
  let vE ← Elab.Term.elabTerm vS (some finTy)
  let cuE ← Elab.Term.elabTerm cuS (some (mkConst ``Int))
  let cvE ← Elab.Term.elabTerm cvS (some (mkConst ``Int))
  let huE ← Elab.Term.elabTerm huS none
  let hvE ← Elab.Term.elabTerm hvS none
  let ok := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``slack_var) #[xE, hE, aE, bE, uE, vE, cuE, cvE, huE, hvE, ok]

open Lean in
local elab "slack_14_k%" "(" xS:term ")" "(" hS:term ")" "(" aS:term ")" "(" bS:term ")" : term => do
  let xE ← Elab.Term.elabTerm xS (some (mkConst ``Z))
  let hE ← Elab.Term.elabTerm hS none
  let aE ← Elab.Term.elabTerm aS (some (mkConst ``Int))
  let bE ← Elab.Term.elabTerm bS (some (mkConst ``Int))
  let ok := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``slack_14) #[xE, hE, aE, bE, ok]

variable {x : Z}

theorem inside0 (h : Root x) : (x 64, x 65) ∈ D :=
  inside_var_k% (x) (64) (65) (6131257) (3407615) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound64 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound65 h)
theorem inside1 (_h : Root x) : ((6884318/10000000), (0/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (6884318) (0)
theorem slack1_0 (h : Root x) : d ((6884318/10000000), (0/10000000)) (x 0, x 1) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (6884318) (0) (0) (1) (8405240) (2089377) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound0 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound1 h)
theorem slack1_10 (h : Root x) : d ((6884318/10000000), (0/10000000)) (x 20, x 21) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (6884318) (0) (20) (21) (8405240) (-2089377) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound20 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound21 h)
theorem slack1_14 (h : Root x) : d ((6884318/10000000), (0/10000000)) ((44/100), 0) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_14_k% (x) (h) (6884318) (0)
theorem inside2 (_h : Root x) : ((5787861/10000000), (2154336/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (5787861) (2154336)
theorem slack2_0 (h : Root x) : d ((5787861/10000000), (2154336/10000000)) (x 0, x 1) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (5787861) (2154336) (0) (1) (8405240) (2089377) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound0 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound1 h)
theorem slack2_14 (h : Root x) : d ((5787861/10000000), (2154336/10000000)) ((44/100), 0) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_14_k% (x) (h) (5787861) (2154336)
theorem slack2_15 (h : Root x) : d ((5787861/10000000), (2154336/10000000)) (x 28, x 29) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (5787861) (2154336) (28) (29) (3502925) (3432599) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound28 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound29 h)
theorem inside3 (_h : Root x) : ((4096807/10000000), (5831264/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (4096807) (5831264)
theorem slack3_1 (h : Root x) : d ((4096807/10000000), (5831264/10000000)) (x 2, x 3) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (4096807) (5831264) (2) (3) (6562095) (6000515) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound2 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound3 h)
theorem slack3_2 (h : Root x) : d ((4096807/10000000), (5831264/10000000)) (x 4, x 5) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (4096807) (5831264) (4) (5) (2856459) (7968511) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound4 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound5 h)
theorem slack3_15 (h : Root x) : d ((4096807/10000000), (5831264/10000000)) (x 28, x 29) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (4096807) (5831264) (28) (29) (3502925) (3432599) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound28 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound29 h)
theorem inside4 (h : Root x) : (x 66, x 67) ∈ D :=
  inside_var_k% (x) (66) (67) (410604) (7005938) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound66 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound67 h)
theorem inside5 (h : Root x) : (x 68, x 69) ∈ D :=
  inside_var_k% (x) (68) (69) (1903922) (5518730) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound68 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound69 h)
theorem inside6 (_h : Root x) : ((-2187481/10000000), (6542302/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (-2187481) (6542302)
theorem slack6_3 (h : Root x) : d ((-2187481/10000000), (6542302/10000000)) (x 6, x 7) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-2187481) (6542302) (6) (7) (-1330496) (8975031) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound6 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound7 h)
theorem slack6_4 (h : Root x) : d ((-2187481/10000000), (6542302/10000000)) (x 8, x 9) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-2187481) (6542302) (8) (9) (-4762690) (6686840) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound8 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound9 h)
theorem slack6_16 (h : Root x) : d ((-2187481/10000000), (6542302/10000000)) (x 30, x 31) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-2187481) (6542302) (30) (31) (-541933) (4556157) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound30 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound31 h)
theorem inside7 (_h : Root x) : ((-5594855/10000000), (4209104/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (-5594855) (4209104)
theorem slack7_4 (h : Root x) : d ((-5594855/10000000), (4209104/10000000)) (x 8, x 9) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-5594855) (4209104) (8) (9) (-4762690) (6686840) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound8 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound9 h)
theorem slack7_5 (h : Root x) : d ((-5594855/10000000), (4209104/10000000)) (x 10, x 11) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-5594855) (4209104) (10) (11) (-8208439) (4238311) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound10 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound11 h)
theorem slack7_11 (h : Root x) : d ((-5594855/10000000), (4209104/10000000)) (x 22, x 23) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-5594855) (4209104) (22) (23) (-4033249) (2113141) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound22 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound23 h)
theorem inside8 (h : Root x) : (x 70, x 71) ∈ D :=
  inside_var_k% (x) (70) (71) (-3170085) (4595821) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound70 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound71 h)
theorem inside9 (h : Root x) : (x 72, x 73) ∈ D :=
  inside_var_k% (x) (72) (73) (-6661699) (2113141) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound72 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound73 h)
theorem inside10 (h : Root x) : (x 74, x 75) ∈ D :=
  inside_var_k% (x) (74) (75) (-5596383) (0) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound74 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound75 h)
theorem inside11 (h : Root x) : (x 76, x 77) ∈ D :=
  inside_var_k% (x) (76) (77) (-6661699) (-2113141) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound76 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound77 h)
theorem inside12 (h : Root x) : (x 78, x 79) ∈ D :=
  inside_var_k% (x) (78) (79) (410604) (-7005938) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound78 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound79 h)
theorem inside13 (_h : Root x) : ((-2187481/10000000), (-6542302/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (-2187481) (-6542302)
theorem slack13_7 (h : Root x) : d ((-2187481/10000000), (-6542302/10000000)) (x 14, x 15) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-2187481) (-6542302) (14) (15) (-1330496) (-8975031) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound14 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound15 h)
theorem slack13_12 (h : Root x) : d ((-2187481/10000000), (-6542302/10000000)) (x 24, x 25) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-2187481) (-6542302) (24) (25) (-541933) (-4556157) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound24 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound25 h)
theorem slack13_19 (h : Root x) : d ((-2187481/10000000), (-6542302/10000000)) (x 36, x 37) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-2187481) (-6542302) (36) (37) (-4762690) (-6686840) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound36 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound37 h)
theorem inside14 (_h : Root x) : ((4096807/10000000), (-5831264/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (4096807) (-5831264)
theorem slack14_8 (h : Root x) : d ((4096807/10000000), (-5831264/10000000)) (x 16, x 17) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (4096807) (-5831264) (16) (17) (2856459) (-7968511) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound16 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound17 h)
theorem slack14_9 (h : Root x) : d ((4096807/10000000), (-5831264/10000000)) (x 18, x 19) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (4096807) (-5831264) (18) (19) (6562095) (-6000515) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound18 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound19 h)
theorem slack14_13 (h : Root x) : d ((4096807/10000000), (-5831264/10000000)) (x 26, x 27) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (4096807) (-5831264) (26) (27) (3502925) (-3432599) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound26 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound27 h)
theorem inside15 (h : Root x) : (x 80, x 81) ∈ D :=
  inside_var_k% (x) (80) (81) (1903922) (-5518730) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound80 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound81 h)
theorem inside16 (h : Root x) : (x 82, x 83) ∈ D :=
  inside_var_k% (x) (82) (83) (6131257) (-3407615) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound82 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound83 h)
theorem inside17 (_h : Root x) : ((5787861/10000000), (-2154336/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (5787861) (-2154336)
theorem slack17_10 (h : Root x) : d ((5787861/10000000), (-2154336/10000000)) (x 20, x 21) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (5787861) (-2154336) (20) (21) (8405240) (-2089377) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound20 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound21 h)
theorem slack17_13 (h : Root x) : d ((5787861/10000000), (-2154336/10000000)) (x 26, x 27) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (5787861) (-2154336) (26) (27) (3502925) (-3432599) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound26 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound27 h)
theorem slack17_14 (h : Root x) : d ((5787861/10000000), (-2154336/10000000)) ((44/100), 0) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_14_k% (x) (h) (5787861) (-2154336)
theorem inside18 (_h : Root x) : ((-1416546/10000000), (2089838/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (-1416546) (2089838)
theorem slack18_11 (h : Root x) : d ((-1416546/10000000), (2089838/10000000)) (x 22, x 23) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-1416546) (2089838) (22) (23) (-4033249) (2113141) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound22 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound23 h)
theorem slack18_16 (h : Root x) : d ((-1416546/10000000), (2089838/10000000)) (x 30, x 31) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-1416546) (2089838) (30) (31) (-541933) (4556157) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound30 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound31 h)
theorem slack18_17 (h : Root x) : d ((-1416546/10000000), (2089838/10000000)) (x 32, x 33) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-1416546) (2089838) (32) (33) (158336) (0) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound32 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound33 h)
theorem inside19 (h : Root x) : (x 84, x 85) ∈ D :=
  inside_var_k% (x) (84) (85) (-2470114) (0) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound84 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound85 h)
theorem inside20 (h : Root x) : (x 86, x 87) ∈ D :=
  inside_var_k% (x) (86) (87) (1057070) (-2470027) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound86 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound87 h)
theorem inside21 (_h : Root x) : ((-1416546/10000000), (-2089838/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (-1416546) (-2089838)
theorem slack21_12 (h : Root x) : d ((-1416546/10000000), (-2089838/10000000)) (x 24, x 25) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-1416546) (-2089838) (24) (25) (-541933) (-4556157) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound24 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound25 h)
theorem slack21_17 (h : Root x) : d ((-1416546/10000000), (-2089838/10000000)) (x 32, x 33) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-1416546) (-2089838) (32) (33) (158336) (0) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound32 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound33 h)
theorem slack21_18 (h : Root x) : d ((-1416546/10000000), (-2089838/10000000)) (x 34, x 35) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-1416546) (-2089838) (34) (35) (-4033249) (-2113141) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound34 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound35 h)
theorem inside22 (h : Root x) : (x 88, x 89) ∈ D :=
  inside_var_k% (x) (88) (89) (-3170085) (-4595821) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound88 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound89 h)
theorem inside23 (_h : Root x) : ((2229168/10000000), (-1327981/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (2229168) (-1327981)
theorem slack23_13 (h : Root x) : d ((2229168/10000000), (-1327981/10000000)) (x 26, x 27) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (2229168) (-1327981) (26) (27) (3502925) (-3432599) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound26 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound27 h)
theorem slack23_14 (h : Root x) : d ((2229168/10000000), (-1327981/10000000)) ((44/100), 0) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_14_k% (x) (h) (2229168) (-1327981)
theorem slack23_17 (h : Root x) : d ((2229168/10000000), (-1327981/10000000)) (x 32, x 33) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (2229168) (-1327981) (32) (33) (158336) (0) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound32 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound33 h)
theorem inside24 (_h : Root x) : ((2229168/10000000), (1327981/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (2229168) (1327981)
theorem slack24_14 (h : Root x) : d ((2229168/10000000), (1327981/10000000)) ((44/100), 0) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_14_k% (x) (h) (2229168) (1327981)
theorem slack24_15 (h : Root x) : d ((2229168/10000000), (1327981/10000000)) (x 28, x 29) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (2229168) (1327981) (28) (29) (3502925) (3432599) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound28 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound29 h)
theorem slack24_17 (h : Root x) : d ((2229168/10000000), (1327981/10000000)) (x 32, x 33) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (2229168) (1327981) (32) (33) (158336) (0) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound32 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound33 h)
theorem inside25 (h : Root x) : (x 90, x 91) ∈ D :=
  inside_var_k% (x) (90) (91) (1057070) (2470027) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound90 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound91 h)
theorem inside26 (_h : Root x) : ((-5594855/10000000), (-4209104/10000000)) ∈ D := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using inside_const_k% (-5594855) (-4209104)
theorem slack26_18 (h : Root x) : d ((-5594855/10000000), (-4209104/10000000)) (x 34, x 35) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-5594855) (-4209104) (34) (35) (-4033249) (-2113141) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound34 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound35 h)
theorem slack26_19 (h : Root x) : d ((-5594855/10000000), (-4209104/10000000)) (x 36, x 37) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-5594855) (-4209104) (36) (37) (-4762690) (-6686840) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound36 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound37 h)
theorem slack26_20 (h : Root x) : d ((-5594855/10000000), (-4209104/10000000)) (x 38, x 39) ≤ x 92 := by
  simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using slack_var_k% (x) (h) (-5594855) (-4209104) (38) (39) (-8208439) (-4238311) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound38 h) (by simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] using bound39 h)

end
end Cover21
