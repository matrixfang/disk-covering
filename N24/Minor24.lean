import Mechanics24
import E24Polys
namespace Cover24
open DiskCover
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

-- Scale all components by the same denominator, including the two corrections.
def D88 : ℤ := 10^88
def raw24 (i : ℕ) := numTree.getD 0 i
def pos24 (u : ℕ) : ℤ × ℤ :=
  if u < 57 then (raw24 (2*u), raw24 (2*u+1)) else (D88,0)
def offset24 (i : Fin 90) :=
  let e := ends i
  pos24 e.1 - pos24 e.2
def rodK (i : Fin 90) : ℤ := raw24 (wi i).val - 4*59*48*48*10^79
def rodM (i : Fin 90) : ℤ := 16*raw24 (wi i).val
def arcK (j : Fin 14) : ℤ := -(raw24 (li j).val + 576*10^81)
def arcM : ℤ := 10^87

def coeff24 (k m : ℤ) (v : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let diag := fun t => (10^10*(k*D88^2 + m*t*t)) / D88^3 - 4
  (diag v.1, 10^10*m*v.1*v.2 / D88^3, diag v.2)

def check24 (k m : ℤ) (v : ℤ × ℤ) (a b c : ℤ) : Prop :=
  |v.1| ≤ 2*D88 ∧ |v.2| ≤ 2*D88 ∧ |k| ≤ 2*D88 ∧ |m| ≤ 2*D88 ∧
  |10^10*m*v.1*v.2 - b*D88^3| ≤ D88^3 ∧
  (a+4)*D88^3 ≤ 10^10*(k*D88^2 + m*v.1*v.1) ∧
  (c+4)*D88^3 ≤ 10^10*(k*D88^2 + m*v.2*v.2)
instance (k m : ℤ) (v : ℤ × ℤ) (a b c : ℤ) : Decidable (check24 k m v a b c) := by
  unfold check24
  infer_instance

private def near (x : ℝ) (z : ℤ) := |x - z / (D88 : ℝ)| ≤ 1/10^16

private theorem close_of_near {x : ℝ} {z : ℤ} (e : near x z) (q : |z| ≤ 2*D88) :
    Close x (z / (D88 : ℝ)) := by
  refine ⟨e,?_⟩
  have hp : (0:ℝ) < D88 := by norm_num [D88]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact_mod_cast q

private theorem check24_sound {x : P} {k m : ℝ} {K M a b c : ℤ} {v : ℤ × ℤ}
    (hx : near x.1 v.1) (hy : near x.2 v.2) (hk : near k K) (hm : near m M)
    (ok : check24 K M v a b c) : Minor k m x a b c := by
  obtain ⟨u,w,p,q,h1,h2,h3⟩ := ok
  apply verifyMinor (close_of_near hx u) (close_of_near hy w)
    (close_of_near hk p) (close_of_near hm q)
  · have hp : (0:ℝ) < D88 := by norm_num [D88]
    rw [zero_add, show (10:ℝ)^10 * (M / (D88:ℝ) * (v.1 / (D88:ℝ)) * (v.2 / (D88:ℝ))) - b =
      (10^10*M*v.1*v.2 - b*(D88:ℝ)^3)/(D88:ℝ)^3 by field_simp]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (D88:ℝ)^3), div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h1
  · have hp : (0:ℝ) < D88 := by norm_num [D88]
    field_simp
    have h : ((a:ℝ)+4)*D88^3 ≤ 10^10*(K*(D88:ℝ)^2 + M*v.1*v.1) := by exact_mod_cast h2
    linarith only [h]
  · have hp : (0:ℝ) < D88 := by norm_num [D88]
    field_simp
    have h : ((c:ℝ)+4)*D88^3 ≤ 10^10*(K*(D88:ℝ)^2 + M*v.2*v.2) := by exact_mod_cast h3
    linarith only [h]

private theorem coord24 (i : Fin 219) : |solution i - raw24 i.val / (D88 : ℝ)| ≤ 1/10^65 := by
  unfold raw24
  rw [numTree_eq]
  simpa only [D88,mid,Int.cast_pow,Int.cast_ofNat] using root.1 i

private theorem pos24_close (u : Fin 58) :
    |(X u.val).1 - (pos24 u.val).1 / (D88 : ℝ)| ≤ 1/10^65 ∧
    |(X u.val).2 - (pos24 u.val).2 / (D88 : ℝ)| ≤ 1/10^65 := by
  by_cases low : u.val < 57
  · have hx : X u.val = (solution ⟨2*u.val,by omega⟩,solution ⟨2*u.val+1,by omega⟩) := by
      fin_cases u <;> first | rfl | (dsimp at low; omega)
    rw [hx,pos24,ite_eq_left low]
    exact ⟨coord24 ⟨2*u.val,by omega⟩,coord24 ⟨2*u.val+1,by omega⟩⟩
  · rw [show u.val = 57 by omega]
    norm_num [pos24,X,D88]

def rodCoeffs (i : Fin 90) := coeff24 (rodK i) (rodM i) (offset24 i)
def arcCoeffs (j : Fin 14) := coeff24 (arcK j) arcM (pos24 (23+j.val))
def checkRodMinor (i : Fin 90) (a b c : ℤ) :=
  decide (check24 (rodK i) (rodM i) (offset24 i) a b c)
def checkArcMinor (j : Fin 14) (a b c : ℤ) :=
  decide (check24 (arcK j) arcM (pos24 (23+j.val)) a b c)

theorem rodMinorExplicit (i : Fin 90) (a b c : ℤ) (ok : checkRodMinor i a b c = true) :
    Minor (weight i-4*Independent24.Stress.budget) (16*weight i) (vec X i) a b c := by
  have lim : ∀ i : Fin 90, (ends i).1 < 58 ∧ (ends i).2 < 58 := by decide +kernel
  have u := pos24_close ⟨_,(lim i).1⟩
  have v := pos24_close ⟨_,(lim i).2⟩
  have t := coord24 (wi i)
  dsimp only at u v
  apply check24_sound _ _ _ _ (of_decide_eq_true ok)
  · simp only [near,vec,offset24,Prod.fst_sub,Int.cast_sub,sub_div,abs_le]
    constructor <;> linarith only [abs_le.mp u.1,abs_le.mp v.1]
  · simp only [near,vec,offset24,Prod.snd_sub,Int.cast_sub,sub_div,abs_le]
    constructor <;> linarith only [abs_le.mp u.2,abs_le.mp v.2]
  · norm_num [near,weight,rodK,Independent24.Stress.budget,D88,abs_le] at t ⊢
    constructor <;> linarith
  · norm_num [near,weight,rodM,D88,abs_le] at t ⊢
    constructor <;> linarith

theorem arcMinorExplicit (j : Fin 14) (a b c : ℤ) (ok : checkArcMinor j a b c = true) :
    Minor (-(radial j+(6/125:ℝ)^2/40)) (1/10) (arc X j) a b c := by
  have u := pos24_close ⟨23+j.val,by omega⟩
  have t := coord24 (li j)
  apply check24_sound _ _ _ _ (of_decide_eq_true ok)
  · exact u.1.trans (by norm_num)
  · exact u.2.trans (by norm_num)
  · norm_num [near,radial,arcK,D88,abs_le] at t ⊢
    constructor <;> linarith
  · norm_num [near,arcM,D88]
end
end Cover24
