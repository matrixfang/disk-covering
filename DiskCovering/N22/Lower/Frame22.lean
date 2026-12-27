import DiskCovering.N22.Lower.Forces22
import DiskCovering.N22.Lower.Window22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000
def base (t : ℝ) (i : ℕ) := t+β+i*tau
def frame (t : ℝ) : Points
  | 0 => V (base t 0) (p+1) q
  | 1 => V (base t 1) (p+1) (-q)
  | 2 => V (base t 1) (p+1) q
  | 3 => V (base t 2) (p+1) (-q)
  | 4 => V (base t 2) (p+1) q
  | 5 => V (base t 3) (p+1) (-q)
  | 6 => V (base t 3) (p+1) q
  | 7 => V (base t 4) (p+1) (-q)
  | 8 => V (base t 4) (p+1) q
  | 9 => V (base t 5) (p+1) (-q)
  | 10 => V (base t 5) (p+1) q
  | 11 => V (base t 6) (p+1) (-q)
  | 12 => V (base t 6) (p+1) q
  | 13 => V (base t 0) (p+1) (-q)
  | 14 => V (base t 0) (1+a) 0
  | 15 => V (base t 6) (1+a) 0
  | 16 => V (base t 5) (1+a) 0
  | 17 => V (base t 4) (1+a) 0
  | 18 => V (base t 3) (1+a) 0
  | 19 => V (base t 2) (1+a) 0
  | 20 => V (base t 1) (1+a) 0
  | 21 => V (base t 1) 1 0
  | 22 => V (base t 2) 1 0
  | 23 => V (base t 3) 1 0
  | 24 => V (base t 4) 1 0
  | 25 => V (base t 0) 1 0
  | 26 => V (base t 6) 1 0
  | 27 => V (base t 5) 1 0
  | 28 => V (base t 0) (2*p) 0
  | 29 => V (base t 0) (2*p) (2*q)
  | 30 => V (base t 1) (2*p) 0
  | 31 => V (base t 1) (2*p) (2*q)
  | 32 => V (base t 2) (2*p) 0
  | 33 => V (base t 2) (2*p) (2*q)
  | 34 => V (base t 3) (2*p) 0
  | 35 => V (base t 3) (2*p) (2*q)
  | 36 => V (base t 4) (2*p) 0
  | 37 => V (base t 4) (2*p) (2*q)
  | 38 => V (base t 5) (2*p) 0
  | 39 => V (base t 5) (2*p) (2*q)
  | 40 => V (base t 6) (2*p) 0
  | 41 => V (base t 6) (2*p) (2*q)
  | 42 => V (base t 0) p q
  | 43 => V (base t 1) p q
  | 44 => V (base t 2) p q
  | 45 => V (base t 3) p q
  | 46 => V (base t 4) p q
  | 47 => V (base t 5) p q
  | 48 => V (base t 6) p q
  | 49 => V (base t 0) 0 0
  | 50 => V (base t 0) X (-q)
  | 51 => V (base t 0) X q
  | 52 => V (base t 1) X (-q)
  | 53 => V (base t 1) X q
  | 54 => V (base t 2) X (-q)
  | 55 => V (base t 2) X q
  | 56 => V (base t 3) X (-q)
  | 57 => V (base t 3) X q
  | 58 => V (base t 4) X (-q)
  | 59 => V (base t 4) X q
  | 60 => V (base t 5) X (-q)
  | 61 => V (base t 5) X q
  | 62 => V (base t 6) X (-q)
  | 63 => V (base t 6) X q
  | _ => (0,0)

theorem zeroV (t : ℝ) : V t 0 0 = (0,0) := by simp [V]
theorem advance (t : ℝ) (x y : ℝ) : V (base t 0) x y = V (base t 6+tau) x y := by
  rw [show base t 6+tau = base t 0+2*π by norm_num [base,tau,h]; ring]
  simp [V]
theorem retreat (t : ℝ) (x y : ℝ) : V (base t 6) x y = V (base t 0-tau) x y := by
  rw [show base t 6 = base t 0-tau+2*π by norm_num [base,tau,h]; ring]
  simp [V]
theorem up0 (t : ℝ) : base t 1 = base t 0+tau := by norm_num [base] <;> ring
theorem down1 (t : ℝ) : base t 0 = base t 1-tau := by rw [up0]; ring
theorem up1 (t : ℝ) : base t 2 = base t 1+tau := by norm_num [base] <;> ring
theorem down2 (t : ℝ) : base t 1 = base t 2-tau := by rw [up1]; ring
theorem up2 (t : ℝ) : base t 3 = base t 2+tau := by norm_num [base] <;> ring
theorem down3 (t : ℝ) : base t 2 = base t 3-tau := by rw [up2]; ring
theorem up3 (t : ℝ) : base t 4 = base t 3+tau := by norm_num [base] <;> ring
theorem down4 (t : ℝ) : base t 3 = base t 4-tau := by rw [up3]; ring
theorem up4 (t : ℝ) : base t 5 = base t 4+tau := by norm_num [base] <;> ring
theorem down5 (t : ℝ) : base t 4 = base t 5-tau := by rw [up4]; ring
theorem up5 (t : ℝ) : base t 6 = base t 5+tau := by norm_num [base] <;> ring
theorem down6 (t : ℝ) : base t 5 = base t 6-tau := by rw [up5]; ring
theorem anchor (t : ℝ) (i : ℕ) (hi : i < 14) :
    frame t (50+i) = (cos (phase t i),sin (phase t i)) := by
  interval_cases i
  · change V (base t 0) X (-q) = _
    rw [(polarV _).2,show phase t 0 = base t 0-β by norm_num [phase,base] <;> ring]
  · change V (base t 0) X q = _
    rw [(polarV _).1,show phase t 1 = base t 0+β by norm_num [phase,base] <;> ring]
  · change V (base t 1) X (-q) = _
    rw [(polarV _).2,show phase t 2 = base t 1-β by norm_num [phase,base] <;> ring]
  · change V (base t 1) X q = _
    rw [(polarV _).1,show phase t 3 = base t 1+β by norm_num [phase,base] <;> ring]
  · change V (base t 2) X (-q) = _
    rw [(polarV _).2,show phase t 4 = base t 2-β by norm_num [phase,base] <;> ring]
  · change V (base t 2) X q = _
    rw [(polarV _).1,show phase t 5 = base t 2+β by norm_num [phase,base] <;> ring]
  · change V (base t 3) X (-q) = _
    rw [(polarV _).2,show phase t 6 = base t 3-β by norm_num [phase,base] <;> ring]
  · change V (base t 3) X q = _
    rw [(polarV _).1,show phase t 7 = base t 3+β by norm_num [phase,base] <;> ring]
  · change V (base t 4) X (-q) = _
    rw [(polarV _).2,show phase t 8 = base t 4-β by norm_num [phase,base] <;> ring]
  · change V (base t 4) X q = _
    rw [(polarV _).1,show phase t 9 = base t 4+β by norm_num [phase,base] <;> ring]
  · change V (base t 5) X (-q) = _
    rw [(polarV _).2,show phase t 10 = base t 5-β by norm_num [phase,base] <;> ring]
  · change V (base t 5) X q = _
    rw [(polarV _).1,show phase t 11 = base t 5+β by norm_num [phase,base] <;> ring]
  · change V (base t 6) X (-q) = _
    rw [(polarV _).2,show phase t 12 = base t 6-β by norm_num [phase,base] <;> ring]
  · change V (base t 6) X q = _
    rw [(polarV _).1,show phase t 13 = base t 6+β by norm_num [phase,base] <;> ring]
end
end DiskCover.TwentyTwo.Stress
