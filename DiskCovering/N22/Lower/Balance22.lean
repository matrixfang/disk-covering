import DiskCovering.N22.Lower.Frame22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false
theorem hubCos (t : ℝ) :
    cos (base t 0) + cos (base t 1) + cos (base t 2) + cos (base t 3) + cos (base t 4) + cos (base t 5) + cos (base t 6) = 0 := by
  have pos := sin_pos_of_pos_of_lt_pi hpos (show h < π by unfold h;linarith [pi_pos])
  apply (mul_eq_zero.mp (show 2*sin h * _ = 0 from ?_)).resolve_left (by positivity)
  have aux (x : ℝ) : 2*sin h*cos x = sin (x+h)-sin (x-h) := by rw [sin_add,sin_sub];ring
  have e0 := aux (base t 0)
  have e1 := aux (base t 1)
  rw [show base t 1-h = base t 0+h by norm_num [base,tau]; ring] at e1
  have e2 := aux (base t 2)
  rw [show base t 2-h = base t 1+h by norm_num [base,tau]; ring] at e2
  have e3 := aux (base t 3)
  rw [show base t 3-h = base t 2+h by norm_num [base,tau]; ring] at e3
  have e4 := aux (base t 4)
  rw [show base t 4-h = base t 3+h by norm_num [base,tau]; ring] at e4
  have e5 := aux (base t 5)
  rw [show base t 5-h = base t 4+h by norm_num [base,tau]; ring] at e5
  have e6 := aux (base t 6)
  rw [show base t 6-h = base t 5+h by norm_num [base,tau]; ring] at e6
  rw [show base t 6+h=base t 0-h+2*π by norm_num [base,tau,h];ring,sin_add_two_pi] at e6
  linarith only [e0,e1,e2,e3,e4,e5,e6]
theorem hubSin (t : ℝ) :
    sin (base t 0) + sin (base t 1) + sin (base t 2) + sin (base t 3) + sin (base t 4) + sin (base t 5) + sin (base t 6) = 0 := by
  have e := hubCos (t-π/2)
  have r (i : ℕ) : base (t-π/2) i = base t i-π/2 := by unfold base;ring
  simpa only [r,cos_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add] using e

theorem balance49 (d : Points) (t : ℝ) :
    (a*f)*force d (frame t) 49 21 + (a*f)*force d (frame t) 49 22 + (a*f)*force d (frame t) 49 23 + (a*f)*force d (frame t) 49 24 + (a*f)*force d (frame t) 49 25 + (a*f)*force d (frame t) 49 26 + (a*f)*force d (frame t) 49 27 = 0 := by
  unfold force
  rw [show frame t 21 = V (base t 1) 1 0 from rfl]
  rw [show frame t 22 = V (base t 2) 1 0 from rfl]
  rw [show frame t 23 = V (base t 3) 1 0 from rfl]
  rw [show frame t 24 = V (base t 4) 1 0 from rfl]
  rw [show frame t 25 = V (base t 0) 1 0 from rfl]
  rw [show frame t 26 = V (base t 6) 1 0 from rfl]
  rw [show frame t 27 = V (base t 5) 1 0 from rfl]
  rw [show frame t 49 = V (base t 0) 0 0 from rfl]
  simp only [work,V]
  linear_combination -2*a*f*candidate*(d 49).1*hubCos t -2*a*f*candidate*(d 49).2*hubSin t
theorem balance0 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 0 28 + (a-1)*force d (frame t) 0 29 + (a*(a-1))*force d (frame t) 0 42 = 0 := by
  unfold force
  rw [show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  rw [show frame t 29 = V (base t 0) (2*p) (2*q) from (show V (base t 0) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 42 = V (base t 0) p q from (show V (base t 0) p q = _ from rfl)]
  rw [show frame t 0 = V (base t 0) (p+1) q from (show V (base t 0) (p+1) q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance1 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 1 29 + (a-1)*force d (frame t) 1 30 + (a*(a-1))*force d (frame t) 1 42 = 0 := by
  unfold force
  rw [show frame t 29 = V (base t 1) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 0) (2*p) (2*q) = _ from by rw [down1,backV])]
  rw [show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  rw [show frame t 42 = V (base t 1) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 0) p q = _ from by rw [down1,backV])]
  rw [show frame t 1 = V (base t 1) (p+1) (-q) from (show V (base t 1) (p+1) (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance2 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 2 30 + (a-1)*force d (frame t) 2 31 + (a*(a-1))*force d (frame t) 2 43 = 0 := by
  unfold force
  rw [show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  rw [show frame t 31 = V (base t 1) (2*p) (2*q) from (show V (base t 1) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 43 = V (base t 1) p q from (show V (base t 1) p q = _ from rfl)]
  rw [show frame t 2 = V (base t 1) (p+1) q from (show V (base t 1) (p+1) q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance3 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 3 31 + (a-1)*force d (frame t) 3 32 + (a*(a-1))*force d (frame t) 3 43 = 0 := by
  unfold force
  rw [show frame t 31 = V (base t 2) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 1) (2*p) (2*q) = _ from by rw [down2,backV])]
  rw [show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  rw [show frame t 43 = V (base t 2) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 1) p q = _ from by rw [down2,backV])]
  rw [show frame t 3 = V (base t 2) (p+1) (-q) from (show V (base t 2) (p+1) (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance4 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 4 32 + (a-1)*force d (frame t) 4 33 + (a*(a-1))*force d (frame t) 4 44 = 0 := by
  unfold force
  rw [show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  rw [show frame t 33 = V (base t 2) (2*p) (2*q) from (show V (base t 2) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 44 = V (base t 2) p q from (show V (base t 2) p q = _ from rfl)]
  rw [show frame t 4 = V (base t 2) (p+1) q from (show V (base t 2) (p+1) q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance5 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 5 33 + (a-1)*force d (frame t) 5 34 + (a*(a-1))*force d (frame t) 5 44 = 0 := by
  unfold force
  rw [show frame t 33 = V (base t 3) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 2) (2*p) (2*q) = _ from by rw [down3,backV])]
  rw [show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  rw [show frame t 44 = V (base t 3) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 2) p q = _ from by rw [down3,backV])]
  rw [show frame t 5 = V (base t 3) (p+1) (-q) from (show V (base t 3) (p+1) (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance6 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 6 34 + (a-1)*force d (frame t) 6 35 + (a*(a-1))*force d (frame t) 6 45 = 0 := by
  unfold force
  rw [show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  rw [show frame t 35 = V (base t 3) (2*p) (2*q) from (show V (base t 3) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 45 = V (base t 3) p q from (show V (base t 3) p q = _ from rfl)]
  rw [show frame t 6 = V (base t 3) (p+1) q from (show V (base t 3) (p+1) q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance7 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 7 35 + (a-1)*force d (frame t) 7 36 + (a*(a-1))*force d (frame t) 7 45 = 0 := by
  unfold force
  rw [show frame t 35 = V (base t 4) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 3) (2*p) (2*q) = _ from by rw [down4,backV])]
  rw [show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  rw [show frame t 45 = V (base t 4) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 3) p q = _ from by rw [down4,backV])]
  rw [show frame t 7 = V (base t 4) (p+1) (-q) from (show V (base t 4) (p+1) (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance8 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 8 36 + (a-1)*force d (frame t) 8 37 + (a*(a-1))*force d (frame t) 8 46 = 0 := by
  unfold force
  rw [show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  rw [show frame t 37 = V (base t 4) (2*p) (2*q) from (show V (base t 4) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 46 = V (base t 4) p q from (show V (base t 4) p q = _ from rfl)]
  rw [show frame t 8 = V (base t 4) (p+1) q from (show V (base t 4) (p+1) q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance9 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 9 37 + (a-1)*force d (frame t) 9 38 + (a*(a-1))*force d (frame t) 9 46 = 0 := by
  unfold force
  rw [show frame t 37 = V (base t 5) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 4) (2*p) (2*q) = _ from by rw [down5,backV])]
  rw [show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  rw [show frame t 46 = V (base t 5) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 4) p q = _ from by rw [down5,backV])]
  rw [show frame t 9 = V (base t 5) (p+1) (-q) from (show V (base t 5) (p+1) (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance10 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 10 38 + (a-1)*force d (frame t) 10 39 + (a*(a-1))*force d (frame t) 10 47 = 0 := by
  unfold force
  rw [show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  rw [show frame t 39 = V (base t 5) (2*p) (2*q) from (show V (base t 5) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 47 = V (base t 5) p q from (show V (base t 5) p q = _ from rfl)]
  rw [show frame t 10 = V (base t 5) (p+1) q from (show V (base t 5) (p+1) q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance11 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 11 39 + (a-1)*force d (frame t) 11 40 + (a*(a-1))*force d (frame t) 11 47 = 0 := by
  unfold force
  rw [show frame t 39 = V (base t 6) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 5) (2*p) (2*q) = _ from by rw [down6,backV])]
  rw [show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  rw [show frame t 47 = V (base t 6) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 5) p q = _ from by rw [down6,backV])]
  rw [show frame t 11 = V (base t 6) (p+1) (-q) from (show V (base t 6) (p+1) (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance12 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 12 40 + (a-1)*force d (frame t) 12 41 + (a*(a-1))*force d (frame t) 12 48 = 0 := by
  unfold force
  rw [show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  rw [show frame t 41 = V (base t 6) (2*p) (2*q) from (show V (base t 6) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 48 = V (base t 6) p q from (show V (base t 6) p q = _ from rfl)]
  rw [show frame t 12 = V (base t 6) (p+1) q from (show V (base t 6) (p+1) q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance13 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 13 28 + (a-1)*force d (frame t) 13 41 + (a*(a-1))*force d (frame t) 13 48 = 0 := by
  unfold force
  rw [show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  rw [show frame t 41 = V (base t 0) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 6) (2*p) (2*q) = _ from by rw [retreat,backV])]
  rw [show frame t 48 = V (base t 0) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 6) p q = _ from by rw [retreat,backV])]
  rw [show frame t 13 = V (base t 0) (p+1) (-q) from (show V (base t 0) (p+1) (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance14 (d : Points) (t : ℝ) :
    (a*e)*force d (frame t) 14 28 + e*force d (frame t) 14 42 + e*force d (frame t) 14 48 = 0 := by
  unfold force
  rw [show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  rw [show frame t 42 = V (base t 0) p q from (show V (base t 0) p q = _ from rfl)]
  rw [show frame t 48 = V (base t 0) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 6) p q = _ from by rw [retreat,backV])]
  rw [show frame t 14 = V (base t 0) (1+a) 0 from (show V (base t 0) (1+a) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance15 (d : Points) (t : ℝ) :
    (a*e)*force d (frame t) 15 40 + e*force d (frame t) 15 47 + e*force d (frame t) 15 48 = 0 := by
  unfold force
  rw [show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  rw [show frame t 47 = V (base t 6) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 5) p q = _ from by rw [down6,backV])]
  rw [show frame t 48 = V (base t 6) p q from (show V (base t 6) p q = _ from rfl)]
  rw [show frame t 15 = V (base t 6) (1+a) 0 from (show V (base t 6) (1+a) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance16 (d : Points) (t : ℝ) :
    (a*e)*force d (frame t) 16 38 + e*force d (frame t) 16 46 + e*force d (frame t) 16 47 = 0 := by
  unfold force
  rw [show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  rw [show frame t 46 = V (base t 5) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 4) p q = _ from by rw [down5,backV])]
  rw [show frame t 47 = V (base t 5) p q from (show V (base t 5) p q = _ from rfl)]
  rw [show frame t 16 = V (base t 5) (1+a) 0 from (show V (base t 5) (1+a) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance17 (d : Points) (t : ℝ) :
    (a*e)*force d (frame t) 17 36 + e*force d (frame t) 17 45 + e*force d (frame t) 17 46 = 0 := by
  unfold force
  rw [show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  rw [show frame t 45 = V (base t 4) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 3) p q = _ from by rw [down4,backV])]
  rw [show frame t 46 = V (base t 4) p q from (show V (base t 4) p q = _ from rfl)]
  rw [show frame t 17 = V (base t 4) (1+a) 0 from (show V (base t 4) (1+a) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance18 (d : Points) (t : ℝ) :
    (a*e)*force d (frame t) 18 34 + e*force d (frame t) 18 44 + e*force d (frame t) 18 45 = 0 := by
  unfold force
  rw [show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  rw [show frame t 44 = V (base t 3) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 2) p q = _ from by rw [down3,backV])]
  rw [show frame t 45 = V (base t 3) p q from (show V (base t 3) p q = _ from rfl)]
  rw [show frame t 18 = V (base t 3) (1+a) 0 from (show V (base t 3) (1+a) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance19 (d : Points) (t : ℝ) :
    (a*e)*force d (frame t) 19 32 + e*force d (frame t) 19 43 + e*force d (frame t) 19 44 = 0 := by
  unfold force
  rw [show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  rw [show frame t 43 = V (base t 2) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 1) p q = _ from by rw [down2,backV])]
  rw [show frame t 44 = V (base t 2) p q from (show V (base t 2) p q = _ from rfl)]
  rw [show frame t 19 = V (base t 2) (1+a) 0 from (show V (base t 2) (1+a) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance20 (d : Points) (t : ℝ) :
    (a*e)*force d (frame t) 20 30 + e*force d (frame t) 20 42 + e*force d (frame t) 20 43 = 0 := by
  unfold force
  rw [show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  rw [show frame t 42 = V (base t 1) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 0) p q = _ from by rw [down1,backV])]
  rw [show frame t 43 = V (base t 1) p q from (show V (base t 1) p q = _ from rfl)]
  rw [show frame t 20 = V (base t 1) (1+a) 0 from (show V (base t 1) (1+a) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance21 (d : Points) (t : ℝ) :
    f*force d (frame t) 21 42 + f*force d (frame t) 21 43 + (a*f)*force d (frame t) 21 49 = 0 := by
  unfold force
  rw [show frame t 42 = V (base t 1) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 0) p q = _ from by rw [down1,backV])]
  rw [show frame t 43 = V (base t 1) p q from (show V (base t 1) p q = _ from rfl)]
  rw [show frame t 49 = V (base t 1) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  rw [show frame t 21 = V (base t 1) 1 0 from (show V (base t 1) 1 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance22 (d : Points) (t : ℝ) :
    f*force d (frame t) 22 43 + f*force d (frame t) 22 44 + (a*f)*force d (frame t) 22 49 = 0 := by
  unfold force
  rw [show frame t 43 = V (base t 2) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 1) p q = _ from by rw [down2,backV])]
  rw [show frame t 44 = V (base t 2) p q from (show V (base t 2) p q = _ from rfl)]
  rw [show frame t 49 = V (base t 2) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  rw [show frame t 22 = V (base t 2) 1 0 from (show V (base t 2) 1 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance23 (d : Points) (t : ℝ) :
    f*force d (frame t) 23 44 + f*force d (frame t) 23 45 + (a*f)*force d (frame t) 23 49 = 0 := by
  unfold force
  rw [show frame t 44 = V (base t 3) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 2) p q = _ from by rw [down3,backV])]
  rw [show frame t 45 = V (base t 3) p q from (show V (base t 3) p q = _ from rfl)]
  rw [show frame t 49 = V (base t 3) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  rw [show frame t 23 = V (base t 3) 1 0 from (show V (base t 3) 1 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance24 (d : Points) (t : ℝ) :
    f*force d (frame t) 24 45 + f*force d (frame t) 24 46 + (a*f)*force d (frame t) 24 49 = 0 := by
  unfold force
  rw [show frame t 45 = V (base t 4) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 3) p q = _ from by rw [down4,backV])]
  rw [show frame t 46 = V (base t 4) p q from (show V (base t 4) p q = _ from rfl)]
  rw [show frame t 49 = V (base t 4) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  rw [show frame t 24 = V (base t 4) 1 0 from (show V (base t 4) 1 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance25 (d : Points) (t : ℝ) :
    f*force d (frame t) 25 42 + f*force d (frame t) 25 48 + (a*f)*force d (frame t) 25 49 = 0 := by
  unfold force
  rw [show frame t 42 = V (base t 0) p q from (show V (base t 0) p q = _ from rfl)]
  rw [show frame t 48 = V (base t 0) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 6) p q = _ from by rw [retreat,backV])]
  rw [show frame t 49 = V (base t 0) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  rw [show frame t 25 = V (base t 0) 1 0 from (show V (base t 0) 1 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance26 (d : Points) (t : ℝ) :
    f*force d (frame t) 26 47 + f*force d (frame t) 26 48 + (a*f)*force d (frame t) 26 49 = 0 := by
  unfold force
  rw [show frame t 47 = V (base t 6) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 5) p q = _ from by rw [down6,backV])]
  rw [show frame t 48 = V (base t 6) p q from (show V (base t 6) p q = _ from rfl)]
  rw [show frame t 49 = V (base t 6) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  rw [show frame t 26 = V (base t 6) 1 0 from (show V (base t 6) 1 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance27 (d : Points) (t : ℝ) :
    f*force d (frame t) 27 46 + f*force d (frame t) 27 47 + (a*f)*force d (frame t) 27 49 = 0 := by
  unfold force
  rw [show frame t 46 = V (base t 5) (p*(a/2)+q*q) (-p*q+q*(a/2)) from (show V (base t 4) p q = _ from by rw [down5,backV])]
  rw [show frame t 47 = V (base t 5) p q from (show V (base t 5) p q = _ from rfl)]
  rw [show frame t 49 = V (base t 5) 0 0 from (show V (base t 0) 0 0 = _ from by simp only [zeroV])]
  rw [show frame t 27 = V (base t 5) 1 0 from (show V (base t 5) 1 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance28 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 28 0 + (a-1)*force d (frame t) 28 13 + (a*e)*force d (frame t) 28 14 + b*force d (frame t) 28 50 + b*force d (frame t) 28 51 = 0 := by
  unfold force
  rw [show frame t 0 = V (base t 0) (p+1) q from (show V (base t 0) (p+1) q = _ from rfl)]
  rw [show frame t 13 = V (base t 0) (p+1) (-q) from (show V (base t 0) (p+1) (-q) = _ from rfl)]
  rw [show frame t 14 = V (base t 0) (1+a) 0 from (show V (base t 0) (1+a) 0 = _ from rfl)]
  rw [show frame t 50 = V (base t 0) X (-q) from (show V (base t 0) X (-q) = _ from rfl)]
  rw [show frame t 51 = V (base t 0) X q from (show V (base t 0) X q = _ from rfl)]
  rw [show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance29 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 29 0 + (a-1)*force d (frame t) 29 1 + 1*force d (frame t) 29 51 + 1*force d (frame t) 29 52 = 0 := by
  unfold force
  rw [show frame t 0 = V (base t 0) (p+1) q from (show V (base t 0) (p+1) q = _ from rfl)]
  rw [show frame t 1 = V (base t 0) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 1) (p+1) (-q) = _ from by rw [up0,shiftV])]
  rw [show frame t 51 = V (base t 0) X q from (show V (base t 0) X q = _ from rfl)]
  rw [show frame t 52 = V (base t 0) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 1) X (-q) = _ from by rw [up0,shiftV])]
  rw [show frame t 29 = V (base t 0) (2*p) (2*q) from (show V (base t 0) (2*p) (2*q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance30 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 30 1 + (a-1)*force d (frame t) 30 2 + (a*e)*force d (frame t) 30 20 + b*force d (frame t) 30 52 + b*force d (frame t) 30 53 = 0 := by
  unfold force
  rw [show frame t 1 = V (base t 1) (p+1) (-q) from (show V (base t 1) (p+1) (-q) = _ from rfl)]
  rw [show frame t 2 = V (base t 1) (p+1) q from (show V (base t 1) (p+1) q = _ from rfl)]
  rw [show frame t 20 = V (base t 1) (1+a) 0 from (show V (base t 1) (1+a) 0 = _ from rfl)]
  rw [show frame t 52 = V (base t 1) X (-q) from (show V (base t 1) X (-q) = _ from rfl)]
  rw [show frame t 53 = V (base t 1) X q from (show V (base t 1) X q = _ from rfl)]
  rw [show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance31 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 31 2 + (a-1)*force d (frame t) 31 3 + 1*force d (frame t) 31 53 + 1*force d (frame t) 31 54 = 0 := by
  unfold force
  rw [show frame t 2 = V (base t 1) (p+1) q from (show V (base t 1) (p+1) q = _ from rfl)]
  rw [show frame t 3 = V (base t 1) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 2) (p+1) (-q) = _ from by rw [up1,shiftV])]
  rw [show frame t 53 = V (base t 1) X q from (show V (base t 1) X q = _ from rfl)]
  rw [show frame t 54 = V (base t 1) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 2) X (-q) = _ from by rw [up1,shiftV])]
  rw [show frame t 31 = V (base t 1) (2*p) (2*q) from (show V (base t 1) (2*p) (2*q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance32 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 32 3 + (a-1)*force d (frame t) 32 4 + (a*e)*force d (frame t) 32 19 + b*force d (frame t) 32 54 + b*force d (frame t) 32 55 = 0 := by
  unfold force
  rw [show frame t 3 = V (base t 2) (p+1) (-q) from (show V (base t 2) (p+1) (-q) = _ from rfl)]
  rw [show frame t 4 = V (base t 2) (p+1) q from (show V (base t 2) (p+1) q = _ from rfl)]
  rw [show frame t 19 = V (base t 2) (1+a) 0 from (show V (base t 2) (1+a) 0 = _ from rfl)]
  rw [show frame t 54 = V (base t 2) X (-q) from (show V (base t 2) X (-q) = _ from rfl)]
  rw [show frame t 55 = V (base t 2) X q from (show V (base t 2) X q = _ from rfl)]
  rw [show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance33 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 33 4 + (a-1)*force d (frame t) 33 5 + 1*force d (frame t) 33 55 + 1*force d (frame t) 33 56 = 0 := by
  unfold force
  rw [show frame t 4 = V (base t 2) (p+1) q from (show V (base t 2) (p+1) q = _ from rfl)]
  rw [show frame t 5 = V (base t 2) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 3) (p+1) (-q) = _ from by rw [up2,shiftV])]
  rw [show frame t 55 = V (base t 2) X q from (show V (base t 2) X q = _ from rfl)]
  rw [show frame t 56 = V (base t 2) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 3) X (-q) = _ from by rw [up2,shiftV])]
  rw [show frame t 33 = V (base t 2) (2*p) (2*q) from (show V (base t 2) (2*p) (2*q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance34 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 34 5 + (a-1)*force d (frame t) 34 6 + (a*e)*force d (frame t) 34 18 + b*force d (frame t) 34 56 + b*force d (frame t) 34 57 = 0 := by
  unfold force
  rw [show frame t 5 = V (base t 3) (p+1) (-q) from (show V (base t 3) (p+1) (-q) = _ from rfl)]
  rw [show frame t 6 = V (base t 3) (p+1) q from (show V (base t 3) (p+1) q = _ from rfl)]
  rw [show frame t 18 = V (base t 3) (1+a) 0 from (show V (base t 3) (1+a) 0 = _ from rfl)]
  rw [show frame t 56 = V (base t 3) X (-q) from (show V (base t 3) X (-q) = _ from rfl)]
  rw [show frame t 57 = V (base t 3) X q from (show V (base t 3) X q = _ from rfl)]
  rw [show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance35 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 35 6 + (a-1)*force d (frame t) 35 7 + 1*force d (frame t) 35 57 + 1*force d (frame t) 35 58 = 0 := by
  unfold force
  rw [show frame t 6 = V (base t 3) (p+1) q from (show V (base t 3) (p+1) q = _ from rfl)]
  rw [show frame t 7 = V (base t 3) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 4) (p+1) (-q) = _ from by rw [up3,shiftV])]
  rw [show frame t 57 = V (base t 3) X q from (show V (base t 3) X q = _ from rfl)]
  rw [show frame t 58 = V (base t 3) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 4) X (-q) = _ from by rw [up3,shiftV])]
  rw [show frame t 35 = V (base t 3) (2*p) (2*q) from (show V (base t 3) (2*p) (2*q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance36 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 36 7 + (a-1)*force d (frame t) 36 8 + (a*e)*force d (frame t) 36 17 + b*force d (frame t) 36 58 + b*force d (frame t) 36 59 = 0 := by
  unfold force
  rw [show frame t 7 = V (base t 4) (p+1) (-q) from (show V (base t 4) (p+1) (-q) = _ from rfl)]
  rw [show frame t 8 = V (base t 4) (p+1) q from (show V (base t 4) (p+1) q = _ from rfl)]
  rw [show frame t 17 = V (base t 4) (1+a) 0 from (show V (base t 4) (1+a) 0 = _ from rfl)]
  rw [show frame t 58 = V (base t 4) X (-q) from (show V (base t 4) X (-q) = _ from rfl)]
  rw [show frame t 59 = V (base t 4) X q from (show V (base t 4) X q = _ from rfl)]
  rw [show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance37 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 37 8 + (a-1)*force d (frame t) 37 9 + 1*force d (frame t) 37 59 + 1*force d (frame t) 37 60 = 0 := by
  unfold force
  rw [show frame t 8 = V (base t 4) (p+1) q from (show V (base t 4) (p+1) q = _ from rfl)]
  rw [show frame t 9 = V (base t 4) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 5) (p+1) (-q) = _ from by rw [up4,shiftV])]
  rw [show frame t 59 = V (base t 4) X q from (show V (base t 4) X q = _ from rfl)]
  rw [show frame t 60 = V (base t 4) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 5) X (-q) = _ from by rw [up4,shiftV])]
  rw [show frame t 37 = V (base t 4) (2*p) (2*q) from (show V (base t 4) (2*p) (2*q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance38 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 38 9 + (a-1)*force d (frame t) 38 10 + (a*e)*force d (frame t) 38 16 + b*force d (frame t) 38 60 + b*force d (frame t) 38 61 = 0 := by
  unfold force
  rw [show frame t 9 = V (base t 5) (p+1) (-q) from (show V (base t 5) (p+1) (-q) = _ from rfl)]
  rw [show frame t 10 = V (base t 5) (p+1) q from (show V (base t 5) (p+1) q = _ from rfl)]
  rw [show frame t 16 = V (base t 5) (1+a) 0 from (show V (base t 5) (1+a) 0 = _ from rfl)]
  rw [show frame t 60 = V (base t 5) X (-q) from (show V (base t 5) X (-q) = _ from rfl)]
  rw [show frame t 61 = V (base t 5) X q from (show V (base t 5) X q = _ from rfl)]
  rw [show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance39 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 39 10 + (a-1)*force d (frame t) 39 11 + 1*force d (frame t) 39 61 + 1*force d (frame t) 39 62 = 0 := by
  unfold force
  rw [show frame t 10 = V (base t 5) (p+1) q from (show V (base t 5) (p+1) q = _ from rfl)]
  rw [show frame t 11 = V (base t 5) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 6) (p+1) (-q) = _ from by rw [up5,shiftV])]
  rw [show frame t 61 = V (base t 5) X q from (show V (base t 5) X q = _ from rfl)]
  rw [show frame t 62 = V (base t 5) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 6) X (-q) = _ from by rw [up5,shiftV])]
  rw [show frame t 39 = V (base t 5) (2*p) (2*q) from (show V (base t 5) (2*p) (2*q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance40 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 40 11 + (a-1)*force d (frame t) 40 12 + (a*e)*force d (frame t) 40 15 + b*force d (frame t) 40 62 + b*force d (frame t) 40 63 = 0 := by
  unfold force
  rw [show frame t 11 = V (base t 6) (p+1) (-q) from (show V (base t 6) (p+1) (-q) = _ from rfl)]
  rw [show frame t 12 = V (base t 6) (p+1) q from (show V (base t 6) (p+1) q = _ from rfl)]
  rw [show frame t 15 = V (base t 6) (1+a) 0 from (show V (base t 6) (1+a) 0 = _ from rfl)]
  rw [show frame t 62 = V (base t 6) X (-q) from (show V (base t 6) X (-q) = _ from rfl)]
  rw [show frame t 63 = V (base t 6) X q from (show V (base t 6) X q = _ from rfl)]
  rw [show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance41 (d : Points) (t : ℝ) :
    (a-1)*force d (frame t) 41 12 + (a-1)*force d (frame t) 41 13 + 1*force d (frame t) 41 50 + 1*force d (frame t) 41 63 = 0 := by
  unfold force
  rw [show frame t 12 = V (base t 6) (p+1) q from (show V (base t 6) (p+1) q = _ from rfl)]
  rw [show frame t 13 = V (base t 6) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 0) (p+1) (-q) = _ from by rw [advance,shiftV])]
  rw [show frame t 50 = V (base t 6) (X*(a/2)-(-q)*q) (X*q+(-q)*(a/2)) from (show V (base t 0) X (-q) = _ from by rw [advance,shiftV])]
  rw [show frame t 63 = V (base t 6) X q from (show V (base t 6) X q = _ from rfl)]
  rw [show frame t 41 = V (base t 6) (2*p) (2*q) from (show V (base t 6) (2*p) (2*q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance42 (d : Points) (t : ℝ) :
    (a*(a-1))*force d (frame t) 42 0 + (a*(a-1))*force d (frame t) 42 1 + e*force d (frame t) 42 14 + e*force d (frame t) 42 20 + f*force d (frame t) 42 21 + f*force d (frame t) 42 25 = 0 := by
  unfold force
  rw [show frame t 0 = V (base t 0) (p+1) q from (show V (base t 0) (p+1) q = _ from rfl)]
  rw [show frame t 1 = V (base t 0) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 1) (p+1) (-q) = _ from by rw [up0,shiftV])]
  rw [show frame t 14 = V (base t 0) (1+a) 0 from (show V (base t 0) (1+a) 0 = _ from rfl)]
  rw [show frame t 20 = V (base t 0) ((1+a)*(a/2)-0*q) ((1+a)*q+0*(a/2)) from (show V (base t 1) (1+a) 0 = _ from by rw [up0,shiftV])]
  rw [show frame t 21 = V (base t 0) (1*(a/2)-0*q) (1*q+0*(a/2)) from (show V (base t 1) 1 0 = _ from by rw [up0,shiftV])]
  rw [show frame t 25 = V (base t 0) 1 0 from (show V (base t 0) 1 0 = _ from rfl)]
  rw [show frame t 42 = V (base t 0) p q from (show V (base t 0) p q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance43 (d : Points) (t : ℝ) :
    (a*(a-1))*force d (frame t) 43 2 + (a*(a-1))*force d (frame t) 43 3 + e*force d (frame t) 43 19 + e*force d (frame t) 43 20 + f*force d (frame t) 43 21 + f*force d (frame t) 43 22 = 0 := by
  unfold force
  rw [show frame t 2 = V (base t 1) (p+1) q from (show V (base t 1) (p+1) q = _ from rfl)]
  rw [show frame t 3 = V (base t 1) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 2) (p+1) (-q) = _ from by rw [up1,shiftV])]
  rw [show frame t 19 = V (base t 1) ((1+a)*(a/2)-0*q) ((1+a)*q+0*(a/2)) from (show V (base t 2) (1+a) 0 = _ from by rw [up1,shiftV])]
  rw [show frame t 20 = V (base t 1) (1+a) 0 from (show V (base t 1) (1+a) 0 = _ from rfl)]
  rw [show frame t 21 = V (base t 1) 1 0 from (show V (base t 1) 1 0 = _ from rfl)]
  rw [show frame t 22 = V (base t 1) (1*(a/2)-0*q) (1*q+0*(a/2)) from (show V (base t 2) 1 0 = _ from by rw [up1,shiftV])]
  rw [show frame t 43 = V (base t 1) p q from (show V (base t 1) p q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance44 (d : Points) (t : ℝ) :
    (a*(a-1))*force d (frame t) 44 4 + (a*(a-1))*force d (frame t) 44 5 + e*force d (frame t) 44 18 + e*force d (frame t) 44 19 + f*force d (frame t) 44 22 + f*force d (frame t) 44 23 = 0 := by
  unfold force
  rw [show frame t 4 = V (base t 2) (p+1) q from (show V (base t 2) (p+1) q = _ from rfl)]
  rw [show frame t 5 = V (base t 2) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 3) (p+1) (-q) = _ from by rw [up2,shiftV])]
  rw [show frame t 18 = V (base t 2) ((1+a)*(a/2)-0*q) ((1+a)*q+0*(a/2)) from (show V (base t 3) (1+a) 0 = _ from by rw [up2,shiftV])]
  rw [show frame t 19 = V (base t 2) (1+a) 0 from (show V (base t 2) (1+a) 0 = _ from rfl)]
  rw [show frame t 22 = V (base t 2) 1 0 from (show V (base t 2) 1 0 = _ from rfl)]
  rw [show frame t 23 = V (base t 2) (1*(a/2)-0*q) (1*q+0*(a/2)) from (show V (base t 3) 1 0 = _ from by rw [up2,shiftV])]
  rw [show frame t 44 = V (base t 2) p q from (show V (base t 2) p q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance45 (d : Points) (t : ℝ) :
    (a*(a-1))*force d (frame t) 45 6 + (a*(a-1))*force d (frame t) 45 7 + e*force d (frame t) 45 17 + e*force d (frame t) 45 18 + f*force d (frame t) 45 23 + f*force d (frame t) 45 24 = 0 := by
  unfold force
  rw [show frame t 6 = V (base t 3) (p+1) q from (show V (base t 3) (p+1) q = _ from rfl)]
  rw [show frame t 7 = V (base t 3) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 4) (p+1) (-q) = _ from by rw [up3,shiftV])]
  rw [show frame t 17 = V (base t 3) ((1+a)*(a/2)-0*q) ((1+a)*q+0*(a/2)) from (show V (base t 4) (1+a) 0 = _ from by rw [up3,shiftV])]
  rw [show frame t 18 = V (base t 3) (1+a) 0 from (show V (base t 3) (1+a) 0 = _ from rfl)]
  rw [show frame t 23 = V (base t 3) 1 0 from (show V (base t 3) 1 0 = _ from rfl)]
  rw [show frame t 24 = V (base t 3) (1*(a/2)-0*q) (1*q+0*(a/2)) from (show V (base t 4) 1 0 = _ from by rw [up3,shiftV])]
  rw [show frame t 45 = V (base t 3) p q from (show V (base t 3) p q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance46 (d : Points) (t : ℝ) :
    (a*(a-1))*force d (frame t) 46 8 + (a*(a-1))*force d (frame t) 46 9 + e*force d (frame t) 46 16 + e*force d (frame t) 46 17 + f*force d (frame t) 46 24 + f*force d (frame t) 46 27 = 0 := by
  unfold force
  rw [show frame t 8 = V (base t 4) (p+1) q from (show V (base t 4) (p+1) q = _ from rfl)]
  rw [show frame t 9 = V (base t 4) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 5) (p+1) (-q) = _ from by rw [up4,shiftV])]
  rw [show frame t 16 = V (base t 4) ((1+a)*(a/2)-0*q) ((1+a)*q+0*(a/2)) from (show V (base t 5) (1+a) 0 = _ from by rw [up4,shiftV])]
  rw [show frame t 17 = V (base t 4) (1+a) 0 from (show V (base t 4) (1+a) 0 = _ from rfl)]
  rw [show frame t 24 = V (base t 4) 1 0 from (show V (base t 4) 1 0 = _ from rfl)]
  rw [show frame t 27 = V (base t 4) (1*(a/2)-0*q) (1*q+0*(a/2)) from (show V (base t 5) 1 0 = _ from by rw [up4,shiftV])]
  rw [show frame t 46 = V (base t 4) p q from (show V (base t 4) p q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance47 (d : Points) (t : ℝ) :
    (a*(a-1))*force d (frame t) 47 10 + (a*(a-1))*force d (frame t) 47 11 + e*force d (frame t) 47 15 + e*force d (frame t) 47 16 + f*force d (frame t) 47 26 + f*force d (frame t) 47 27 = 0 := by
  unfold force
  rw [show frame t 10 = V (base t 5) (p+1) q from (show V (base t 5) (p+1) q = _ from rfl)]
  rw [show frame t 11 = V (base t 5) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 6) (p+1) (-q) = _ from by rw [up5,shiftV])]
  rw [show frame t 15 = V (base t 5) ((1+a)*(a/2)-0*q) ((1+a)*q+0*(a/2)) from (show V (base t 6) (1+a) 0 = _ from by rw [up5,shiftV])]
  rw [show frame t 16 = V (base t 5) (1+a) 0 from (show V (base t 5) (1+a) 0 = _ from rfl)]
  rw [show frame t 26 = V (base t 5) (1*(a/2)-0*q) (1*q+0*(a/2)) from (show V (base t 6) 1 0 = _ from by rw [up5,shiftV])]
  rw [show frame t 27 = V (base t 5) 1 0 from (show V (base t 5) 1 0 = _ from rfl)]
  rw [show frame t 47 = V (base t 5) p q from (show V (base t 5) p q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance48 (d : Points) (t : ℝ) :
    (a*(a-1))*force d (frame t) 48 12 + (a*(a-1))*force d (frame t) 48 13 + e*force d (frame t) 48 14 + e*force d (frame t) 48 15 + f*force d (frame t) 48 25 + f*force d (frame t) 48 26 = 0 := by
  unfold force
  rw [show frame t 12 = V (base t 6) (p+1) q from (show V (base t 6) (p+1) q = _ from rfl)]
  rw [show frame t 13 = V (base t 6) ((p+1)*(a/2)-(-q)*q) ((p+1)*q+(-q)*(a/2)) from (show V (base t 0) (p+1) (-q) = _ from by rw [advance,shiftV])]
  rw [show frame t 14 = V (base t 6) ((1+a)*(a/2)-0*q) ((1+a)*q+0*(a/2)) from (show V (base t 0) (1+a) 0 = _ from by rw [advance,shiftV])]
  rw [show frame t 15 = V (base t 6) (1+a) 0 from (show V (base t 6) (1+a) 0 = _ from rfl)]
  rw [show frame t 25 = V (base t 6) (1*(a/2)-0*q) (1*q+0*(a/2)) from (show V (base t 0) 1 0 = _ from by rw [advance,shiftV])]
  rw [show frame t 26 = V (base t 6) 1 0 from (show V (base t 6) 1 0 = _ from rfl)]
  rw [show frame t 48 = V (base t 6) p q from (show V (base t 6) p q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance50 (d : Points) (t : ℝ) :
    b*force d (frame t) 50 28 + 1*force d (frame t) 50 41 = load*work (d 50) (frame t 50) := by
  unfold force
  rw [show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  rw [show frame t 41 = V (base t 0) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 6) (2*p) (2*q) = _ from by rw [retreat,backV])]
  rw [show frame t 50 = V (base t 0) X (-q) from (show V (base t 0) X (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance51 (d : Points) (t : ℝ) :
    b*force d (frame t) 51 28 + 1*force d (frame t) 51 29 = load*work (d 51) (frame t 51) := by
  unfold force
  rw [show frame t 28 = V (base t 0) (2*p) 0 from (show V (base t 0) (2*p) 0 = _ from rfl)]
  rw [show frame t 29 = V (base t 0) (2*p) (2*q) from (show V (base t 0) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 51 = V (base t 0) X q from (show V (base t 0) X q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance52 (d : Points) (t : ℝ) :
    1*force d (frame t) 52 29 + b*force d (frame t) 52 30 = load*work (d 52) (frame t 52) := by
  unfold force
  rw [show frame t 29 = V (base t 1) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 0) (2*p) (2*q) = _ from by rw [down1,backV])]
  rw [show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  rw [show frame t 52 = V (base t 1) X (-q) from (show V (base t 1) X (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance53 (d : Points) (t : ℝ) :
    b*force d (frame t) 53 30 + 1*force d (frame t) 53 31 = load*work (d 53) (frame t 53) := by
  unfold force
  rw [show frame t 30 = V (base t 1) (2*p) 0 from (show V (base t 1) (2*p) 0 = _ from rfl)]
  rw [show frame t 31 = V (base t 1) (2*p) (2*q) from (show V (base t 1) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 53 = V (base t 1) X q from (show V (base t 1) X q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance54 (d : Points) (t : ℝ) :
    1*force d (frame t) 54 31 + b*force d (frame t) 54 32 = load*work (d 54) (frame t 54) := by
  unfold force
  rw [show frame t 31 = V (base t 2) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 1) (2*p) (2*q) = _ from by rw [down2,backV])]
  rw [show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  rw [show frame t 54 = V (base t 2) X (-q) from (show V (base t 2) X (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance55 (d : Points) (t : ℝ) :
    b*force d (frame t) 55 32 + 1*force d (frame t) 55 33 = load*work (d 55) (frame t 55) := by
  unfold force
  rw [show frame t 32 = V (base t 2) (2*p) 0 from (show V (base t 2) (2*p) 0 = _ from rfl)]
  rw [show frame t 33 = V (base t 2) (2*p) (2*q) from (show V (base t 2) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 55 = V (base t 2) X q from (show V (base t 2) X q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance56 (d : Points) (t : ℝ) :
    1*force d (frame t) 56 33 + b*force d (frame t) 56 34 = load*work (d 56) (frame t 56) := by
  unfold force
  rw [show frame t 33 = V (base t 3) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 2) (2*p) (2*q) = _ from by rw [down3,backV])]
  rw [show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  rw [show frame t 56 = V (base t 3) X (-q) from (show V (base t 3) X (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance57 (d : Points) (t : ℝ) :
    b*force d (frame t) 57 34 + 1*force d (frame t) 57 35 = load*work (d 57) (frame t 57) := by
  unfold force
  rw [show frame t 34 = V (base t 3) (2*p) 0 from (show V (base t 3) (2*p) 0 = _ from rfl)]
  rw [show frame t 35 = V (base t 3) (2*p) (2*q) from (show V (base t 3) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 57 = V (base t 3) X q from (show V (base t 3) X q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance58 (d : Points) (t : ℝ) :
    1*force d (frame t) 58 35 + b*force d (frame t) 58 36 = load*work (d 58) (frame t 58) := by
  unfold force
  rw [show frame t 35 = V (base t 4) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 3) (2*p) (2*q) = _ from by rw [down4,backV])]
  rw [show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  rw [show frame t 58 = V (base t 4) X (-q) from (show V (base t 4) X (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance59 (d : Points) (t : ℝ) :
    b*force d (frame t) 59 36 + 1*force d (frame t) 59 37 = load*work (d 59) (frame t 59) := by
  unfold force
  rw [show frame t 36 = V (base t 4) (2*p) 0 from (show V (base t 4) (2*p) 0 = _ from rfl)]
  rw [show frame t 37 = V (base t 4) (2*p) (2*q) from (show V (base t 4) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 59 = V (base t 4) X q from (show V (base t 4) X q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance60 (d : Points) (t : ℝ) :
    1*force d (frame t) 60 37 + b*force d (frame t) 60 38 = load*work (d 60) (frame t 60) := by
  unfold force
  rw [show frame t 37 = V (base t 5) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 4) (2*p) (2*q) = _ from by rw [down5,backV])]
  rw [show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  rw [show frame t 60 = V (base t 5) X (-q) from (show V (base t 5) X (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance61 (d : Points) (t : ℝ) :
    b*force d (frame t) 61 38 + 1*force d (frame t) 61 39 = load*work (d 61) (frame t 61) := by
  unfold force
  rw [show frame t 38 = V (base t 5) (2*p) 0 from (show V (base t 5) (2*p) 0 = _ from rfl)]
  rw [show frame t 39 = V (base t 5) (2*p) (2*q) from (show V (base t 5) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 61 = V (base t 5) X q from (show V (base t 5) X q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance62 (d : Points) (t : ℝ) :
    1*force d (frame t) 62 39 + b*force d (frame t) 62 40 = load*work (d 62) (frame t 62) := by
  unfold force
  rw [show frame t 39 = V (base t 6) ((2*p)*(a/2)+(2*q)*q) (-(2*p)*q+(2*q)*(a/2)) from (show V (base t 5) (2*p) (2*q) = _ from by rw [down6,backV])]
  rw [show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  rw [show frame t 62 = V (base t 6) X (-q) from (show V (base t 6) X (-q) = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
theorem balance63 (d : Points) (t : ℝ) :
    b*force d (frame t) 63 40 + 1*force d (frame t) 63 41 = load*work (d 63) (frame t 63) := by
  unfold force
  rw [show frame t 40 = V (base t 6) (2*p) 0 from (show V (base t 6) (2*p) 0 = _ from rfl)]
  rw [show frame t 41 = V (base t 6) (2*p) (2*q) from (show V (base t 6) (2*p) (2*q) = _ from rfl)]
  rw [show frame t 63 = V (base t 6) X q from (show V (base t 6) X q = _ from rfl)]
  simp only [V,work,X,p,e,b,f,load]
  have l := cubic
  have m := qsq
  grind
end
end DiskCover.TwentyTwo.Stress
