import DiskCovering.N22.Classification.Corner13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri
noncomputable section
set_option maxHeartbeats 1800000

theorem opposite (p q r : P) :
    tri p q r * (1-cos (corner p q r)) ≤ norm2 (half q r)*sin (corner p q r)
      ∨ tri p q r ≤ 0 := by
  by_cases h : tri p q r ≤ 0
  · exact Or.inr h
  left
  let a := corner p q r
  let m := len (q-p)*len (r-p)
  have e : 2*tri p q r = m*sin a := (coord p q r).1.symm
  have f : m*cos a = dot (q-p) (r-p) := (coord p q r).2
  have b : m*(1-cos a) ≤ 2*norm2 (half q r) := by
    have x := lenSq (q-p)
    have y := lenSq (r-p)
    have d : 4*norm2 (half q r) = norm2 (q-p)+norm2 (r-p)-2*dot (q-p) (r-p) := by
      simp only [half,norm2,dot,Prod.fst_sub,Prod.snd_sub]
      ring
    unfold m at *
    linarith only [x,y,d,f,sq_nonneg (len (q-p)-len (r-p))]
  have k := posCorner (lt_of_not_ge h)
  change tri p q r * (1-cos a) ≤ _*sin a
  linarith only [congrArg (· * (1-cos a)) e,
    mul_le_mul_of_nonneg_right b (sin_pos_of_pos_of_lt_pi k.1 k.2).le]

theorem acuteArea {p q r x : P}
    (u : d x p ≤ 1) (v : d x q ≤ 1) (w : d x r ≤ 1) (h : 0 < tri p q r)
    (ac : 0 ≤ cos (corner p q r)) :
    tri p q r ≤ sin (corner p q r) * (1+cos (corner p q r)) := by
  let a := corner p q r
  let c := cos a
  let m := len (q-p)*len (r-p)
  have cp : 0 ≤ c := ac
  have qf : m*c = dot (q-p) (r-p) := (coord p q r).2
  have bound :
      c*(norm2 (q-p)+norm2 (r-p))/2 + norm2 (q-r)/4 ≤ (1+c)^2 := by
    have k := mul_le_mul_of_nonneg_left u cp
    have t := mul_le_mul_of_nonneg_left (show c*d x p+d x q/2+d x r/2 ≤ c+1 by linarith)
      (show 0 ≤ c+1 by positivity)
    simp only [norm2,d,Prod.fst_sub,Prod.snd_sub] at t ⊢
    linarith only [t,sq_nonneg ((1+c)*x.1-c*p.1-(q.1+r.1)/2),
      sq_nonneg ((1+c)*x.2-c*p.2-(q.2+r.2)/2)]
  have D : norm2 (q-r) = norm2 (q-p)+norm2 (r-p)-2*dot (q-p) (r-p) := by
    simp only [norm2,dot,Prod.fst_sub,Prod.snd_sub]
    ring
  have m2 : 2*m ≤ norm2 (q-p)+norm2 (r-p) := by
    unfold m
    linarith only [lenSq (q-p),lenSq (r-p),sq_nonneg (len (q-p)-len (r-p))]
  have r' : m ≤ 2*(1+c) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+c by positivity)
    linarith only [bound,D,qf,m2,mul_le_mul_of_nonneg_left m2 cp]
  have k := posCorner h
  have e : m*sin a = 2*tri p q r := (coord p q r).1
  change tri p q r ≤ sin a * (1+c)
  linarith only [e,mul_le_mul_of_nonneg_right r' (sin_pos_of_pos_of_lt_pi k.1 k.2).le]

end
end DiskCover.TwentyTwo.Area13
