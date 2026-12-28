import DiskCovering.N22.Classification.Projection13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri
noncomputable section
set_option maxHeartbeats 1600000

def cross (u v : P) := u.1*v.2-u.2*v.1
def norm2 (u : P) := u.1^2+u.2^2
def half (u v : P) : P := ((v.1-u.1)/2,(v.2-u.2)/2)
def mid (u v : P) : P := ((v.1+u.1)/2,(v.2+u.2)/2)
def tri (u v w : P) := (cross u v+cross v w+cross w u)/2
def extra (u v p : P) := factor*cross p (half u v) - cross u v/2
def zoom (p : P) : P := (size*p.1,size*p.2)

theorem young (u v : P) (b : ℝ) (pos : 0 < b) :
    cross u v ≤ (1/(4*b))*norm2 u+b*norm2 v := by
  unfold cross norm2
  field_simp
  nlinarith only [sq_nonneg (u.1-2*b*v.2),sq_nonneg (u.2+2*b*v.1)]

theorem hinge (u v x : P) (l : d x u ≤ 1) (r : d x v ≤ 1) :
    norm2 (half u v)+norm2 (x-mid u v) ≤ 1 := by
  simp only [half,mid,norm2,Prod.fst_sub,Prod.snd_sub]
  unfold d at *
  linarith

theorem ordinary {u v w x : P}
    (a : d x u ≤ 1) (b : d x v ≤ 1) (c : d x w ≤ 1) :
    tri u v w ≤ 1.2991 := by
  let e := half u v
  have f : tri u v w = cross e (x-mid u v) + cross e (w-x) := by
    simp only [tri,cross,e,half,mid,Prod.fst_sub,Prod.snd_sub]
    ring
  have g : norm2 (w-x) ≤ 1 := by
    simp only [norm2,Prod.fst_sub,Prod.snd_sub]
    unfold d at c
    linarith
  have z : 0 ≤ norm2 e := by unfold norm2; positivity
  have h : norm2 e + norm2 (x-mid u v) ≤ 1 := hinge u v x a b
  have y0 := young e (x-mid u v) 0.86603 (by norm_num)
  have y1 := young e (w-x) 0.43302 (by norm_num)
  norm_num at y0 y1
  linarith only [f,g,z,h,y0,y1]

theorem border {u v p : P} (a : d (zoom p) u ≤ 1) (b : d (zoom p) v ≤ 1)
    (c : norm2 p = 1) :
    extra u v p ≤ 0.881 ∧ ∀ w x, d x u ≤ 1 → d x v ≤ 1 → d x w ≤ 1 →
      tri u v w + extra u v p ≤ 2.1716 := by
  let e := half u v
  let y := mid u v-zoom p
  have f : extra u v p = cross e y + cross e (-p)/2 := by
    simp only [extra,cross,e,y,half,mid,zoom,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,
      factor,size]
    ring
  have g : norm2 (-p) = 1 := by simpa [norm2] using c
  have z : 0 ≤ norm2 e := by unfold norm2; positivity
  have h : norm2 e + norm2 y ≤ 1 := by
    convert hinge u v (zoom p) a b using 2
    simp only [y,norm2,Prod.fst_sub,Prod.snd_sub]
    ring
  constructor
  · have y0 := young e y 0.67880 (by norm_num)
    have y1 := young e (-p) 0.40258 (by norm_num)
    norm_num at y0 y1
    linarith only [f,g,z,h,y0,y1]
  intro w x l r t
  have F : tri u v w = cross e (x-mid u v) + cross e (w-x) := by
    simp only [tri,cross,e,half,mid,Prod.fst_sub,Prod.snd_sub]
    ring
  have G : norm2 (w-x) ≤ 1 := by
    simp only [norm2,Prod.fst_sub,Prod.snd_sub]
    unfold d at t
    linarith
  have H : norm2 e + norm2 (x-mid u v) ≤ 1 := hinge u v x l r
  have y0 := young e y 0.77113 (by norm_num)
  have y1 := young e (x-mid u v) 0.77113 (by norm_num)
  have y2 := young e (-p) 0.41953 (by norm_num)
  have y3 := young e (w-x) 0.41953 (by norm_num)
  norm_num at y0 y1 y2 y3
  linarith only [f,g,z,h,F,G,H,y0,y1,y2,y3]

end
end DiskCover.TwentyTwo.Area13
