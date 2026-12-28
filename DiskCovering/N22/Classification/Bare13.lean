import DiskCovering.N22.Classification.Light13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}
def bare (u v p : P) := size*cross p (half u v) - cross u v/2

theorem bareExtras {u v p : P} (a : d (zoom p) u ≤ 1) (b : d (zoom p) v ≤ 1) :
    bare u v p + 0.49*norm2 (half u v) ≤ 0.80183 ∧
    bare u v p + norm2 (half u v) ≤ 1.208 := by
  let e := half u v
  let y := mid u v-zoom p
  have f : bare u v p = cross e y := by
    simp only [bare,cross,e,y,half,mid,zoom,Prod.fst_sub,Prod.snd_sub]
    ring
  have z : 0 ≤ norm2 e := by unfold norm2; positivity
  have h : norm2 e + norm2 y ≤ 1 := by
    convert hinge u v (zoom p) a b using 2
    simp only [y,norm2,Prod.fst_sub,Prod.snd_sub]
    ring
  have a := young e y 0.80183 (by norm_num)
  have b := young e y 1.208 (by norm_num)
  norm_num at a b
  constructor <;> linarith only [a,b,f,z,h]

namespace Band
variable (A : Band g z s)
def fee (e : Pair 22) := if e ∈ g.b then bare (vec z e.1) (vec z e.2) (A.turn e) else 0
def rawArea (x : Face 22) := area (z:=z) x +
  A.fee (x.1,x.2.1)+A.fee (x.2.1,x.2.2)+A.fee (x.2.2,x.1)

theorem rawLower : 43.069 < ∑ x ∈ g.f, A.rawArea x := by
  let F (e : Pair 22) := (factor-size)*cross (vec z e.1) (vec z e.2)/2 +
    factor*A.fee e - size*(A.charge e + 0.8725*side g e)
  have h := flux A.disk F (by
    intro a b p q
    simp only [F,charge,side,fee,ite_eq_right p,ite_eq_right q,cross]
    ring)
  have r : ∑ e ∈ g.b, F e = 0 := by
    apply sum_eq_zero
    intro e m
    simp only [F,fee,charge,side,ite_eq_left m,vec,bare,extra]
    ring
  have l (x : Face 22) : F (x.1,x.2.1)+F (x.2.1,x.2.2)+F (x.2.2,x.1) =
      factor*A.rawArea x-size*A.score x-size*0.8725*rimN g x := by
    simp only [F,rawArea,score,area,vec,tri,rimN]
    ring
  rw [r,sum_congr rfl (fun x _ => l x),sum_sub_distrib,sum_sub_distrib,← mul_sum,
    ← mul_sum,← mul_sum,A.rimNSum] at h
  unfold size factor at h
  linarith only [h,A.lowerTotal]

theorem rimLocal {a b c : V} (h : Valid g z a b c) (u : a ∈ outer g) (v : b ∈ outer g) :
    A.rawArea (a,b,c)+0.35*(ang z c a b-π/3) ≤ 1.7347 ∧
    A.rawArea (a,b,c)+0.65*(ang z c a b-π/3) ≤ 1.749 := by
  have i := A.onlyRim u v h.one
  have n : c ∉ outer g := fun t => A.noTwo i (A.onlyRim v t h.two) (FixedRim.linked h.three).2
  have j : (b,c) ∉ g.b := fun f => n (A.outgoing f).2
  have k : (c,a) ∉ g.b := fun f => n (A.outgoing f).1
  obtain ⟨x,p,q,r⟩ := h.point
  have L := A.contact i
  have m := bareExtras L.1 L.2
  have H := weighted r p q h.rot.rot.pos m.1 (m:=0.35) (B:=1.7347)
    (by unfold vec; linarith only [m.2,pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) bare35
  have K := weighted r p q h.rot.rot.pos m.1 (m:=0.65) (B:=1.749)
    (by unfold vec; linarith only [m.2,pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) bare65
  rw [triRot] at H K
  simp only [rawArea,area,fee,ite_eq_left i,ite_eq_right j,ite_eq_right k,add_zero,ang]
  exact ⟨H,K⟩

theorem Valid.plain {a b c : V} (h : Valid g z a b c) {m B : ℝ}
    (lo : 1+m*π/6 ≤ B) (hi : m ≤ 0.75)
    (e : ∀ {x : ℝ}, 0 ≤ x → x ≤ π/2 → sin x*(1+cos x)-0*sin x^2+0+m*(x-π/3) ≤ B) :
    tri (vec z a) (vec z b) (vec z c)+m*(ang z a b c-π/3) ≤ B := by
  obtain ⟨x,p,q,r⟩ := h.point
  have f : norm2 (half (vec z b) (vec z c)) ≤ 1 := by
    have z' : 0 ≤ norm2 (x-mid (vec z b) (vec z c)) := by unfold norm2; positivity
    linarith only [hinge _ _ _ q r,z']
  have k := weighted p q r h.pos (e:=0) (k:=0) (w:=0) (m:=m) (B:=B)
    (by simp) (by linarith only [f,lo]) (by norm_num) (by norm_num) hi e
  rwa [add_zero] at k

end Band
end
end DiskCover.TwentyTwo.Area13
