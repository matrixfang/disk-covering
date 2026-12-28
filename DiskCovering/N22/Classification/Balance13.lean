import DiskCovering.N22.Classification.Weighted13
import DiskCovering.N22.Classification.Stars13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

def inner (g : Mesh 22) := (outer g)ᶜ
def angles (g : Mesh 22) (z : Layout 22) (x : Face 22) := ∑ i ∈ inner g, atV z i x
def side (g : Mesh 22) (e : Pair 22) := if e ∈ g.b then (1:ℝ) else 0
def mark (g : Mesh 22) (x : Face 22) := if (tags g x).card = 1 then (1:ℝ) else 0

theorem atCorner (g : Mesh 22) (z : Layout 22) (a b c : V) :
    ∑ i ∈ inner g, term z i a b c = if a ∈ outer g then 0 else ang z a b c := by
  by_cases h : a ∈ outer g <;> simp [inner,term,h]
theorem angleSplit (g : Mesh 22) (z : Layout 22) (a b c : V) :
    angles g z (a,b,c) = (if a ∈ outer g then 0 else ang z a b c) +
      (if b ∈ outer g then 0 else ang z b c a) + (if c ∈ outer g then 0 else ang z c a b) := by
  simp only [angles,atV,sum_add_distrib,atCorner]

namespace Band
variable (A : Band g z s)
include A in
theorem innerBudget : 18*π ≤ ∑ x ∈ g.f, angles g z x := by
  have c : (inner g).card = 9 := by
    rw [inner,card_compl,A.outerEq,card_image_of_injOn A.injOn,card_range]
    rfl
  have h (i) (m : i ∈ inner g) : 2*π ≤ ∑ x ∈ g.f, atV z i x := by
    obtain ⟨k,u,v⟩ := A.innerIndex i (mem_compl.mp m)
    have l : (1:ℝ) ≤ k := by exact_mod_cast u
    rw [v]
    exact le_mul_of_one_le_left (by positivity) l
  unfold angles
  rw [sum_comm]
  have p := sum_le_sum h
  rw [sum_const,c] at p
  norm_num at p
  linarith

def balance (a b c : V) := A.score (a,b,c)+0.45*angles g z (a,b,c)+
    0.30*π*(side g (a,b)+side g (b,c)+side g (c,a)) -
    (0.038-0.15*π)*mark g (a,b,c)

theorem rot (a b c : V) : A.balance a b c = A.balance b c a := by
  have e : tags g (a,b,c) = tags g (b,c,a) := by
    ext i
    simp [tags]
    tauto
  simp only [balance,angleSplit,score,area,tri,mark,e]
  ring

structure Valid (g : Mesh 22) (z : Layout 22) (a b c : V) : Prop where
  one : has g a b
  two : has g b c
  three : has g c a
  point : ∃ x, d x (vec z a) ≤ 1 ∧ d x (vec z b) ≤ 1 ∧ d x (vec z c) ≤ 1
  pos : 0.7972 < tri (vec z a) (vec z b) (vec z c)

theorem Valid.rot {a b c : V} (v : Valid g z a b c) : Valid g z b c a := by
  obtain ⟨x,p,q,r⟩ := v.point
  exact ⟨v.two,v.three,v.one,⟨x,q,r,p⟩,by rw [← triRot];exact v.pos⟩

include A in
theorem valid {a b c : V} (m : (a,b,c) ∈ g.f) : Valid g z a b c := by
  obtain ⟨x,_,p,q,r⟩ := A.wit.2 _ m
  exact ⟨⟨_,m,Or.inl rfl⟩,⟨_,m,Or.inr (Or.inl rfl)⟩,⟨_,m,Or.inr (Or.inr rfl)⟩,
    ⟨zoom x,A.scaled p,A.scaled q,A.scaled r⟩,A.positive (a,b,c) m⟩

theorem borderBound {a b c : V} (h : Valid g z a b c) (u : a ∈ outer g) (v : b ∈ outer g) :
    A.balance a b c ≤ 1.2991+0.45*π := by
  have i := A.onlyRim u v h.one
  have n : c ∉ outer g := fun t => A.noTwo i (A.onlyRim v t h.two) (linked h.three).2
  have j : (b,c) ∉ g.b := fun f => n (A.outgoing f).2
  have k : (c,a) ∉ g.b := fun f => n (A.outgoing f).1
  have e : mark g (a,b,c) = 0 := by
    unfold mark
    apply ite_eq_right
    intro l
    obtain ⟨t,r⟩ := card_eq_one.mp l
    have x : a ∈ tags g (a,b,c) := mem_inter.mpr ⟨by simp,u⟩
    have y : b ∈ tags g (a,b,c) := mem_inter.mpr ⟨by simp,v⟩
    rw [r,mem_singleton] at x y
    exact (good A.disk).1 _ (show has g b b by rw [← x.trans y.symm]; exact
      (show has g a a by have m := h.one; rwa [← x.trans y.symm] at m))
  obtain ⟨x,p,q,r⟩ := h.point
  obtain ⟨l,t⟩ := A.contact i
  have m := extras l t (by simp [norm2,turn,Plantri.pt,cos_sq_add_sin_sq])
  have bnd := weighted r p q h.rot.rot.pos m.2.2.1 (m:=0.45) (B:=2.1694)
    (by unfold vec; linarith only [m.1,pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) base45
  rw [triRot] at bnd
  unfold vec at bnd
  simp only [balance,angleSplit,e,score,area,ang,vec,charge,side,ite_eq_left i,ite_eq_right j,
    ite_eq_right k,ite_eq_left u,ite_eq_left v,ite_eq_right n]
  linarith only [bnd]

theorem mixedBound {a b c : V} (h : Valid g z a b c) (u : a ∈ outer g)
    (v : b ∉ outer g) (n : c ∉ outer g) : A.balance a b c ≤ 1.2991+0.45*π := by
  have i : (a,b) ∉ g.b := fun f => v (A.outgoing f).2
  have j : (b,c) ∉ g.b := fun f => n (A.outgoing f).2
  have k : (c,a) ∉ g.b := fun f => n (A.outgoing f).1
  have e : tags g (a,b,c) = {a} := by ext i; simp [tags]; grind
  obtain ⟨x,p,q,r⟩ := h.point
  have f : norm2 (half (vec z b) (vec z c)) ≤ 1 := by
    have z' : 0 ≤ norm2 (x-mid (vec z b) (vec z c)) := by unfold norm2; positivity
    linarith only [hinge _ _ _ q r,z']
  have bnd := weighted p q r h.pos (e:=0) (k:=0) (w:=0) (m:=-0.45) (B:=1.3371)
    (by simp) (by linarith only [f,pi_pos]) (by norm_num) (by norm_num) (by norm_num) mix45
  have s := sumCorner (lt_trans (by norm_num : (0:ℝ)<0.7972) h.pos)
  unfold vec at bnd s
  simp only [balance,angleSplit,mark,e,card_singleton,ite_true,score,area,ang,vec,charge,
    side,ite_eq_right i,ite_eq_right j,ite_eq_right k,ite_eq_left u,ite_eq_right v,ite_eq_right n]
  linarith only [bnd,s]
end Band
end
end DiskCover.TwentyTwo.Area13
