import DiskCovering.N22.Classification.Lap13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset Polar
noncomputable section
set_option maxHeartbeats 2500000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

def tags (g : Mesh 22) (x : Face 22) : Finset V := {x.1,x.2.1,x.2.2} ∩ outer g
def fans (g : Mesh 22) (v : V) := g.f.filter fun x => tags g x = {v}
def mixed (g : Mesh 22) := g.f.filter fun x => (tags g x).card = 1
def single (g : Mesh 22) (a : V) := (fans g a).card ≤ 1
instance (g : Mesh 22) (a : V) : Decidable (single g a) := by unfold single; infer_instance
def debt (g : Mesh 22) (a : V) : ℝ := if single g a then 0 else 1200000*U
def flow (g : Mesh 22) (z : Layout 22) (e : Pair 22) :=
  if e ∈ g.b then δ z e.1 e.2 - (debt g e.1+debt g e.2)
  else if e.1 ∈ outer g ∧ e.2 ∉ outer g ∧ single g e.1 ∨
    e.2 ∈ outer g ∧ e.1 ∉ outer g ∧ single g e.2 then δ z e.1 e.2 else 0

theorem negFlow (g : Mesh 22) (z : Layout 22) (i j : V)
    (h : (i,j) ∉ g.b) (k : (j,i) ∉ g.b) : flow g z (i,j) = -flow g z (j,i) := by
  simp only [flow,ite_eq_right h,ite_eq_right k]
  rw [anti z i j]
  split_ifs <;> grind

namespace Band
variable (A : Band g z s)
def price (a : V) := if single g a then 2136000*U-2*A.wid a else 0
def pay (x : Face 22) := ∑ a ∈ outer g, if tags g x = {a} then A.price a else 0

theorem rotate (a b c : V) : A.pay (a,b,c) = A.pay (b,c,a) := by
  have e : tags g (a,b,c) = tags g (b,c,a) := by
    ext i
    simp [tags]
    tauto
  simp only [pay,e]


theorem twoOuter {a b c : V} {p : P} (u : d p (z a) ≤ s) (v : d p (z b) ≤ s)
    (w : d p (z c) ≤ s) (i : has g a b) (j : has g b c) (k : has g c a)
    (x : a ∈ outer g) (y : b ∈ outer g) :
    flow g z (a,b)+flow g z (b,c)+flow g z (c,a) ≤ A.pay (a,b,c) := by
  have h := A.onlyRim x y i
  have t : c ∉ outer g := fun hc => A.noTwo h (A.onlyRim y hc j) (linked k).2
  have m : (b,c) ∉ g.b := fun f => t (A.outgoing f).2
  have n : (c,a) ∉ g.b := fun f => t (A.outgoing f).1
  have hh : A.pay (a,b,c) = 0 := by
    apply sum_eq_zero
    intro l _
    apply ite_eq_right
    intro e
    have a' : a ∈ tags g (a,b,c) := mem_inter.mpr ⟨by simp,x⟩
    have b' : b ∈ tags g (a,b,c) := mem_inter.mpr ⟨by simp,y⟩
    rw [e,mem_singleton] at a' b'
    rw [a',b'] at i
    exact (good A.disk).1 _ i
  have d := (oneStep (a:=a) (b:=b) (c:=c) A.lt (A.rim a x).1 (A.rim a x).2.1 u v w).1
  have r := abs_le.mp (sideShadow (a:=a) (b:=c) A.lt (A.rim a x).1
    (edge_distance A.wit (linked k).2))
  have q := abs_le.mp (sideShadow (a:=b) (b:=c) A.lt (A.rim b y).1
    (edge_distance A.wit (linked j).1))
  have g' := anti z a c
  rw [hh]
  by_cases e : single g a <;> by_cases f : single g b <;>
    simp [flow,h,m,n,debt,x,y,t,e,f] <;> linarith only [d,r,q,g']

theorem oneOuter {a b c : V} {p : P} (u : d p (z a) ≤ s) (v : d p (z b) ≤ s)
    (w : d p (z c) ≤ s) (x : a ∈ outer g) (y : b ∉ outer g) (t : c ∉ outer g) :
    flow g z (a,b)+flow g z (b,c)+flow g z (c,a) ≤ A.pay (a,b,c) := by
  have h : (a,b) ∉ g.b := fun f => y (A.outgoing f).2
  have m : (b,c) ∉ g.b := fun f => y (A.outgoing f).1
  have n : (c,a) ∉ g.b := fun f => t (A.outgoing f).1
  have eq : tags g (a,b,c) = {a} := by
    ext i
    simp [tags]
    grind
  have d := (oneStep (a:=a) (b:=b) (c:=c) A.lt (A.rim a x).1 (A.rim a x).2.1 u v w).2
  by_cases e : single g a <;> simp [flow,h,m,n,x,y,t,pay,eq,price,e]
  linarith

theorem localFlow (f : Face 22) (mf : f ∈ g.f) :
    flow g z (f.1,f.2.1)+flow g z (f.2.1,f.2.2)+flow g z (f.2.2,f.1) ≤ A.pay f := by
  obtain ⟨a,b,c⟩ := f
  obtain ⟨p,_,u,v,w⟩ := A.wit.2 _ mf
  have i : has g a b := ⟨_,mf,Or.inl rfl⟩
  have j : has g b c := ⟨_,mf,Or.inr (Or.inl rfl)⟩
  have k : has g c a := ⟨_,mf,Or.inr (Or.inr rfl)⟩
  change flow g z (a,b)+flow g z (b,c)+flow g z (c,a) ≤ A.pay (a,b,c)
  by_cases x : a ∈ outer g
  · by_cases y : b ∈ outer g
    · exact A.twoOuter u v w i j k x y
    by_cases t : c ∈ outer g
    · linarith only [A.twoOuter w u v k i j t x,A.rotate c a b]
    exact A.oneOuter u v w x y t
  by_cases y : b ∈ outer g
  · by_cases t : c ∈ outer g
    · linarith only [A.twoOuter v w u j k i y t,A.rotate a b c]
    linarith only [A.oneOuter v w u y t x,A.rotate a b c]
  by_cases t : c ∈ outer g
  · linarith only [A.oneOuter w u v t x y,A.rotate c a b]
  have h : (a,b) ∉ g.b := fun f => x (A.outgoing f).1
  have m : (b,c) ∉ g.b := fun f => y (A.outgoing f).1
  have n : (c,a) ∉ g.b := fun f => t (A.outgoing f).1
  have eq : tags g (a,b,c) = ∅ := by ext l; simp [tags]; grind
  simp [flow,h,m,n,x,y,t,pay,eq]

end Band
end
end DiskCover.TwentyTwo.Area13
