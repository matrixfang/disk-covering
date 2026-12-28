import DiskCovering.N22.Classification.Multiplicity13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset Polar
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

def outward (g : Mesh 22) (z : Layout 22) (e : Pair 22) :=
  if e.1 ∈ outer g ∨ e.2 ∈ outer g then δ z e.1 e.2 else 0
def step (g : Mesh 22) (z : Layout 22) (x : Face 22) :=
  outward g z (x.1,x.2.1)+outward g z (x.2.1,x.2.2)+outward g z (x.2.2,x.1)
def middle (g : Mesh 22) (b c : V) := ∃ x ∈ mixed g, sideOf (b,c) x

namespace Band
variable (A : Band g z s)
theorem lossFace (f : Face 22) (m : f ∈ g.f) :
    0 ≤ A.expense f - step g z f ∧
    ∀ b c, b ∉ outer g → c ∉ outer g → f ∈ mixed g → sideOf (b,c) f →
      1320000*U + δ z b c ≤ A.expense f - step g z f := by
  obtain ⟨a,b,c⟩ := f
  obtain ⟨x,_,l,r,t⟩ := A.wit.2 _ m
  change d x (z a) ≤ s at l
  change d x (z b) ≤ s at r
  change d x (z c) ≤ s at t
  have sub (f : Face 22) (h : tags g f ≠ ∅) (ord : (tags g f).card ≠ 1) :
      A.expense f = 0 := by
    apply sum_eq_zero
    intro i _
    exact ite_eq_right (fun e => ord (by rw [e];simp))
  have all (p q r : V) (h : d x (z p) ≤ s) (i : d x (z q) ≤ s) (j : d x (z r) ≤ s)
      (u : p ∈ outer g) := oneStep (a:=p) (b:=q) (c:=r) A.lt
        (A.rim p u).1 (A.rim p u).2.1 h i j
  have ne := (good A.disk).1
  have ab : a ≠ b := by rintro rfl; exact ne _ ⟨_,m,Or.inl rfl⟩
  have bc : b ≠ c := by rintro rfl; exact ne _ ⟨_,m,Or.inr (Or.inl rfl)⟩
  have ca : c ≠ a := by rintro rfl; exact ne _ ⟨_,m,Or.inr (Or.inr rfl)⟩
  by_cases u : a ∈ outer g <;> by_cases v : b ∈ outer g <;> by_cases w : c ∈ outer g
  · exact (A.noTwo (A.onlyRim u v ⟨_,m,Or.inl rfl⟩)
      (A.onlyRim v w ⟨_,m,Or.inr (Or.inl rfl)⟩)
      (linked (show has g c a from ⟨_,m,Or.inr (Or.inr rfl)⟩)).2).elim
  · have e : tags g (a,b,c) = {a,b} := by ext; simp [tags]; grind
    have p := (all a b c l r t u).1
    simp [step,outward,u,v,w,p,mixed,e,ab,sub _ (by rw [e];simp) (by simp [e,ab])]
  · have e : tags g (a,b,c) = {c,a} := by ext; simp [tags]; grind
    have p := (all a b c l r t u).1
    simp [step,outward,u,v,w,p,mixed,e,ca,sub _ (by rw [e];simp) (by simp [e,ca])]
  · have e : tags g (a,b,c) = {a} := by ext; simp [tags]; grind
    have p := all a b c l r t u
    simp [expense,e,u,v,w,step,outward,tariff,mixed,sideOf]
    constructor
    · linarith only [p]
    intro i j h k _ o
    obtain ⟨rfl,rfl⟩ : i=b ∧ j=c := by grind
    linarith only [p,(A.rim a u).2.2]
  · have e : tags g (a,b,c) = {b,c} := by ext; simp [tags]; grind
    have p : δ z a b+δ z b c+δ z c a = 0 := by linarith only [(all b c a r t l v).1]
    simp [step,outward,u,v,w,p,mixed,e,bc,sub _ (by rw [e];simp) (by simp [e,bc])]
  · have e : tags g (a,b,c) = {b} := by ext; simp [tags]; grind
    have p := all b c a r t l v
    simp [expense,e,u,v,w,step,outward,tariff,mixed,sideOf]
    constructor
    · linarith only [p]
    intro i j h k _ o
    obtain ⟨rfl,rfl⟩ : i=c ∧ j=a := by grind
    linarith only [p,(A.rim b v).2.2]
  · have e : tags g (a,b,c) = {c} := by ext; simp [tags]; grind
    have p := all c a b t l r w
    simp [expense,e,u,v,w,step,outward,tariff,mixed,sideOf]
    constructor
    · linarith only [p]
    intro i j h k _ o
    obtain ⟨rfl,rfl⟩ : i=a ∧ j=b := by grind
    linarith only [p,(A.rim c w).2.2]
  have e : tags g (a,b,c) = ∅ := by ext; simp [tags]; grind
  simp [expense,e,u,v,w,step,outward,mixed]

include A in
theorem noReverse {b c : V} (hb : b ∉ outer g) (hc : c ∉ outer g)
    (u : middle g b c) (v : middle g c b) : False := by
  obtain ⟨x,m,p⟩ := u
  obtain ⟨y,n,q⟩ := v
  have h := (mem_filter.mp m).1
  have k := (mem_filter.mp n).1
  have ne : x ≠ y := by
    rintro rfl
    obtain ⟨i,j,l⟩ := x
    have r := A.valid h
    have a := (good A.disk).1
    have ij : i ≠ j := fun e => a _ (show has g i i from e.symm ▸ r.one)
    have jl : j ≠ l := fun e => a _ (show has g j j from e.symm ▸ r.two)
    have li : l ≠ i := fun e => a _ (show has g l l from e.symm ▸ r.three)
    simp only [sideOf,Prod.mk.injEq] at p q
    grind
  have eq := flux A.disk (outward g z) (by
    intro i j _ _
    unfold outward
    simp only
    rw [anti z i j]
    split_ifs <;> grind)
  have E : ∑ f ∈ g.f, step g z f = 2*π := by
    refine eq.trans (Eq.trans ?_ A.oneLap)
    apply sum_congr rfl
    rintro ⟨a,b⟩ e
    exact ite_eq_left (Or.inl (A.outgoing e).1)
  have H : ({x,y} : Finset _) ⊆ g.f := insert_subset h (singleton_subset_iff.mpr k)
  have R := sum_le_sum_of_subset_of_nonneg H
    (f:=fun f => A.expense f - step g z f) (fun f l _ => (A.lossFace f l).1)
  rw [sum_insert (by simpa using ne : x ∉ ({y} : Finset _)),sum_singleton] at R
  have e : ∑ f ∈ g.f, (A.expense f - step g z f) ≤ 1776000*U := by
    rw [sum_sub_distrib,E]
    linarith only [A.sumExpense,Polar.cycle]
  linarith only [R,e,(A.lossFace x h).2 b c hb hc m p,
    (A.lossFace y k).2 c b hc hb n q,anti z b c,up]
end Band
end
end DiskCover.TwentyTwo.Area13
