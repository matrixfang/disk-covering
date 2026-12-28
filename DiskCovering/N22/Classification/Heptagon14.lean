import DiskCovering.N22.Classification.Seven14
import DiskCovering.N22.Classification.Chord14

namespace DiskCover.TwentyTwo.Annulus.Band
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)
abbrev I := Fin 7
structure Ring where
  q : I → Label
  o : I → Label
  qin : ∀ i, q i ∈ A.belt
  iq : Function.Injective q
  io : Function.Injective o
  face : ∀ i, A.Support (q i) (q (i+1)) (o i)
  lap : ∑ i, A.jump (q i) (q (i+1)) = 2*π

theorem ringExists : Nonempty A.Ring := by
  obtain ⟨n,x,o,L⟩ := A.existsLap
  obtain ⟨rfl',inj⟩ := L.distinct
  subst n
  have succ (i : I) : x (i+1 : I).val = x (i.val+1) := by
    rw [Fin.val_add]
    change x ((i.val+1)%7) = _
    by_cases u : i.val+1=7
    · rw [u]; exact L.wrap.symm
    rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun i => x i.val,fun i => o i.val,fun i => L.simple.1 i i.isLt,
    fun i j p => Fin.ext (L.simple.2 i i.isLt j j.isLt p),
    fun i j p => Fin.ext (inj (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) p),?_,?_⟩
  · intro i;rw [succ];exact L.faces i i.isLt
  simp only [succ]
  rw [Fin.sum_univ_eq_sum_range (fun i => A.jump (x i) (x (i+1))) 7]
  exact L.once

variable {A}
theorem Support.offers {i j o} (h : A.Support i j o) :
    Offer (A.D.r i) (A.jump i j) (loss A.D o) ∧ Offer (A.D.r j) (A.jump i j) (loss A.D o) := by
  obtain ⟨t,x,u,_,_,b,c⟩ := A.tightFace h.face h.out
  have lo := outer A.D o h.out
  have co (a) (hit : Polar.Hit t (A.D.r a) (x-A.D.φ a)) :
      0 < cos (A.D.φ a-x) ∧ |Winding.turn (A.D.φ a-x)| ≤ π ∧
      Polar.Hit t (A.D.r a) |Winding.turn (A.D.φ a-x)| := by
    rw [← neg_sub] at hit
    obtain ⟨_,_,l,r⟩ := Winding.spec (A.D.φ a-x)
    exact ⟨fromHit (by linarith) (A.D.pos _) hit,abs_le.mpr ⟨l,r.le⟩,absTurn hit⟩
  obtain ⟨d₁,x₁,r₁⟩ := co i c
  obtain ⟨d₂,x₂,r₂⟩ := co j b
  have e : A.jump i j ≤ |Winding.turn (A.D.φ i-x)|+|Winding.turn (A.D.φ j-x)| := by
    unfold jump
    rw [Winding.local_delta d₁ d₂]
    linarith only [le_abs_self (Winding.turn (A.D.φ j-x)),neg_le_abs (Winding.turn (A.D.φ i-x))]
  have k := And.intro (Center.pos A.D o h.out) h.bound.2.2
  exact ⟨⟨k,_,_,_,_,_,_,A.D.rim o h.out,lo,(A.D.cap o h.out).2,rfl,u,A.D.pos j,x₁,x₂,r₁,r₂,e⟩,
    ⟨k,_,_,_,_,_,_,A.D.rim o h.out,lo,(A.D.cap o h.out).2,rfl,u,A.D.pos i,x₂,x₁,r₂,r₁,
      by rw [add_comm];exact e⟩⟩

namespace Ring
variable (T : A.Ring)
def turnBy (i : I) : A.Ring where
  q j := T.q (i+j)
  o j := T.o (i+j)
  qin j := T.qin _
  iq _ _ h := add_left_cancel (T.iq h)
  io _ _ h := add_left_cancel (T.io h)
  face j := by rw [← add_assoc];exact T.face _
  lap := by
    simp only [← add_assoc]
    exact (Equiv.sum_comp (Equiv.addLeft i) (fun t => A.jump (T.q t) (T.q (t+1)))).trans T.lap

def gap (i : I) := A.jump (T.q i) (T.q (i+1))
def bill (i : I) := loss A.D (T.o i)
theorem budget : ∑ i, T.bill i ≤ 705140*U := by
  have h : univ.image T.o ⊆ A.D.B := by
    intro j m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (T.face i).out
  have p := sum_le_sum_of_subset_of_nonneg h (f:=loss A.D) (fun i m _ => Center.pos A.D i m)
  rw [sum_image (Set.injOn_of_injective T.io)] at p
  have v : ∑ i ∈ A.D.B, loss A.D i = 705140*U := by
    unfold loss M
    rw [sum_sub_distrib,sum_const,A.D.total,A.card,nsmul_eq_mul]
    push_cast
    linarith only [Polar.cycle]
  exact p.trans v.le

theorem verts : univ.image T.q = A.belt := by
  apply eq_of_subset_of_card_le
  · intro j m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact T.qin i
  rw [card_image_of_injOn (Set.injOn_of_injective T.iq),A.seven,card_univ,Fintype.card_fin]

theorem high (i) : 1.06 ≤ A.D.r (T.q i) := (A.far _ (mem_erase.mp (T.qin i)).1).le
theorem cap (i) : T.gap i ≤ 1716000*U := (abs_le.mp (T.face i).bound.2.1).2
theorem paid (i) : 3*T.gap i ≤ 3970000*U+5*T.bill i := (T.face i).bound.2.2

theorem sevenSum (f : I → ℝ) : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  norm_num [I,Fin.sum_univ_succ]
  ring

theorem totalGap : T.gap 0+T.gap 1+T.gap 2+T.gap 3+T.gap 4+T.gap 5+T.gap 6 = 2*π :=
  (sevenSum T.gap).symm.trans T.lap
theorem totalBill : T.bill 0+T.bill 1+T.bill 2+T.bill 3+T.bill 4+T.bill 5+T.bill 6 ≤ 705140*U :=
  (sevenSum T.bill).symm.le.trans T.budget
end Ring
end
end DiskCover.TwentyTwo.Annulus.Band
