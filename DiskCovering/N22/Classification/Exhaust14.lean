import DiskCovering.N22.Classification.Arms14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

open Plantri.FixedRim
def Rot (x y : Face 22) :=
  x=y ∨ x=(y.2.1,y.2.2,y.1) ∨ x=(y.2.2,y.1,y.2.1)

theorem align {a b c : Face 22} (x : Rot c a) (y : Rot c b) :
    Rot a b := by
  rcases x with rfl|rfl|rfl <;> simp only [Rot,Prod.mk.injEq] at y ⊢ <;> grind

theorem full : ∀ x ∈ g.f, ∃ k, Rot x (T.tile k) := by
  have e (k) : ∃ x ∈ g.f, Rot x (T.tile k) := by
    rcases (T.tileSpec k).1 with m|m|m
    · exact ⟨_,m,.inl rfl⟩
    · exact ⟨_,m,.inr (.inl rfl)⟩
    exact ⟨_,m,.inr (.inr rfl)⟩
  choose f m h using e
  have inj : Function.Injective f := by
    intro i j u
    have r := h i
    rw [u] at r
    rcases align r (h j) with k|k|k
    · exact T.tileInj k
    · have a := (T.tileSpec i).2.1
      rw [k] at a
      exact ((T.tileSpec j).2.2.1 a).elim
    have a := (T.tileSpec i).2.1
    rw [k] at a
    exact ((T.tileSpec j).2.2.2 a).elim
  have card : g.f.card ≤ (univ : Finset Key).card := by
    have v := face_budget A.disk
    have b := card_le_univ g.v
    have l := A.card
    rw [A.eq,(TwentyOne.rimOwners A.wit).2] at l
    rw [Fintype.card_fin] at b
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
    omega
  intro x a
  obtain ⟨i,_,rfl⟩ := surj_on_of_inj_on_of_card_le (fun i _ => f i) (fun i _ => m i)
    (fun _ _ _ _ p => inj p) card _ a
  exact ⟨i,h i⟩

theorem allSides {a b} (u : has g a b) : ∃ k, sideOf (a,b) (T.tile k) := by
  obtain ⟨x,m,h⟩ := u
  obtain ⟨k,t⟩ := T.full _ m
  refine ⟨k,?_⟩
  rcases t with rfl|rfl|rfl <;> simp only [sideOf] at h ⊢ <;> tauto

theorem rimOut (i) (x) (m : (T.o i,x) ∈ g.b) : cyclic g (T.o i) x (T.q (i+1)) := by
  obtain ⟨⟨k,j⟩,h⟩ := T.allSides ((good A.disk).2 _ _ m).1
  have n (a b) := T.qo a b
  have p (a) := (T.freeX a).2
  have q (a) := (T.freeY a).2
  have l := T.oc
  have f (a) : x ≠ T.q a := fun e => T.qout a (e ▸ (owners A m).2)
  suffices i=j ∧ x=T.X j by rw [this.1,this.2];exact T.exitFace _
  have o : ∀ i j, T.o i=T.o j → i=j := fun i j => @T.io i j
  fin_cases k <;> simp [sideOf,tile] at h <;> grind

theorem rimIn (i) (x) (m : (x,T.o i) ∈ g.b) : cyclic g x (T.o i) (T.q i) := by
  obtain ⟨⟨k,j⟩,h⟩ := T.allSides ((good A.disk).2 _ _ m).1
  have n (a b) := T.qo a b
  have p (a) := (T.freeX a).2
  have q (a) := (T.freeY a).2
  have l := T.oc
  have f (a) : x ≠ T.q a := fun e => T.qout a (e ▸ (owners A m).1)
  suffices i=j ∧ x=T.Y j by rw [this.1,this.2];exact rot (rot (T.enterFace _))
  have o : ∀ i j, T.o i=T.o j → i=j := fun i j => @T.io i j
  fin_cases k <;> simp [sideOf,tile] at h <;> grind
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
