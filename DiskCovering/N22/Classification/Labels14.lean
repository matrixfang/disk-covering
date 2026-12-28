import DiskCovering.N22.Classification.Exhaust14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

open Plantri.FixedRim
def v (j : ℕ) := A.u ((T.idx 0+j)%14)
def label (j : Label) : Label :=
  if j.val<14 then T.v j.val
  else if h : j.val<21 then T.q (⟨j.val-14,by omega⟩+1) else A.c

theorem owner (i) : T.v i ∈ A.D.B := A.onRim _ (Nat.mod_lt _ (by decide))
theorem vInj (i j : ℕ) (hi : i < 14) (hj : j < 14) (e : T.v i=T.v j) : i=j := by
  have k := A.inj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) e
  omega

theorem labelInj : Function.Injective T.label := by
  intro i j e
  unfold label at e
  apply Fin.ext
  split_ifs at e with a b c d h t
  · exact T.vInj _ _ a b e
  · exact (T.qout _ (e ▸ T.owner _)).elim
  · exact (A.inside (e ▸ T.owner _)).elim
  · exact (T.qout _ (e.symm ▸ T.owner _)).elim
  · have l := congrArg Fin.val (add_right_cancel (T.iq e))
    simp only at l
    omega
  · exact (T.qc _ e).elim
  · exact (A.inside (e.symm ▸ T.owner _)).elim
  · exact (T.qc _ e.symm).elim
  omega

def perm : Equiv.Perm Label := Equiv.ofBijective T.label
  ⟨T.labelInj,Finite.surjective_of_injective T.labelInj⟩
def seq (j : ℕ) : Label := ⟨j%22, Nat.mod_lt _ (by decide)⟩
theorem assignment (j) (m : j < 14) : T.perm (seq j)=T.v j := by
  change T.label (seq j)=_
  simp [label,seq,Nat.mod_eq_of_lt (show j < 22 by omega),m]

theorem outgoing (j) : (T.v j,T.v (j+1)) ∈ g.b := by
  have m := Nat.mod_lt (T.idx 0+j) (show 0 < 14 by decide)
  refine (A.edges _).mpr ⟨_,m,Prod.ext rfl ?_⟩
  change A.u ((T.idx 0+(j+1))%14)=_
  rw [← Nat.add_assoc,← Nat.mod_add_mod]
  by_cases k : (T.idx 0+j)%14+1=14
  · rw [k,Nat.mod_self,A.wrap]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem evenOwner (i) : T.v (2*i.val)=T.o i := by
  rw [← T.atIdx,T.index i];rfl

theorem fromEven (i : I) : cyclic g (T.v (2*i.val)) (T.v (2*i.val+1)) (T.q (i+1)) := by
  have h := T.outgoing (2*i.val)
  rw [T.evenOwner] at h ⊢
  exact T.rimOut _ _ h

theorem fromOdd (i : I) : cyclic g (T.v (2*i.val+1)) (T.v ((2*i.val+2)%14)) (T.q (i+1)) := by
  have h := T.outgoing (2*i.val+1)
  have k : (2*i.val+2)%14=2*(i+1:I).val := by rw [Fin.val_add,Fin.val_one];omega
  have p : T.v (2*i.val+1+1)=T.o (i+1) := by
    rw [← T.evenOwner,← k]
    unfold v
    rw [Nat.add_mod_mod]
  rw [p] at h
  rw [k,T.evenOwner]
  exact T.rimIn _ _ h

-- Rotate the assigned arcs, retaining their endpoints even for zero angular width.
theorem moveArcs : ∃ θ, Arcs (z ∘ T.perm) s 14 seq θ ∧ θ 14=θ 0+2*π := by
  let a := T.idx 0
  have ha : a < 14 := T.small _
  let t i := if a+i < 14 then A.θ (a+i) else A.θ (a+i-14)+2*π
  refine ⟨t,?_,by simp [t,ha]⟩
  intro i hi
  have r := A.arcs _ (Nat.mod_lt (a+i) (by decide : 0<14))
  simp only [Function.comp_apply,T.assignment i hi]
  have md : (a+i)%14 = if a+i < 14 then a+i else a+i-14 := by split <;> omega
  change t i ≤ t (i+1) ∧ ∀ x ∈ Set.Icc (t i) (t (i+1)), d (Plantri.pt x) (z (A.u ((a+i)%14))) ≤ s
  unfold t
  rw [md,← Nat.add_assoc]
  rw [md] at r
  by_cases p : a+i < 14
  · simp only [ite_eq_left p] at r ⊢
    split
    · exact r
    have e : a+i+1=14 := by omega
    rw [e,A.lap] at r
    rw [e,Nat.sub_self]
    exact r
  simp only [ite_eq_right p,ite_eq_right (show ¬a+i+1<14 by omega),
    show a+i+1-14=a+i-14+1 by omega] at r ⊢
  refine ⟨by linarith [r.1],?_⟩
  rintro x ⟨lo,up⟩
  have q := r.2 (x-2*π) ⟨by linarith,by linarith⟩
  rw [← Plantri.wrap (x-2*π),sub_add_cancel] at q
  exact q
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
