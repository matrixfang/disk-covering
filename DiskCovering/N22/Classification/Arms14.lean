import DiskCovering.N22.Classification.Fan14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

open Plantri.FixedRim
variable {x y : Label}

theorem specialEdge {i j k} (h : cyclic g (T.o i) (T.q j) (T.q k)) :
    k=i ∧ j=i+1 := by
  rcases T.consecutive (rot h) with a|a
  · subst k
    exact (T.oc i (sameTip A.disk (rot h) (rot (T.fan j)))).elim
  subst j
  have v := T.io (sameTip A.disk (rot h) (rot (T.face k).face))
  exact ⟨v.symm,by rw [v]⟩

def free (x : Label) := x ∈ A.D.B ∧ ∀ i, x ≠ T.o i

theorem freeOf {i} (e : has g (T.o i) x ∨ has g x (T.o i)) (k : ∀ j, T.q j ≠ x) :
    T.free x := by
  have d : edge g (T.o i) x ∧ T.o i ≠ x := by
    rcases e with h|h
    · exact ⟨(linked h).1,by intro p;rw [p] at h;exact (good A.disk).1 _ h⟩
    exact ⟨(linked h).2,by intro p;rw [p] at h;exact (good A.disk).1 _ h⟩
  constructor
  · by_contra n
    have v : x ≠ A.c := by
      intro p
      obtain ⟨f,h,u,v⟩ := d.1
      exact A.alone _ (T.face i).out ⟨f,h,p ▸ v,u⟩
    obtain ⟨j,q⟩ := T.inner n v
    exact k j q
  intro j t
  subst x
  exact T.noOuter i j (by intro m;exact d.2 (by rw [m])) d.1

theorem after (i) : ∃ x, T.free x ∧ cyclic g (T.o i) x (T.q (i+1)) := by
  obtain ⟨x,h⟩ := back A (T.face i).face (.inr (T.qout _))
  refine ⟨x,T.freeOf (.inl (side (rot h))) ?_,rot h⟩
  rintro j rfl
  exact nextNe i (T.specialEdge (rot h)).1.symm

theorem before (i) : ∃ y, T.free y ∧ cyclic g (T.o i) (T.q i) y := by
  obtain ⟨y,h⟩ := back A (rot (rot (T.face i).face)) (.inl (T.qout _))
  refine ⟨y,T.freeOf (.inr (side (rot (rot h)))) ?_,h⟩
  rintro j rfl
  exact nextNe i (T.specialEdge h).2

def X (i) := (T.after i).choose
def Y (i) := (T.before i).choose
theorem freeX (i) : T.free (T.X i) := (T.after i).choose_spec.1
theorem freeY (i) : T.free (T.Y i) := (T.before i).choose_spec.1
theorem exitFace (i) : cyclic g (T.o i) (T.X i) (T.q (i+1)) := (T.after i).choose_spec.2
theorem enterFace (i) : cyclic g (T.o i) (T.q i) (T.Y i) := (T.before i).choose_spec.2

abbrev Key := Fin 4 × I
def tile (k : Key) : Face 22 :=
  match k.1 with
  | 0 => (A.c,T.q k.2,T.q (k.2+1))
  | 1 => (T.o k.2,T.q (k.2+1),T.q k.2)
  | 2 => (T.o k.2,T.X k.2,T.q (k.2+1))
  | _ => (T.o k.2,T.q k.2,T.Y k.2)
def mark (x : Label) := x=A.c ∨ ∃ i, x=T.o i
theorem unQ (i) : ¬T.mark (T.q i) := by
  rintro (e|⟨j,e⟩)
  · exact T.qc i e
  exact T.qo i j e
theorem unFree (e : T.free x) : ¬T.mark x := by
  rintro (v|⟨j,v⟩)
  · exact A.inside (v ▸ e.1)
  exact e.2 j v

theorem tileSpec (k) :
    let f := T.tile k
    cyclic g f.1 f.2.1 f.2.2 ∧ T.mark f.1 ∧ ¬T.mark f.2.1 ∧ ¬T.mark f.2.2 := by
  obtain ⟨j,i⟩ := k
  fin_cases j
  · exact ⟨T.fan i,.inl rfl,T.unQ _,T.unQ _⟩
  · exact ⟨(T.face i).face,.inr ⟨i,rfl⟩,T.unQ _,T.unQ _⟩
  · exact ⟨T.exitFace i,.inr ⟨i,rfl⟩,T.unFree (T.freeX i),T.unQ _⟩
  exact ⟨T.enterFace i,.inr ⟨i,rfl⟩,T.unQ _,T.unFree (T.freeY i)⟩

theorem tileInj : Function.Injective T.tile := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have n (i j) : T.q i ≠ T.X j := fun v => T.qout i (v.symm ▸ (T.freeX j).1)
  have m (i j) : T.q i ≠ T.Y j := fun v => T.qout i (v.symm ▸ (T.freeY j).1)
  have c := T.oc
  have q : ∀ i j, T.q i=T.q j → i=j := fun i j => @T.iq i j
  have o : ∀ i j, T.o i=T.o j → i=j := fun i j => @T.io i j
  fin_cases a <;> fin_cases b <;> simp [tile] at e ⊢ <;> grind
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
