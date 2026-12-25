import DiskCovering.Reduction.DualRemove

-- Track the directed boundary and the incidence bounds after a single deletion.
namespace DiskCover.Plantri
variable {n : ℕ} {v : Finset (Fin n)} {E : Fin n → Fin n → Prop}
    {T : Fin n → Fin n → Fin n → Prop} {i j k : Fin n}
    {l a : ℕ} {u : ℕ → Fin n}

def extendAt (u : ℕ → Fin n) (a : ℕ) (k : Fin n) (t : ℕ) :=
  if t ≤ a then u t else if t = a+1 then k else u (t-1)

def eraseAt (u : ℕ → Fin n) (a t : ℕ) := if t ≤ a then u t else u (t+1)

theorem undo (u : ℕ → Fin n) (a : ℕ) : extendAt (eraseAt u a) a (u (a+1)) = u := by
  funext t
  unfold extendAt eraseAt
  split_ifs <;> congr 1 <;> omega

variable (h : Surface v E T) (w : Rim E T l u)
include w

theorem Rim.border_step (al : a < l) (x y : Fin n) (k : Fin n) :
    Border (l+1) (extendAt u a k) (x,y) ↔
    (x,y) = (u a,k) ∨ (x,y) = (k,u (a+1)) ∨
      ((x,y) ≠ (u a,u (a+1)) ∧ Border l u (x,y)) := by
  have at0 : extendAt u a k a = u a := by simp [extendAt]
  have at1 : extendAt u a k (a+1) = k := by simp [extendAt]
  have at2 : extendAt u a k (a+1+1) = u (a+1) := by simp [extendAt]
  constructor
  · rintro ⟨t,ht,e⟩
    rcases lt_trichotomy t a with lt|eq|gt
    · simp only [extendAt,ite_eq_left lt.le,ite_eq_left (show t+1 ≤ a by omega)] at e
      exact .inr (.inr ⟨fun r => w.neq (lt.trans al) al lt.ne (congrArg Prod.fst (e.symm.trans r)),
        t,lt.trans al,e⟩)
    · subst t; rw [at0,at1] at e; exact .inl e
    by_cases ta : t = a+1
    · subst t; rw [at1,at2] at e; exact .inr (.inl e)
    have r : (x,y) = (u (t-1),u (t-1+1)) := by
      rw [e]; unfold extendAt; split_ifs <;> first | omega | (congr 2; omega)
    have tl : t-1 < l := by omega
    exact .inr (.inr ⟨fun b => w.neq tl al (by omega) (congrArg Prod.fst (r.symm.trans b)),
      t-1,tl,r⟩)
  rintro (e|e|⟨ne,t,ht,e⟩)
  · exact ⟨a,by omega,by rw [at0,at1,e]⟩
  · exact ⟨a+1,by omega,by rw [at1,at2,e]⟩
  rcases lt_trichotomy t a with lt|eq|gt
  · exact ⟨t,by omega,by simp only [extendAt,ite_eq_left lt.le,ite_eq_left (show t+1 ≤ a by omega),e]⟩
  · subst t; contradiction
  exact ⟨t+1,by omega,by rw [e]; unfold extendAt; split_ifs <;> first | omega | rfl⟩

include h
omit w in theorem Surface.new_free {B : Fin n → Fin n → Prop} (f : T i j k)
    (gone : ¬ B j k) : Fringe (Restrict T B) i j := by
  intro x y u z
  have xk : x ≠ k := fun e => gone (e ▸ u.2.2.1)
  have yk : y ≠ k := fun e => gone (e ▸ z.2.2.1)
  exact ((h.thin f u.1 z.1 (Ne.symm xk)).resolve_left yk).symm

theorem Rim.grow (al : a+2 < l) (inner : ¬Outer u l k)
    (f : T (u a) (u (a+1)) k) :
    let B := Without E (u a) (u (a+1))
    Rim B (Restrict T B) (l+1) (extendAt u a k) := by
  let B := Without E (u a) (u (a+1))
  have ik := (h.ends (h.side (h.flip f))).2.2
  have kj := (h.ends (h.side (h.turn f))).2.2.symm
  have left : B (u a) k := ⟨h.side (h.flip f),fun e => kj e.2,fun e => ik e.2.symm⟩
  have right : B k (u (a+1)) := ⟨h.side (h.swap (h.turn f)),fun e => ik e.1.symm,fun e => kj e.1⟩
  have surf := h.lose_edge f (w.free _ (by omega)) (w.conn_drop h al inner f)
  have gone : ¬ B (u (a+1)) (u a) := fun e => e.2.2 ⟨rfl,rfl⟩
  have fl : Fringe (Restrict T B) (u a) k :=
    surf.fringeRev (h.new_free (h.turn (h.turn f)) (fun e => e.2.1 ⟨rfl,rfl⟩))
  have fr : Fringe (Restrict T B) k (u (a+1)) :=
    h.new_free (h.swap (h.turn f)) gone
  have all (t) (ht : t < l+1) :
      B (extendAt u a k t) (extendAt u a k (t+1)) ∧
      Fringe (Restrict T B) (extendAt u a k t) (extendAt u a k (t+1)) := by
    have e := (w.border_step (by omega : a < l) _ _ k).mp ⟨t,ht,rfl⟩
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨r,z⟩|⟨r,z⟩|⟨ne,m,hm,eq⟩
    · rw [r,z]; exact ⟨left,fl⟩
    · rw [r,z]; exact ⟨right,fr⟩
    have ma : m ≠ a := by
      intro g; subst m
      exact ne eq
    rw [show extendAt u a k t = u m from congrArg Prod.fst eq,
      show extendAt u a k (t+1) = u (m+1) from congrArg Prod.snd eq]
    exact ⟨w.other al hm ma,fun _ _ p q => w.free m hm p.1 q.1⟩
  refine ⟨by omega,?_,?_,fun t ht => (all t ht).1,fun t ht => (all t ht).2⟩
  · simp [extendAt,show ¬l+1 ≤ a by omega,show l ≠ a by omega,w.close]
  intro x hx y hy eq
  unfold extendAt at eq
  split_ifs at eq
  · have := w.inj _ (by omega) _ (by omega) eq; omega
  · exact (inner ⟨_,by omega,eq.symm⟩).elim
  · have := w.inj _ (by omega) _ (by omega) eq; omega
  · exact (inner ⟨_,by omega,eq⟩).elim
  · omega
  · exact (inner ⟨_,by omega,eq⟩).elim
  · have := w.inj _ (by omega) _ (by omega) eq; omega
  · exact (inner ⟨_,by omega,eq.symm⟩).elim
  · have := w.inj _ (by omega) _ (by omega) eq; omega

theorem Rim.shrink (al : a+2 < l) (big : 3 < l)
    (f : T (u a) (u (a+1)) (u (a+2))) :
    let B := Omit E (u (a+1))
    Rim B (Restrict T B) (l-1) (eraseAt u a) := by
  let B := Omit E (u (a+1))
  have other (r : ℕ) (hr : r < l) (ra : r ≠ a) (rb : r ≠ a+1) :
      B (u r) (u (r+1)) ∧ Fringe (Restrict T B) (u r) (u (r+1)) := by
    have key : u (r+1) ≠ u (a+1) := by
      rw [←w.next hr]
      exact w.neq (by unfold succR; split <;> omega) (by omega)
        (by unfold succR; split <;> omega)
    exact ⟨⟨w.edge _ hr,w.neq hr (by omega) rb,key⟩,fun _ _ p q => w.free r hr p.1 q.1⟩
  have all (r : ℕ) (hr : r < l-1) :
      B (eraseAt u a r) (eraseAt u a (r+1)) ∧
      Fringe (Restrict T B) (eraseAt u a r) (eraseAt u a (r+1)) := by
    rcases lt_trichotomy r a with lt|eq|gt
    · rw [eraseAt,eraseAt,ite_eq_left lt.le,ite_eq_left (show r+1 ≤ a by omega)]
      exact other _ (by omega) (by omega) (by omega)
    · subst r
      simp only [eraseAt,ite_eq_left le_rfl,ite_eq_right (show ¬a+1 ≤ a by omega)]
      exact ⟨⟨h.side (h.flip f),w.neq (by omega) (by omega) (by omega),
        w.neq (by omega) (by omega) (by omega)⟩,h.new_free (h.flip f) (fun e => e.2.2 rfl)⟩
    rw [eraseAt,eraseAt,ite_eq_right (by omega : ¬ r ≤ a),ite_eq_right (by omega : ¬ r+1 ≤ a)]
    exact other _ (by omega) (by omega) (by omega)
  refine ⟨by omega,?_,?_,fun t ht => (all t ht).1,fun t ht => (all t ht).2⟩
  · simp [eraseAt,show ¬l-1 ≤ a by omega,Nat.sub_add_cancel (by omega : 1 ≤ l),w.close]
  intro x hx y hy eq
  unfold eraseAt at eq
  split_ifs at eq <;> have := w.inj _ (by omega) _ (by omega) eq <;> omega
#print axioms Rim.grow
#print axioms Rim.shrink
end DiskCover.Plantri
