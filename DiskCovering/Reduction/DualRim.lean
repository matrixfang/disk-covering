import DiskCovering.Reduction.DualSurface

-- Use chord separation to choose a removable boundary triangle without rotating the boundary array.
namespace DiskCover.Plantri
variable {n : ℕ} {v : Finset (Fin n)} {E : Fin n → Fin n → Prop}
    {T : Fin n → Fin n → Fin n → Prop} {i j k : Fin n}
    {l : ℕ} {u : ℕ → Fin n}

structure Rim (E : Fin n → Fin n → Prop) (T : Fin n → Fin n → Fin n → Prop)
    (l : ℕ) (u : ℕ → Fin n) : Prop where
  big : 3 ≤ l
  close : u l = u 0
  inj : ∀ a < l, ∀ b < l, u a = u b → a = b
  edge : ∀ a < l, E (u a) (u (a+1))
  free : ∀ a < l, Fringe T (u a) (u (a+1))

def Outer (u : ℕ → Fin n) (l : ℕ) (x : Fin n) := ∃ a < l, x = u a
def Border (l : ℕ) (u : ℕ → Fin n) (x : Fin n × Fin n) :=
  ∃ a < l, x = (u a,u (a+1))

def prev (l s : ℕ) := if s = 0 then l-1 else s-1
def succR (l s : ℕ) := if s+1 = l then 0 else s+1

variable (h : Surface v E T) (w : Rim E T l u)
include w

theorem Rim.neq {a b : ℕ} (ha : a < l) (hb : b < l) (ne : a ≠ b) : u a ≠ u b :=
  fun e => ne (w.inj a ha b hb e)

theorem Rim.next {a : ℕ} (_ha : a < l) : u (succR l a) = u (a+1) := by
  unfold succR
  split
  next e => rw [e,w.close]
  rfl

theorem Rim.path (F : Fin n → ℤ) {i j : Fin n}
    (flat : ∀ x y, E x y → x ≠ i → x ≠ j → y ≠ i → y ≠ j → F x = F y)
    (a b) (ab : a ≤ b) (bl : b ≤ l)
    (safe : ∀ r, a ≤ r → r ≤ b → u r ≠ i ∧ u r ≠ j) : F (u a) = F (u b) := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    rcases ab.eq_or_lt with eq|lt
    · rw [eq]
    have x := safe b (by omega) (by omega)
    have y := safe (b+1) (by omega) (by omega)
    exact (ih (by omega) (by omega) (fun r hr le => safe r hr (by omega))).trans
      (flat _ _ (w.edge b bl) x.1 x.2 y.1 y.2)

include h
theorem Rim.previous (a : ℕ) (ha : a < l) :
    E (u a) (u (prev l a)) ∧ Fringe T (u a) (u (prev l a)) := by
  unfold prev
  split
  next e =>
    subst a
    have edge := w.edge (l-1) (by omega)
    have f := w.free (l-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l),w.close] at edge f
    exact ⟨h.sym edge,h.fringeRev f⟩
  have edge := w.edge (a-1) (by omega)
  have f := w.free (a-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at edge f
  exact ⟨h.sym edge,h.fringeRev f⟩

theorem Rim.minimal : ∃ a b, a+2 ≤ b ∧ b < l ∧ E (u a) (u b) ∧
    ∀ x y, x+2 ≤ y → y < l → E (u x) (u y) → b-a ≤ y-x := by
  classical
  have big := w.big
  have ex : ∃ m, ∃ a b, a+2 ≤ b ∧ b < l ∧ E (u a) (u b) ∧ m = b-a := by
    have e := w.edge (l-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l),w.close] at e
    exact ⟨_,0,l-1,by omega,by omega,h.sym e,rfl⟩
  obtain ⟨a,b,d,bl,edge,eq⟩ := Nat.find_spec ex
  exact ⟨a,b,d,bl,edge,fun x y xy yl e => eq ▸ Nat.find_min' ex ⟨x,y,xy,yl,e,rfl⟩⟩

theorem Rim.no_cross {a b t : ℕ} (ab : a+2 ≤ b) (bl : b < l) (chord : E (u a) (u b))
    (tl : t < l) (out : t < a ∨ b < t) (e : E (u (a+1)) (u t)) : False := by
  have big := w.big
  have al : a < l := by omega
  have al' : a+1 < l := by omega
  have pa := w.previous h a al
  have pb := w.previous h b bl
  have eb := w.edge b bl
  have fb := w.free b bl
  rw [←w.next bl] at eb fb
  have pp : prev l a < l := by unfold prev; split <;> omega
  have pq : prev l b < l := by unfold prev; split <;> omega
  have su : succR l b < l := by unfold succR; split <;> omega
  obtain ⟨F,sep,flat⟩ := h.sep chord (w.edge a al) pa.1 (w.free a al) pa.2
    (w.neq al' pp (by unfold prev; split <;> omega)) (w.neq al' bl (by omega))
    (w.neq pp bl (by unfold prev; split <;> omega))
    eb pb.1 fb pb.2 (w.neq su pq (by unfold prev succR; split <;> split <;> omega))
    (w.neq su al (by unfold succR; split <;> omega)) (w.neq pq al (by unfold prev; split <;> omega))
  have ft := flat _ _ e (w.neq al' al (by omega)) (w.neq al' bl (by omega))
    (w.neq tl al (by omega)) (w.neq tl bl (by omega))
  have safe (r) (rl : r < l) (ra : r ≠ a) (rb : r ≠ b) : u r ≠ u a ∧ u r ≠ u b :=
    ⟨w.neq rl al ra,w.neq rl bl rb⟩
  apply sep
  refine ft.trans ?_
  rcases out with low|high
  · exact w.path F flat t _ (by unfold prev; split <;> omega) pp.le (by
      intro r rt rp; unfold prev at rp; split at rp <;> apply safe <;> omega)
  by_cases za : a = 0
  · rw [show prev l a = l-1 by simp [prev,za]]
    exact w.path F flat t _ (by omega) (by omega) (fun r rt rp => safe _ (by omega) (by omega) (by omega))
  have last := w.path F flat t l tl.le le_rfl (by
    intro r rt rl
    rcases rl.eq_or_lt with eq|lt
    · rw [eq,w.close]; apply safe <;> omega
    apply safe <;> omega)
  rw [w.close] at last
  exact last.trans (w.path F flat 0 _ (by omega) pp.le (by
    intro r rt rp; unfold prev at rp; split at rp <;> apply safe <;> omega))

theorem Rim.peel : ∃ a, a+2 < l ∧
    ((∃ k, ¬ Outer u l k ∧ T (u a) (u (a+1)) k) ∨ T (u a) (u (a+1)) (u (a+2))) := by
  obtain ⟨a,b,ab,bl,e,minimal⟩ := w.minimal h
  obtain ⟨k,f⟩ := h.adjFace (w.edge a (by omega)) e (w.neq (by omega) bl (by omega))
  refine ⟨a,by omega,?_⟩
  by_cases ok : Outer u l k
  · right
    obtain ⟨t,tl,rfl⟩ := ok
    have first := h.side (h.flip f)
    have second := h.side (h.turn f)
    have ta : t ≠ a := fun z => (h.ends first).2.2 (by rw [z])
    have ta' : t ≠ a+1 := fun z => (h.ends second).2.2 (by rw [z])
    have inner : a < t ∧ t ≤ b := by
      by_contra bad
      exact w.no_cross h ab bl e tl (by omega) second
    have d := minimal a t (by omega) tl first
    have eq : t = a+2 := by
      by_contra ne
      have := minimal (a+1) t (by omega) tl second
      omega
    rw [←eq]; exact f
  exact .inl ⟨k,ok,f⟩

theorem Rim.all_two {a : ℕ} (al : a+2 < l)
    (f : T (u a) (u (a+1)) (u (a+2))) {j : Fin n} (e : E (u (a+1)) j) :
    j = u a ∨ j = u (a+2) := by
  have x := h.sym (w.edge a (by omega))
  have y := w.edge (a+1) (by omega)
  exact (h.line (h.ends x).1).sameTip (h.memN.mpr x) (h.memN.mpr y)
    (Surface.tip (h.fringeRev (w.free _ (by omega)))) (Surface.tip (w.free (a+1) (by omega)))
    (h.swap f) (h.memN.mpr e)
#print axioms Rim.peel
end DiskCover.Plantri
