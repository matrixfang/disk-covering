import DiskCovering.Reduction.DualUpdate

-- Reconstruct a Disk by induction on twice the number of vertices minus the boundary length.
namespace DiskCover.Plantri
variable {n : ℕ} {v : Finset (Fin n)} {E : Fin n → Fin n → Prop}
    {T : Fin n → Fin n → Fin n → Prop} {i j k : Fin n}
    {l a : ℕ} {u : ℕ → Fin n}

def Built (v : Finset (Fin n)) (T : Fin n → Fin n → Fin n → Prop)
    (l : ℕ) (u : ℕ → Fin n) : Prop :=
  ∃ g : Mesh n, Disk g ∧ g.v = v ∧ (∀ x, x ∈ g.b ↔ Border l u x) ∧
    ∀ x ∈ g.f, T x.1 x.2.1 x.2.2

variable (h : Surface v E T) (w : Rim E T l u)
include h

theorem Surface.face_edge {g : Mesh n} (faces : ∀ x ∈ g.f, T x.1 x.2.1 x.2.2)
    (ij : i ≠ j) (edge : edge g i j) : E i j := by
  obtain ⟨⟨x,y,z⟩,m,p,q⟩ := edge
  have t : T x y z := faces _ m
  have ab := h.side t
  have bc := h.side (h.turn t)
  have ca := h.side (h.turn (h.turn t))
  have ba := h.sym ab
  have ac := h.sym ca
  have cb := h.sym bc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p q
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;> first | assumption | contradiction

include w
theorem Rim.rejoin (al : a+2 < l) (inner : ¬Outer u l k)
    (f : T (u a) (u (a+1)) k)
    (child : Built v (Restrict T (Without E (u a) (u (a+1)))) (l+1) (extendAt u a k)) :
    Built v T l u := by
  obtain ⟨g,disk,verts,bord,faces⟩ := child
  have surf := h.lose_edge f (w.free _ (by omega)) (w.conn_drop h al inner f)
  have bd (x y) := (bord (x,y)).trans (w.border_step (by omega : a < l) x y k)
  have l1 := (bd (u a) k).mpr (.inl rfl)
  have l2 := (bd k (u (a+1))).mpr (.inr (.inl rfl))
  have ne := (h.ends (h.side f)).2.2
  have no : ¬Plantri.edge g (u a) (u (a+1)) :=
    fun e => (surf.face_edge faces ne e).2.1 ⟨rfl,rfl⟩
  refine ⟨_,.join disk l1 l2 ne no,verts,?_,?_⟩
  · rintro ⟨x,y⟩
    simp only [Finset.mem_insert,Finset.mem_erase,bd]
    constructor
    · rintro (hxy|⟨n1,n2,old⟩)
      · exact ⟨a,by omega,hxy⟩
      exact ((old.resolve_left n2).resolve_left n1).2
    intro old
    by_cases e : (x,y) = (u a,u (a+1))
    · exact .inl e
    obtain ⟨m,hm,eq⟩ := old
    refine .inr ⟨?_,?_,.inr (.inr ⟨e,m,hm,eq⟩)⟩
    · intro r; exact inner ⟨m,hm,congrArg Prod.fst (r.symm.trans eq)⟩
    intro r
    have id : k = u (m+1) := congrArg Prod.snd (r.symm.trans eq)
    exact inner (id.symm ▸ w.follows hm)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|mem
  · exact h.turn f
  exact (faces _ mem).1

theorem Rim.reattach (al : a+2 < l) (big : 3 < l)
    (f : T (u a) (u (a+1)) (u (a+2)))
    (child : Built (v.erase (u (a+1))) (Restrict T (Omit E (u (a+1)))) (l-1) (eraseAt u a)) :
    Built v T l u := by
  obtain ⟨g,disk,verts,bord,faces⟩ := child
  have rim := w.shrink h al big f
  have left : eraseAt u a a = u a := by simp [eraseAt]
  have right : eraseAt u a (a+1) = u (a+2) := by simp [eraseAt]
  have e := (bord (u a,u (a+2))).mpr ⟨a,by omega,by rw [left,right]⟩
  have fresh : u (a+1) ∉ g.v := by rw [verts]; simp
  refine ⟨_,.ear disk e fresh,?_,?_,?_⟩
  · change insert _ g.v = v
    rw [verts,Finset.insert_erase (h.ends (h.side f)).2.1]
  · rintro ⟨x,y⟩
    have eq := rim.border_step (by omega : a < l-1) x y (u (a+1))
    rw [undo,Nat.sub_add_cancel (by omega : 1 ≤ l),left,right] at eq
    simp only [Finset.mem_insert,Finset.mem_erase,bord]
    exact eq.symm
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|mem
  · exact h.turn (h.turn f)
  exact (faces _ mem).1

theorem Rim.base (len : l = 3) (f : T (u 0) (u 1) (u 2)) : Built v T l u := by
  subst l
  have e01 := w.edge 0 (by decide)
  have e12 := w.edge 1 (by decide)
  have e20 := h.side (h.turn (h.turn f))
  have i0 := (h.ends e01).1
  have i1 := (h.ends e12).1
  have i2 := (h.ends e20).1
  have n01 := (h.ends e01).2.2
  have n12 := (h.ends e12).2.2
  have n20 := (h.ends e20).2.2
  have free : Fringe T (u 2) (u 0) := by
    have z := w.free 2 (by decide)
    change Fringe T (u 2) (u 3) at z
    rw [w.close] at z; exact z
  have around {x : Fin n} (e : E (u 2) x) : x = u 0 ∨ x = u 1 :=
    (h.line i2).sameTip (h.memN.mpr e20) (h.memN.mpr (h.sym e12))
      (Surface.tip free) (Surface.tip (h.fringeRev (w.free 1 (by decide)))) (h.turn (h.turn f))
      (h.memN.mpr e)
  have all : ({u 0,u 1,u 2} : Finset (Fin n)) = v := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl) <;> assumption
    intro hx
    by_cases same : x = u 0
    · exact .inl same
    right
    refine h.connected _ i0 (fun y => y = u 1 ∨ y = u 2) ?_ (u 1)
      (Finset.mem_erase.mpr ⟨n01.symm,i1⟩) (.inl rfl) x (Finset.mem_erase.mpr ⟨same,hx⟩)
    rintro y z _ hz e (rfl|rfl)
    · exact .inr ((w.all_two h (by decide : 0+2 < 3) f e).resolve_left (Finset.mem_erase.mp hz).1)
    exact .inl ((around e).resolve_left (Finset.mem_erase.mp hz).1)
  refine ⟨_,.tri _ _ _ n01 n12 n20,all,?_,?_⟩
  · intro x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
      exact ⟨2,by decide,congrArg (Prod.mk (u 2)) w.close.symm⟩
    rintro ⟨k,hk,rfl⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr (congrArg (Prod.mk (u 2)) w.close))
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  exact f

theorem Rim.bound : l ≤ v.card := by
  have le := Finset.card_le_card_of_injOn u (s := Finset.range l) (t := v)
    (fun i hi => (h.ends (w.edge _ (Finset.mem_range.mp hi))).1)
    (fun i hi j hj => w.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
  simpa using le

omit h w in
theorem build {v : Finset (Fin n)} {E : Fin n → Fin n → Prop}
    {T : Fin n → Fin n → Fin n → Prop} {l : ℕ} {u : ℕ → Fin n}
    (surf : Surface v E T) (rim : Rim E T l u) : Built v T l u := by
  obtain ⟨a,al,⟨k,inner,f⟩|f⟩ := rim.peel surf
  · have sub := surf.lose_edge f (rim.free _ (by omega)) (rim.conn_drop surf al inner f)
    have next := rim.grow surf al inner f
    exact rim.rejoin surf al inner f (build sub next)
  have big := rim.big
  rcases big.eq_or_lt with eq|lt
  · have zero : a = 0 := by omega
    subst a
    exact rim.base surf eq.symm f
  have sub := surf.lose_vertex f (fun x e => rim.all_two surf al f e)
  have next := rim.shrink surf al lt f
  exact rim.reattach surf al lt f (build sub next)
termination_by 2 * v.card - l
decreasing_by
  · have := next.bound sub; omega
  · have e := Finset.card_erase_of_mem (surf.ends (surf.side f)).2.1
    have := rim.bound surf
    omega

#print axioms build
end DiskCover.Plantri
