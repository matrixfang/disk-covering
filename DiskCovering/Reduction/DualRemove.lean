import DiskCovering.Reduction.DualRim

-- Preserve connectivity and edge potentials when deleting a triangle and its free edge or ear vertex.
namespace DiskCover.Plantri
variable {n : ℕ} {v : Finset (Fin n)} {E : Fin n → Fin n → Prop}
    {T : Fin n → Fin n → Fin n → Prop} {i j k : Fin n}

def Without (E : Fin n → Fin n → Prop) (i j x y : Fin n) :=
  E x y ∧ ¬(x = i ∧ y = j) ∧ ¬(x = j ∧ y = i)

def Restrict (T : Fin n → Fin n → Fin n → Prop) (B : Fin n → Fin n → Prop)
    (x y z : Fin n) := T x y z ∧ B x y ∧ B y z ∧ B z x

def Omit (E : Fin n → Fin n → Prop) (k x y : Fin n) := E x y ∧ x ≠ k ∧ y ≠ k

variable (h : Surface v E T)
include h

theorem Surface.restrict {s : Finset (Fin n)} {B : Fin n → Fin n → Prop}
    (ends : ∀ {x y}, B x y → x ∈ s ∧ y ∈ s ∧ x ≠ y)
    (sym : ∀ {x y}, B x y → B y x)
    (conn : ∀ k ∈ s, Joined (s.erase k) B)
    (exactW : AdditiveOn B (Restrict T B)) :
    Surface s B (Restrict T B) where
  ends := ends
  sym := sym
  side := fun t => t.2.1
  turn := fun t => ⟨h.turn t.1,t.2.2.1,t.2.2.2,t.2.1⟩
  swap := fun t => ⟨h.swap t.1,sym t.2.1,sym t.2.2.2,sym t.2.2.1⟩
  thin := fun t u r => h.thin t.1 u.1 r.1
  connected := conn
  exactW := exactW

theorem Surface.lose_edge (f : T i j k) (free : Fringe T i j)
    (conn : ∀ a ∈ v, Joined (v.erase a) (Without E i j)) :
    Surface v (Without E i j) (Restrict T (Without E i j)) := by
  apply h.restrict (fun e => h.ends e.1)
    (fun e => ⟨h.sym e.1,fun a => e.2.2 a.symm,fun a => e.2.1 a.symm⟩) conn
  intro W diag rev add
  let U (x y : Fin n) := if x = i ∧ y = j then W i k + W k j
    else if x = j ∧ y = i then -(W i k + W k j) else W x y
  have ij := (h.ends (h.side f)).2.2
  have jk := (h.ends (h.side (h.turn f))).2.2
  have ki := (h.ends (h.side (h.turn (h.turn f)))).2.2
  have udiag (x) : U x x = 0 := by unfold U; split_ifs <;> first | exact diag x | grind
  have ur (x y) : U x y = -U y x := by
    have eq := rev x y
    unfold U; split_ifs <;> grind
  have matchE (x y) (e : Without E i j x y) : U x y = W x y := by
    simp [U,e.2.1,e.2.2]
  have missing (x y z) (t : T x y z) (e : ¬Without E i j x y) :
      U x y + U y z = U x z := by
    have alt : (x = i ∧ y = j) ∨ (x = j ∧ y = i) :=
      Classical.byContradiction fun no => e ⟨h.side t,fun a => no (.inl a),fun a => no (.inr a)⟩
    rcases alt with ⟨ex,ey⟩|⟨ex,ey⟩ <;> subst x <;> subst y
    · have z' := free t f; subst z
      simp [U,ij,Ne.symm ij,Ne.symm jk,ki,rev j k]
    have z' := free (h.swap t) f; subst z
    simp [U,ij,Ne.symm ij,Ne.symm jk,ki,rev j k]
  have ok (x y z) (t : T x y z) : U x y + U y z = U x z := by
    by_cases xy : Without E i j x y
    · by_cases yz : Without E i j y z
      · by_cases zx : Without E i j z x
        · have xz : Without E i j x z := ⟨h.sym zx.1,fun a => zx.2.2 a.symm,fun a => zx.2.1 a.symm⟩
          rw [matchE _ _ xy,matchE _ _ yz,matchE _ _ xz]
          exact add _ _ _ ⟨t,xy,yz,zx⟩
        have g := missing z x y (h.turn (h.turn t)) zx
        rw [ur z x,ur z y] at g; omega
      have g := missing y z x (h.turn t) yz
      rw [ur z x,ur y x] at g; omega
    exact missing x y z t xy
  obtain ⟨F,H⟩ := h.exactW U udiag ur ok
  exact ⟨F,fun x y e => (matchE x y e).symm.trans (H x y e.1)⟩

theorem Surface.lose_vertex (f : T i k j)
    (only : ∀ x, E k x → x = i ∨ x = j) :
    Surface (v.erase k) (Omit E k) (Restrict T (Omit E k)) := by
  have ik := (h.ends (h.side f)).2.2
  have kj := (h.ends (h.side (h.turn f))).2.2
  have ij := h.side (h.flip f)
  have ne := (h.ends ij).2.2
  apply h.restrict (fun e => ⟨Finset.mem_erase.mpr ⟨e.2.1,(h.ends e.1).1⟩,
      Finset.mem_erase.mpr ⟨e.2.2,(h.ends e.1).2.1⟩,(h.ends e.1).2.2⟩)
    (fun e => ⟨h.sym e.1,e.2.2,e.2.1⟩)
  · intro a ha A step x hx ax y hy
    obtain ⟨ak,ma⟩ := Finset.mem_erase.mp ha
    obtain ⟨r,ra,rk,mr,alt⟩ : ∃ r, r ≠ a ∧ r ≠ k ∧ r ∈ v ∧ (r = i ∨ r = j) := by
      by_cases ia : i = a
      · exact ⟨j,ia ▸ ne.symm,kj.symm,(h.ends ij).2.1,.inr rfl⟩
      exact ⟨i,ia,ik,(h.ends ij).1,.inl rfl⟩
    let R (b : Fin n) := if b = k then r else b
    have keep (b) (m : b ∈ v.erase a) : R b ∈ (v.erase k).erase a := by
      simp only [R,Finset.mem_erase] at *
      split <;> grind
    have path (b d) (mb : b ∈ v.erase a) (md : d ∈ v.erase a) (e : E b d)
        (u : A (R b)) : A (R d) := by
      by_cases eq : R b = R d
      · exact eq ▸ u
      have edge : E (R b) (R d) := by
        have ji := h.sym ij
        by_cases bk : b = k
        · subst b
          have := only _ e
          simp only [R] at eq ⊢
          split_ifs <;> grind
        by_cases dk : d = k
        · subst d
          have := only _ (h.sym e)
          simp only [R] at eq ⊢
          split_ifs; grind
        simpa [R,bk,dk]
      exact step _ _ (keep b mb) (keep d md)
        ⟨edge,(Finset.mem_erase.mp (Finset.mem_of_mem_erase (keep b mb))).1,
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (keep d md))).1⟩ u
    simp only [Finset.mem_erase] at hx hy
    have g := h.connected a ma (fun z => A (R z)) path x
      (Finset.mem_erase.mpr ⟨hx.1,hx.2.2⟩) (by simpa [R,hx.2.1] using ax)
      y (Finset.mem_erase.mpr ⟨hy.1,hy.2.2⟩)
    simpa [R,hy.2.1] using g
  intro W diag rev add
  let R (b : Fin n) := if b = k then i else b
  let U (b d) := W (R b) (R d)
  have zero (b) : U b b = 0 := diag _
  have flip (b d) : U b d = - U d b := rev _ _
  have first (b d) (t : T k b d) : U k b + U b d = U k d := by
    rcases only b (h.side t) with eq|eq
    · subst b; simp [U,R,ik,diag]
    rcases only d (h.side (h.flip t)) with ed|ed
    · subst d
      have id : R k = R i := by simp [R]
      unfold U; rw [id,rev _ (R b),diag]; abel
    exact ((h.ends (h.side (h.turn t))).2.2 (eq.trans ed.symm)).elim
  have valid (a b d) (t : T a b d) : U a b + U b d = U a d := by
    by_cases a1 : a = k
    · subst a; exact first _ _ t
    by_cases b1 : b = k
    · subst b; rw [flip a k,←first _ _ (h.swap t)]; abel
    by_cases d1 : d = k
    · subst d; have g := first _ _ (h.turn (h.turn t)); rw [flip a k,flip b k]; omega
    have g := add a b d ⟨t,⟨h.side t,a1,b1⟩,⟨h.side (h.turn t),b1,d1⟩,
      ⟨h.side (h.turn (h.turn t)),d1,a1⟩⟩
    simpa [U,R,a1,b1,d1] using g
  obtain ⟨F,pot⟩ := h.exactW U zero flip valid
  exact ⟨F,fun a b e => by simpa [U,R,e.2.1,e.2.2] using pot a b e.1⟩

variable {l : ℕ} {u : ℕ → Fin n} {a : ℕ} (w : Rim E T l u)
include w

omit h in
theorem Rim.follows {r : ℕ} (hr : r < l) : Outer u l (u (r+1)) :=
  ⟨succR l r,by unfold succR; split <;> omega,(w.next hr).symm⟩

omit h in
theorem Rim.other (al : a+2 < l) {r : ℕ} (hr : r < l) (ne : r ≠ a) :
    Without E (u a) (u (a+1)) (u r) (u (r+1)) := by
  refine ⟨w.edge _ hr,fun eq => ne (w.inj _ hr _ (by omega) eq.1),?_⟩
  rintro ⟨h1,h2⟩
  have e := w.inj _ hr _ (by omega) h1
  subst r
  exact w.neq al (by omega) (by omega) h2

theorem Rim.conn_drop (al : a+2 < l) (inner : ¬ Outer u l k)
    (f : T (u a) (u (a+1)) k) (d) (hd : d ∈ v) :
    Joined (v.erase d) (Without E (u a) (u (a+1))) := by
  intro A step x hx ax y hy
  let i := u a
  let j := u (a+1)
  have first := h.side (h.flip f)
  have second := h.side (h.turn f)
  have ik : i ≠ k := (h.ends first).2.2
  have jk : j ≠ k := (h.ends second).2.2
  have path (mi : i ∈ v.erase d) (mj : j ∈ v.erase d) : A i ↔ A j := by
    have go (r s) (mr : r ∈ v.erase d) (ms : s ∈ v.erase d)
        (edge : Without E i j r s) : A r ↔ A s :=
      ⟨step r s mr ms edge,step s r ms mr ⟨h.sym edge.1,fun e => edge.2.2 e.symm,fun e => edge.2.1 e.symm⟩⟩
    by_cases dk : k = d
    · subst d
      have mem (r) (rl : r ≤ l) : u r ∈ v.erase k := by
        have out : Outer u l (u r) := by
          rcases rl.eq_or_lt with eq|lt
          · exact ⟨0,by omega,by rw [eq,w.close]⟩
          exact ⟨r,lt,rfl⟩
        obtain ⟨m,ml,eq⟩ := out
        exact Finset.mem_erase.mpr ⟨fun e => inner ⟨m,ml,e.symm.trans eq⟩,
          eq.symm ▸ (h.ends (w.edge _ ml)).1⟩
      have arc (s t : ℕ) (st : s ≤ t) (tl : t ≤ l) (gap : t ≤ a ∨ a < s) :
          A (u s) ↔ A (u t) := by
        induction t with
        | zero => rw [show s = 0 by omega]
        | succ t ih =>
          rcases st.eq_or_lt with eq|lt
          · rw [eq]
          exact (ih (by omega) (by omega) (by omega)).trans
            (go _ _ (mem t (by omega)) (mem _ tl) (w.other al tl (by omega)))
      have right := arc (a+1) l (by omega) le_rfl (by omega)
      rw [w.close] at right
      exact (right.trans (arc 0 a (by omega) (by omega) (by omega))).symm
    have mk := Finset.mem_erase.mpr ⟨dk,(h.ends first).2.1⟩
    exact (go i k mi mk ⟨first,fun e => jk e.2.symm,fun e => ik e.2.symm⟩).trans
      (go j k mj mk ⟨second,fun e => jk e.2.symm,fun e => ik e.2.symm⟩).symm
  apply h.connected d hd A _ x hx ax y hy
  intro r s mr ms edge ar
  by_cases ij : r = i ∧ s = j
  · obtain ⟨rfl,rfl⟩ := ij
    exact (path mr ms).mp ar
  by_cases ji : r = j ∧ s = i
  · obtain ⟨rfl,rfl⟩ := ji
    exact (path ms mr).mpr ar
  exact step _ _ mr ms ⟨edge,ij,ji⟩ ar

#print axioms Surface.lose_vertex
#print axioms Surface.lose_edge
#print axioms Rim.conn_drop
end DiskCover.Plantri
