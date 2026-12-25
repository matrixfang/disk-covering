import DiskCovering.Reduction.DualPath

-- Convert edge potentials into connected vertex links and a separation test for chords.
noncomputable section
namespace DiskCover.Plantri
open Classical
variable {n : ℕ} {v : Finset (Fin n)} {E : Fin n → Fin n → Prop}
    {T : Fin n → Fin n → Fin n → Prop} {i j k a b : Fin n}

structure Surface (v : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (T : Fin n → Fin n → Fin n → Prop) : Prop where
  ends : ∀ {i j}, E i j → i ∈ v ∧ j ∈ v ∧ i ≠ j
  sym : ∀ {i j}, E i j → E j i
  side : ∀ {i j k}, T i j k → E i j
  turn : ∀ {i j k}, T i j k → T j k i
  swap : ∀ {i j k}, T i j k → T j i k
  thin : ∀ {i j k l r}, T i j k → T i j l → T i j r → k ≠ l → r = k ∨ r = l
  connected : ∀ k ∈ v, Joined (v.erase k) E
  exactW : AdditiveOn E T

def Fringe (T : Fin n → Fin n → Fin n → Prop) (i j : Fin n) :=
  ∀ ⦃k l⦄, T i j k → T i j l → k = l

def neighbors (v : Finset (Fin n)) (E : Fin n → Fin n → Prop) (i : Fin n) :=
  v.filter (E i)

def spike (i : Fin n) (f : Fin n → ℤ) (x y : Fin n) : ℤ :=
  (if x = i then f y else 0) - (if y = i then f x else 0)

theorem spike_rev (i : Fin n) (f : Fin n → ℤ) (x y : Fin n) :
    spike i f x y = - spike i f y x := by simp [spike,neg_sub]

variable (h : Surface v E T)
include h

theorem Surface.flip (t : T i j k) : T i k j := h.swap (h.turn (h.turn t))

theorem Surface.fringeRev (f : Fringe T i j) : Fringe T j i :=
  fun _ _ a b => f (h.swap a) (h.swap b)

theorem Surface.memN : j ∈ neighbors v E i ↔ E i j :=
  Finset.mem_filter.trans ⟨And.right,fun e => ⟨(h.ends e).2.1,e⟩⟩

theorem Surface.line (hi : i ∈ v) : Line (neighbors v E i) (T i) := by
  refine ⟨fun g => h.flip g,fun g => (h.ends (h.side (h.turn g))).2.2 rfl,
    fun x y z ne => h.thin x y z ne,?_⟩
  intro A step a ha ra b hb
  let f (x : Fin n) : ℤ := if A x then 1 else 0
  have constant (x y) (t : T i x y) : f x = f y := by
    have u := h.memN.mpr (h.side t)
    have z := h.memN.mpr (h.side (h.flip t))
    have eq : A x ↔ A y := ⟨step _ _ u z t,step _ _ z u (h.flip t)⟩
    simp [f,eq]
  have add (x y z) (t : T x y z) : spike i f x y + spike i f y z = spike i f x z := by
    have f1 : (if x = i then f y else 0) = (if x = i then f z else 0) := by
      split
      · subst x; exact constant _ _ t
      rfl
    have f2 : (if y = i then f x else 0) = (if y = i then f z else 0) := by
      split
      · subst y; exact constant _ _ (h.swap t)
      rfl
    have f3 : (if z = i then f x else 0) = (if z = i then f y else 0) := by
      split
      · subst z; exact constant _ _ (h.turn (h.turn t))
      rfl
    unfold spike; rw [f1,f2,f3]; abel
  obtain ⟨F,pot⟩ := h.exactW (spike i f) (by intro x; simp [spike]) (spike_rev i f) add
  have inside (x) (hx : x ∈ neighbors v E i) : x ∈ v.erase i :=
    Finset.mem_erase.mpr ⟨(h.ends (h.memN.mp hx)).2.2.symm,(h.ends (h.memN.mp hx)).2.1⟩
  have prop (x y) (hx : x ∈ v.erase i) (hy : y ∈ v.erase i) (e : E x y)
      (eq : F x = F a) : F y = F a := by
    have id := pot x y e
    simp only [spike,ite_eq_right (Finset.mem_erase.mp hx).1,ite_eq_right (Finset.mem_erase.mp hy).1] at id
    omega
  have eq := h.connected i hi (fun x => F x = F a) prop a (inside _ ha) rfl b (inside _ hb)
  have e := pot _ _ (h.memN.mp ha)
  have e' := pot _ _ (h.memN.mp hb)
  by_contra neg
  simp [spike,f,ra,neg,(Finset.mem_erase.mp (inside _ ha)).1,(Finset.mem_erase.mp (inside _ hb)).1] at e e'
  omega

omit h in theorem Surface.tip (a : Fringe T i j) : Tip (neighbors v E i) (T i) j :=
  fun _ _ x y => a x y

theorem Surface.adjFace (e : E i j) (f : E i k) (ne : j ≠ k) : ∃ l, T i j l := by
  obtain ⟨l,_,face⟩ := (h.line (h.ends e).1).conn.next (h.memN.mpr e) (h.memN.mpr f) ne
  exact ⟨l,face⟩

def Mark (T : Fin n → Fin n → Fin n → Prop) (i k : Fin n) (f : Fin n → ℤ) :=
  f k = 0 ∧ ∀ x y, x ≠ k → y ≠ k → T i x y → f x = f y

theorem Surface.mark {r s : Fin n} (e : E i k)
    (er : E i r) (es : E i s) (tr : Fringe T i r) (ts : Fringe T i s)
    (rs : r ≠ s) (rk : r ≠ k) (sk : s ≠ k) :
    ∃ f, Mark T i k f ∧ f r ≠ f s ∧ ∃ x y, T i k x ∧ T i k y ∧ f x ≠ f y := by
  obtain ⟨f,zero,sep,flat,x,_,y,_,ex,ey,ne⟩ := (h.line (h.ends e).1).crossing
    (h.memN.mpr er) (h.memN.mpr es) (h.memN.mpr e) (Surface.tip tr) (Surface.tip ts) rs rk sk
  exact ⟨f,⟨zero,fun a b u z t => flat _ (h.memN.mpr (h.side t))
    _ (h.memN.mpr (h.side (h.flip t))) u z t⟩,sep,x,y,ex,ey,ne⟩

theorem Surface.matchMark (e : E i k) {r s : Fin n}
    (er : E k r) (es : E k s) (tr : Fringe T k r) (ts : Fringe T k s)
    (rs : r ≠ s) (ri : r ≠ i) (si : s ≠ i) (f : Fin n → ℤ) :
    ∃ g, Mark T k i g ∧ ∀ x, T i k x → g x = f x := by
  obtain ⟨g,mark,_,x,y,ex,ey,ne⟩ := h.mark (h.sym e) er es tr ts rs ri si
  let z (l : Fin n) := if l = i then 0 else if g l = g x then f x else f y
  refine ⟨z,⟨by simp [z],?_⟩,?_⟩
  · intro u v ui vi t
    simp [z,ui,vi,mark.2 u v ui vi t]
  intro l t
  have li := (h.ends (h.side (h.turn (h.turn t)))).2.2
  have xy : x ≠ y := fun a => ne (congrArg g a)
  rcases h.thin ex ey (h.swap t) xy with rfl|rfl
  · simp [z,li]
  simp [z,li,Ne.symm ne]

theorem Surface.sep (e : E i k) {r s u z : Fin n}
    (er : E i r) (es : E i s) (tr : Fringe T i r) (ts : Fringe T i s)
    (rs : r ≠ s) (rk : r ≠ k) (sk : s ≠ k)
    (eu : E k u) (ez : E k z) (tu : Fringe T k u) (tz : Fringe T k z)
    (uz : u ≠ z) (ui : u ≠ i) (zi : z ≠ i) :
    ∃ F : Fin n → ℤ, F r ≠ F s ∧
      ∀ x y, E x y → x ≠ i → x ≠ k → y ≠ i → y ≠ k → F x = F y := by
  obtain ⟨f,mf,nf,_⟩ := h.mark e er es tr ts rs rk sk
  obtain ⟨g,mg,same⟩ := h.matchMark e eu ez tu tz uz ui zi f
  let W (x y : Fin n) := spike i f x y + spike k g x y
  have diag (x) : W x x = 0 := by simp [W,spike]
  have rev (x y) : W x y = -W y x := by
    unfold W; rw [spike_rev i f x y,spike_rev k g x y]; abel
  have first (x y) (t : T i x y) : W i x + W x y = W i y := by
    have xi := (h.ends (h.side t)).2.2.symm
    have yi := (h.ends (h.side (h.flip t))).2.2.symm
    have ik := (h.ends e).2.2
    by_cases xk : x = k
    · subst x
      have yk := (h.ends (h.side (h.turn t))).2.2.symm
      simp [W,spike,xi,yi,ik,yk,mf.1,mg.1,same y t]
    by_cases yk : y = k
    · subst y
      simp [W,spike,xi,yi,ik,xk,mf.1,mg.1,same x (h.flip t)]
    simp [W,spike,xi,yi,ik,xk,yk,mf.2 x y xk yk t]
  have add (x y r) (t : T x y r) : W x y + W y r = W x r := by
    by_cases xi : x = i
    · subst x; exact first y r t
    by_cases yi : y = i
    · subst y; rw [rev x i,←first x r (h.swap t)]; abel
    by_cases ri : r = i
    · subst r
      have q := first x y (h.turn (h.turn t))
      rw [rev y i,rev x i]; omega
    by_cases xk : x = k
    · subst x; simp [W,spike,xi,yi,ri,(h.ends (h.side t)).2.2.symm,
        (h.ends (h.side (h.flip t))).2.2.symm, mg.2 y r yi ri t]
    by_cases yk : y = k
    · subst y; simp [W,spike,xi,yi,ri,xk,(h.ends (h.side (h.turn t))).2.2.symm,
        mg.2 x r xi ri (h.swap t)]
    by_cases rk : r = k
    · subst r; simp [W,spike,xi,yi,ri,xk,yk,mg.2 x y xi yi (h.turn (h.turn t))]
    simp [W,spike,xi,yi,ri,xk,yk,rk]
  obtain ⟨F,pot⟩ := h.exactW W diag rev add
  refine ⟨F,?_,?_⟩
  · have a := pot _ _ er
    have b := pot _ _ es
    simp [W,spike,(h.ends er).2.2.symm,(h.ends es).2.2.symm,(h.ends e).2.2,rk,sk] at a b
    omega
  intro x y xy xi xk yi yk
  have id := pot _ _ xy
  simp [W,spike,xi,xk,yi,yk] at id
  omega

end DiskCover.Plantri

#print axioms DiskCover.Plantri.Surface.sep
