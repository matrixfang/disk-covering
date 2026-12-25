import DiskCovering.Reduction.DualGraph

-- A finite connected graph of maximum degree two with two tips separates at each interior vertex.
namespace DiskCover.Plantri
variable {n : ℕ}

def Joined (S : Finset (Fin n)) (L : Fin n → Fin n → Prop) :=
  ∀ A : Fin n → Prop, (∀ x y, x ∈ S → y ∈ S → L x y → A x → A y) →
    ∀ a ∈ S, A a → ∀ b ∈ S, A b

structure Line (S : Finset (Fin n)) (L : Fin n → Fin n → Prop) : Prop where
  sym : ∀ {x y}, L x y → L y x
  irr : ∀ {x}, ¬ L x x
  thin : ∀ {x y z r}, L x y → L x z → L x r → y ≠ z → r = y ∨ r = z
  conn : Joined S L

def Tip (S : Finset (Fin n)) (L : Fin n → Fin n → Prop) (a : Fin n) :=
  ∀ {x y}, x ∈ S → y ∈ S → L a x → L a y → x = y

variable {S : Finset (Fin n)} {L : Fin n → Fin n → Prop} {a b k : Fin n}

theorem Joined.next (h : Joined S L) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    ∃ d ∈ S, L a d := by
  by_contra no
  apply ne
  exact h (fun x => a = x) (fun _ y _ hy e eq => (no ⟨y,hy,eq.symm ▸ e⟩).elim) _ ha rfl _ hb

theorem Line.del (h : Line S L) (a : Fin n) (tip : Tip S L a) : Line (S.erase a) L := by
  refine ⟨h.sym,h.irr,h.thin,?_⟩
  intro A step x hx ax y hy
  let B := fun r => (r ≠ a ∧ A r) ∨ (r = a ∧ ∃ z ∈ S.erase a, L a z ∧ A z)
  have lift (u z : Fin n) (hu : u ∈ S) (hz : z ∈ S) (e : L u z) (uB : B u) : B z := by
    rcases uB with ⟨na,au⟩|⟨rfl,w,hw,l,aw⟩
    · by_cases za : z = a
      · subst z
        exact .inr ⟨rfl,u,Finset.mem_erase.mpr ⟨na,hu⟩,h.sym e,au⟩
      exact .inl ⟨za,step _ _ (Finset.mem_erase.mpr ⟨na,hu⟩) (Finset.mem_erase.mpr ⟨za,hz⟩) e au⟩
    have eq := tip (Finset.mem_of_mem_erase hw) hz l e
    subst z
    exact .inl ⟨(Finset.mem_erase.mp hw).1,aw⟩
  rcases h.conn B lift _ (Finset.mem_of_mem_erase hx) (.inl ⟨(Finset.mem_erase.mp hx).1,ax⟩)
      _ (Finset.mem_of_mem_erase hy) with g|g
  · exact g.2
  exact ((Finset.mem_erase.mp hy).1 g.1).elim

theorem Line.split {S : Finset (Fin n)} {a b k : Fin n} (h : Line S L) (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S)
    (ta : Tip S L a) (tb : Tip S L b) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) :
    ∃ A : Fin n → Prop, A a ∧ ¬ A b ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ k → y ≠ k → L x y → (A x ↔ A y) := by
  obtain ⟨d,hd,ad⟩ := h.conn.next ha hk ak
  have da : d ≠ a := fun e => h.irr (e ▸ ad)
  by_cases dk : d = k
  · subst d
    refine ⟨fun x => x = a,rfl,Ne.symm ab,?_⟩
    intro x hx y hy nx ny g
    exact ⟨fun e => (ny (ta hy hk (e ▸ g) ad)).elim,fun e => (nx (ta hx hk (e ▸ h.sym g) ad)).elim⟩
  have td : Tip (S.erase a) L d := by
    intro x y hx hy ex ey
    have xa := (Finset.mem_erase.mp hx).1
    have ya := (Finset.mem_erase.mp hy).1
    exact ((h.thin ex (h.sym ad) ey xa).resolve_right ya).symm
  have hd' := Finset.mem_erase.mpr ⟨da,hd⟩
  have hk' := Finset.mem_erase.mpr ⟨Ne.symm ak,hk⟩
  have hb' := Finset.mem_erase.mpr ⟨Ne.symm ab,hb⟩
  have db : d ≠ b := by
    intro eq; subst d
    obtain ⟨z,hz,e⟩ := (h.del a ta).conn.next hb' hk' bk
    exact (Finset.mem_erase.mp hz).1 (tb (Finset.mem_of_mem_erase hz) ha e (h.sym ad))
  obtain ⟨A,start,last,step⟩ := (h.del a ta).split hd' hb' hk' td
    (fun x y => tb (Finset.mem_of_mem_erase x) (Finset.mem_of_mem_erase y)) db dk bk
  refine ⟨fun x => x = a ∨ A x,.inl rfl,fun e => last (e.resolve_left (Ne.symm ab)),?_⟩
  intro x hx y hy nx ny e
  by_cases xa : x = a
  · subst x; have eq := ta hy hd e ad; subst y; simp [start]
  by_cases ya : y = a
  · subst y; have eq := ta hx hd (h.sym e) ad; subst x; simp [start]
  simpa [xa,ya] using step _ (Finset.mem_erase.mpr ⟨xa,hx⟩) _
    (Finset.mem_erase.mpr ⟨ya,hy⟩) nx ny e
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem ha

theorem Line.sameTip (h : Line S L) (ha : a ∈ S) (hb : b ∈ S)
    (ta : Tip S L a) (tb : Tip S L b) (ab : L a b) (hk : k ∈ S) : k = a ∨ k = b := by
  apply h.conn (fun x => x = a ∨ x = b) _ a ha (.inl rfl) k hk
  rintro x y hx hy e (rfl|rfl)
  · exact .inr (ta hy hb e ab)
  exact .inl (tb hy ha e (h.sym ab))

theorem Line.crossing (h : Line S L) (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S)
    (ta : Tip S L a) (tb : Tip S L b) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) :
    ∃ f : Fin n → ℤ, f k = 0 ∧ f a ≠ f b ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ k → y ≠ k → L x y → f x = f y) ∧
      (∃ x ∈ S, ∃ y ∈ S, L k x ∧ L k y ∧ f x ≠ f y) := by
  classical
  obtain ⟨A,u,z,e⟩ := h.split ha hb hk ta tb ab ak bk
  let f (x : Fin n) : ℤ := if x = k then 0 else if A x then 1 else 0
  have fa : f a ≠ f b := by simp [f,ak,bk,u,z]
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (nx : x ≠ k) (ny : y ≠ k) (g : L x y) :
      f x = f y := by simp [f,nx,ny,e x hx y hy nx ny g]
  refine ⟨f,by simp [f],fa,step,?_⟩
  have reaches (d) (hd : d ∈ S) (nd : d ≠ k) : ∃ x ∈ S, L k x ∧ f x = f d := by
    by_contra no
    have rr (x y) (hx : x ∈ S) (hy : y ∈ S) (g : L x y) (h' : x ≠ k ∧ f x = f d) :
        y ≠ k ∧ f y = f d := by
      have ny : y ≠ k := by
        intro eq; subst y; exact no ⟨x,hx,h.sym g,h'.2⟩
      exact ⟨ny,(step x hx y hy h'.1 ny g).symm.trans h'.2⟩
    exact (h.conn (fun x => x ≠ k ∧ f x = f d) rr _ hd ⟨nd,rfl⟩ k hk).1 rfl
  obtain ⟨x,hx,kx,fx⟩ := reaches a ha ak
  obtain ⟨y,hy,ky,fy⟩ := reaches b hb bk
  exact ⟨x,hx,y,hy,kx,ky,by rw [fx,fy]; exact fa⟩
#print axioms Line.crossing
end DiskCover.Plantri
