import DiskCovering.N22.Classification.Diagonal14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

open Plantri.FixedRim
variable {a b c d : Label}

theorem rot (h : cyclic g a b c) : cyclic g b c a := by unfold cyclic at *; tauto
theorem side (h : cyclic g a b c) : has g a b := by
  rcases h with m|m|m <;> exact ⟨_,m,by simp [sideOf]⟩

theorem tip (h : has g a b) : ∃ c, cyclic g a b c := by
  obtain ⟨⟨x,y,z⟩,m,u⟩ := h
  simp only [sideOf,Prod.mk.injEq] at u
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,.inl m⟩
  · exact ⟨_,.inr (.inr m)⟩
  exact ⟨_,.inr (.inl m)⟩

theorem sameTip (D : Disk g) (h : cyclic g a b c) (k : cyclic g a b d) : c=d := by
  have l := unique_sides D
  rcases h with h|h|h <;> rcases k with k|k|k <;>
    have e := l _ h _ k (a,b) (by simp [sideOf]) (by simp [sideOf]) <;>
    simp only [Prod.mk.injEq] at e <;> grind

theorem owners (A : Band g z s) (h : (a,b) ∈ g.b) : a ∈ A.D.B ∧ b ∈ A.D.B := by
  obtain ⟨i,l,e⟩ := (A.edges _).mp h
  simp only [Prod.mk.injEq] at e
  rw [e.1,e.2]
  refine ⟨A.onRim _ l,?_⟩
  by_cases k : i+1=14
  · rw [k,A.wrap];exact A.onRim 0 (by decide)
  exact A.onRim _ (by omega)

theorem back (A : Band g z s) (h : cyclic g a b c) (p : a ∉ A.D.B ∨ b ∉ A.D.B) :
    ∃ d, cyclic g b a d := by
  apply tip
  apply (paired A.disk _ _ (side h)).resolve_left
  intro k
  exact p.elim (fun n => n (owners A k).1) (fun n => n (owners A k).2)

theorem qout (i) : T.q i ∉ A.D.B := mem_compl.mp (mem_erase.mp (T.qin i)).2
theorem qc (i) : T.q i ≠ A.c := (mem_erase.mp (T.qin i)).1
theorem qo (i j) : T.q i ≠ T.o j := fun e => T.qout i (e.symm ▸ (T.face j).out)
theorem oc (i) : T.o i ≠ A.c := fun e => A.inside (e ▸ (T.face i).out)
theorem inner (m : a ∉ A.D.B) (n : a ≠ A.c) : ∃ i, T.q i = a := by
  have k : a ∈ A.belt := mem_erase.mpr ⟨n,mem_compl.mpr m⟩
  rw [← T.verts] at k
  obtain ⟨i,_,h⟩ := mem_image.mp k
  exact ⟨i,h⟩

theorem consecutive {i j} (h : cyclic g (T.q i) (T.q j) a) : i+1=j ∨ j+1=i :=
  T.noChord i j (linked (side h)).1 (by intro e;subst j;exact (good A.disk).1 _ (side h))

theorem noTriangle (i j k) (h : cyclic g (T.q i) (T.q j) (T.q k)) : False := by
  have l : ∀ i j k : I, (i+1=j ∨ j+1=i) → (j+1=k ∨ k+1=j) → (k+1=i ∨ i+1=k) → False :=
    by decide
  exact l _ _ _ (T.consecutive h) (T.consecutive (rot h)) (T.consecutive (rot (rot h)))

theorem orient {i j} (h : cyclic g A.c (T.q i) (T.q j)) : i+1=j := by
  refine (T.consecutive (rot h)).resolve_right ?_
  rintro rfl
  exact T.oc j (sameTip A.disk (rot (T.face j).face) (rot h))

theorem centerFace (h : cyclic g A.c a b) : ∃ i, a=T.q i ∧ b=T.q (i+1) := by
  obtain ⟨i,rfl⟩ := T.inner (fun m => A.alone _ m (linked (side h)).1)
    (by rintro rfl;exact (good A.disk).1 _ (side h))
  obtain ⟨j,rfl⟩ := T.inner (fun m => A.alone _ m (linked (side (rot (rot h)))).2)
    (by rintro rfl;exact (good A.disk).1 _ (side (rot (rot h))))
  exact ⟨i,rfl,by rw [T.orient h]⟩

theorem someFan : ∃ i, cyclic g A.c (T.q i) (T.q (i+1)) := by
  by_contra! hn
  have n {a b} (h : cyclic g A.c a b) : False := by
    obtain ⟨i,rfl,rfl⟩ := T.centerFace h
    exact hn _ h
  have e := flux A.disk (fun e => A.jump e.1 e.2) (fun i j _ _ => A.anti i j)
  simp only [A.oneLap] at e
  apply (show 0 < 2*π by positivity).not_ge
  rw [← e]
  apply sum_nonpos
  rintro ⟨a,b,c⟩ m
  have h : cyclic g a b c := .inl m
  by_cases u : a ∈ A.D.B
  · exact (A.common h u).le
  by_cases v : b ∈ A.D.B
  · linarith only [A.common (rot h) v]
  by_cases w : c ∈ A.D.B
  · linarith only [A.common (rot (rot h)) w]
  obtain ⟨i,rfl⟩ := T.inner u (by intro t;subst a;exact n h)
  obtain ⟨j,rfl⟩ := T.inner v (by intro t;subst b;exact n (rot h))
  obtain ⟨k,rfl⟩ := T.inner w (by intro t;subst c;exact n (rot (rot h)))
  exact (T.noTriangle _ _ _ h).elim

theorem fan (i) : cyclic g A.c (T.q i) (T.q (i+1)) := by
  obtain ⟨j,h⟩ := T.someFan
  have p (k : I) : cyclic g A.c (T.q (j+k)) (T.q (j+k+1)) := by
    induction k using Fin.induction with
    | zero => simpa using h
    | succ k ih =>
      obtain ⟨a,m⟩ := back A (rot (rot ih)) (.inr A.inside)
      obtain ⟨l,e,f⟩ := T.centerFace m
      have d : k.succ=(k.castSucc:I)+1 := by apply Fin.ext;rw [Fin.val_add];simp;omega
      rw [d,← add_assoc,T.iq e,← f]
      rwa [e] at m
  simpa using p (i-j)
end
end DiskCover.TwentyTwo.Annulus.Band.Ring
