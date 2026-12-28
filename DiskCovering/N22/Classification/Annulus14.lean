import DiskCovering.N22.Classification.Center14
import DiskCovering.N22.Classification.Circuit22

namespace DiskCover.TwentyTwo.Annulus
open Real Plantri Plantri.FixedRim Finset Polar Polar.Center Winding
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

structure Band (g : Mesh 22) (z : Layout 22) (s : ℝ) where
  disk : Disk g
  wit : Witness g z s
  lt : s < cutoff
  D : Polar.Data R
  eq : D.B = g.b.image Prod.fst
  card : D.B.card = 14
  xy : ∀ i, D.r i*cos (D.φ i) = R*(z i).1 ∧ D.r i*sin (D.φ i) = R*(z i).2
  c : Label
  inside : c ∉ D.B
  norm : D.r c < 0.94
  far : ∀ j, j ≠ c → 1.06 < D.r j
  alone : ∀ j ∈ D.B, ¬edge g c j
  u : ℕ → Label
  θ : ℕ → ℝ
  wrap : u 14 = u 0
  lap : θ 14 = θ 0+2*π
  inj : ∀ i < 14, ∀ j < 14, u i=u j → i=j
  edges : ∀ e, e ∈ g.b ↔ ∃ i < 14, e=(u i,u (i+1))
  arcs : Arcs z s 14 u θ

theorem bandExists (disk : Disk g) (w : Witness g z s) (lt : s < cutoff)
    (b : g.b.card = 14) : Nonempty (Band g z s) := by
  obtain ⟨D,eq,xy,c,n,p,t,h⟩ := isolated disk w lt b
  obtain ⟨l,_,u,θ,wrap,lap,inj,ed,ar⟩ := w.1
  have im : g.b = (range l).image (fun i => (u i,u (i+1))) := by
    ext e
    simp only [ed,mem_image,mem_range,eq_comm]
  have el : l = 14 := by
    rw [im,card_image_of_injOn,card_range] at b
    · exact b
    · exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
  subst l
  have card : D.B.card = 14 := by rw [eq,(TwentyOne.rimOwners w).2,b]
  exact ⟨disk,w,lt,D,eq,card,xy,c,n,p,t,h,u,θ,wrap,lap,inj,ed,ar⟩

def cyclic (g : Mesh 22) (a b c : Label) :=
  (a,b,c) ∈ g.f ∨ (b,c,a) ∈ g.f ∨ (c,a,b) ∈ g.f

theorem near {a b c : Label} (w : Witness g z s) (m : cyclic g a b c) :
    ∃ p ∈ DiskCover.D, d p (z a) ≤ s ∧ d p (z b) ≤ s ∧ d p (z c) ≤ s := by
  rcases m with t|t|t
  · exact w.2 _ t
  · obtain ⟨p,h,u,v,r⟩ := w.2 _ t
    exact ⟨p,h,r,u,v⟩
  obtain ⟨p,h,u,v,r⟩ := w.2 _ t
  exact ⟨p,h,v,r,u⟩

theorem fromHit {t d x : ℝ} (u : 1 ≤ t) (v : 0 ≤ d) (h : Polar.Hit t d ( -x)) :
    0 < cos x := by
  by_contra! e
  unfold Polar.Hit at h
  rw [cos_neg] at h
  nlinarith only [h,u,sq_nonneg d,mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*t*d from mul_nonneg (by linarith) v) e]

namespace Band
variable (A : Band g z s)
def jump (a b : Label) := Winding.delta (A.D.φ a) (A.D.φ b)
def belt := A.D.Bᶜ.erase A.c
def link (i j : Label) := i ∉ A.D.B ∧ j ∉ A.D.B ∧ ∃ o ∈ A.D.B, cyclic g o j i

theorem seven : A.belt.card = 7 := by
  rw [belt,card_erase_of_mem (mem_compl.mpr A.inside),card_compl,A.card]
  decide

theorem ends (a b : Label) (m : A.link a b) : a ∈ A.belt ∧ b ∈ A.belt := by
  obtain ⟨u,v,o,h,t⟩ := m
  have e : edge g a o ∧ edge g b o := by
    rcases t with t|t|t <;> exact ⟨⟨_,t,by simp,by simp⟩,⟨_,t,by simp,by simp⟩⟩
  exact ⟨mem_erase.mpr ⟨fun p => A.alone o h (p ▸ e.1),mem_compl.mpr u⟩,
    mem_erase.mpr ⟨fun p => A.alone o h (p ▸ e.2),mem_compl.mpr v⟩⟩

theorem scaled {t x : ℝ} {p : P} {i} (a : t*cos x = R*p.1) (b : t*sin x = R*p.2)
    (h : d p (z i) ≤ s) : Polar.Hit t (A.D.r i) (x-A.D.φ i) := by
  apply polarHit (p:=z i) (A.xy i).1 (A.xy i).2
  rw [a,b]
  exact Polar.scaled (by norm_num [R])
    (by have k := A.lt; unfold cutoff at k; unfold R; linarith) h

theorem tightFace {a b c : Label} (m : cyclic g a b c) (_ha : a ∈ A.D.B) :
    ∃ t x : ℝ, A.D.r a - 1 ≤ t ∧ t ≤ R ∧
      Polar.Hit t (A.D.r a) (x-A.D.φ a) ∧
      Polar.Hit t (A.D.r b) (x-A.D.φ b) ∧
      Polar.Hit t (A.D.r c) (x-A.D.φ c) := by
  obtain ⟨p,u,v,w,k⟩ := near A.wit m
  obtain ⟨t,x,y,_,_,l,r⟩ := liftPolar p R 0 (by norm_num [R])
  have h := A.scaled l r v
  have e : t ≤ R := by
    have g : R^2*(p.1^2+p.2^2) ≤ R^2 := mul_le_of_le_one_right (sq_nonneg R) u
    have f : t^2 ≤ R^2 := by
      linarith only [g,congrArg (·^2) l,congrArg (·^2) r,congrArg (t^2 * ·) (cos_sq_add_sin_sq x)]
    unfold R at *
    nlinarith
  exact ⟨t,x,(Polar.radial y (A.D.pos _) h).2.le,e,h,A.scaled l r w,A.scaled l r k⟩

theorem common {a b c : Label} (m : cyclic g a b c) (ha : a ∈ A.D.B) :
    A.jump a b+A.jump b c+A.jump c a = 0 := by
  obtain ⟨t,x,u,_,h,i,j⟩ := A.tightFace m ha
  have co (k) (hit : Polar.Hit t (A.D.r k) (x-A.D.φ k)) : 0 < cos (A.D.φ k-x) :=
    fromHit (by linarith [outer A.D a ha] : 1 ≤ t) (A.D.pos k) (by rwa [neg_sub])
  unfold jump
  rw [local_delta (co _ h) (co _ i),local_delta (co _ i) (co _ j),local_delta (co _ j) (co _ h)]
  ring
end Band
end
end DiskCover.TwentyTwo.Annulus
