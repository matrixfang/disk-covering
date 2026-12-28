import DiskCovering.N22.Classification.Local13
import DiskCovering.N22.Classification.Flux22

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 1600000
abbrev V := Fin 22
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

structure Band (g : Mesh 22) (z : Layout 22) (s : ℝ) where
  disk : Disk g
  wit : Witness g z s
  lt : s < cutoff
  card : g.b.card = 13
  u : ℕ → V
  θ : ℕ → ℝ
  wrap : u 13 = u 0
  lap : θ 13 = θ 0 + 2*π
  inj : ∀ i < 13, ∀ j < 13, u i = u j → i=j
  edges : ∀ e, e ∈ g.b ↔ ∃ i < 13, e = (u i,u (i+1))
  arcs : Arcs z s 13 u θ

theorem bandExists (disk : Disk g) (w : Witness g z s) (lt : s < cutoff)
    (b : g.b.card = 13) : Nonempty (Band g z s) := by
  obtain ⟨l,_,u,θ,wrap,lap,inj,ed,ar⟩ := w.1
  have im : g.b = (range l).image (fun i => (u i,u (i+1))) := by
    ext e
    simp only [ed,mem_image,mem_range,eq_comm]
  have eq : l = 13 := by
    rw [im,card_image_of_injOn,card_range] at b
    · exact b
    · exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
  subst l
  exact ⟨disk,w,lt,b,u,θ,wrap,lap,inj,ed,ar⟩

namespace Band
variable (A : Band g z s)
def key (i : ℕ) := (A.u i,A.u (i+1))
def idx := Function.invFunOn A.key (↑(range 13))
def turn (e : Pair 22) := Plantri.pt (A.θ (A.idx e+1))

theorem index (i : ℕ) (h : i < 13) : A.idx (A.key i) = i := by
  have p : Set.InjOn A.key (↑(range 13)) :=
    fun i hi j hj e => A.inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
  exact p.leftInvOn_invFunOn (mem_range.mpr h)

theorem rimSum (F : Pair 22 → ℝ) :
    ∑ e ∈ g.b, F e = ∑ i ∈ range 13, F (A.key i) := by
  have im : g.b = (range 13).image A.key := by
    ext e
    simp only [A.edges,mem_image,mem_range,key,eq_comm]
  rw [im,sum_image]
  exact fun i hi j hj e => A.inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)

theorem next (i : ℕ) (hi : i < 13) :
    ∃ j < 13, A.u (i+1) = A.u j ∧ (j=i+1 ∨ j=0 ∧ i=12) := by
  by_cases h : i=12
  · subst i
    exact ⟨0,by decide,A.wrap,Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨i+1,by omega,rfl,Or.inl rfl⟩

include A in
theorem noTwo {a b c : V} (ab : (a,b) ∈ g.b) (bc : (b,c) ∈ g.b)
    (ac : edge g a c) : False := by
  obtain ⟨i,hi,eq⟩ := (A.edges _).mp ab
  obtain ⟨j,hj,eq'⟩ := (A.edges _).mp bc
  obtain ⟨k,hk,w,t⟩ := A.next j hj
  obtain ⟨l,hl,w',t'⟩ := A.next k hk
  obtain ⟨m,hm,w'',t''⟩ := A.next i hi
  have ij : m=j := A.inj m hm j hj (by rw [← w'']; exact (congrArg Prod.snd eq).symm.trans (congrArg Prod.fst eq'))
  have p := noChord13 A.card ⟨z,s,A.lt,A.wit⟩ (a,b) ab (A.key k)
    ((A.edges _).mpr ⟨k,hk,rfl⟩)
  obtain ⟨ea,eb⟩ := Prod.mk.inj eq
  obtain ⟨_,ec⟩ := Prod.mk.inj eq'
  simp only [key,ea,eb,w''] at p
  rw [ea,ec,w] at ac
  rcases p with p|p|p|p
  · have := A.inj i hi k hk p
    omega
  · have := A.inj m hm k hk p
    omega
  · have := A.inj l hl i hi (w'.symm.trans p)
    omega
  exact p ac

include A in
theorem scaled {p q : P} (h : d p q ≤ s) : d (zoom p) (zoom q) ≤ 1 := by
  apply (Polar.scaled (p:=p) (c:=q) (R:=size) (by norm_num [size]) _ h).le
  have t := A.lt
  unfold cutoff at t
  unfold size
  linarith

theorem ends (i) (hi : i < 13) :
    d (zoom (Plantri.pt (A.θ i))) (zoom (z (A.u i))) ≤ 1 ∧
    d (zoom (Plantri.pt (A.θ (i+1)))) (zoom (z (A.u i))) ≤ 1 := by
  obtain ⟨u,v⟩ := A.arcs i hi
  exact ⟨A.scaled (v _ ⟨le_rfl,u⟩),A.scaled (v _ ⟨u,le_rfl⟩)⟩

theorem contact {a b : V} (m : (a,b) ∈ g.b) :
    d (zoom (A.turn (a,b))) (zoom (z a)) ≤ 1 ∧
    d (zoom (A.turn (a,b))) (zoom (z b)) ≤ 1 := by
  obtain ⟨i,hi,h⟩ := (A.edges _).mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have t : A.turn (A.key i) = Plantri.pt (A.θ (i+1)) := by unfold turn; rw [A.index i hi]
  unfold key at t
  rw [t]
  refine ⟨(A.ends i hi).2,?_⟩
  by_cases v : i=12
  · subst i
    have p : Plantri.pt (A.θ 13) = Plantri.pt (A.θ 0) := by simp [Plantri.pt,A.lap]
    change d (zoom (Plantri.pt (A.θ 13))) (zoom (z (A.u 13))) ≤ 1
    rw [p,A.wrap]
    exact (A.ends 0 (by decide)).1
  exact (A.ends (i+1) (by omega)).1
end Band
end
end DiskCover.TwentyTwo.Area13
