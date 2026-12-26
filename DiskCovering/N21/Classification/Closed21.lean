import DiskCovering.N21.Classification.Debt21
import DiskCovering.N21.Classification.Six21
import DiskCovering.N11.Classification.Unique

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Finset Real Winding
variable {n : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}

-- A directed surface need not have been constructed by Disk. Its boundary
-- sum still vanishes if each interior side is paired exactly once.
def Surface (g : Mesh n) : Prop :=
  UniqueSides g.f ∧ g.b ⊆ g.f.biUnion sides ∧
  (∀ e ∈ g.f.biUnion sides, e.swap ∈ g.f.biUnion sides ↔ e ∉ g.b) ∧
  ∀ x ∈ g.f, x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1

theorem cancellation (ok : Surface g) (F : Fin n → Fin n → ℝ)
    (neg : ∀ i j, F i j = - F j i)
    (tri : ∀ x ∈ g.f, F x.1 x.2.1 + F x.2.1 x.2.2 = F x.1 x.2.2) :
    ∑ e ∈ g.b, F e.1 e.2 = 0 := by
  let E := g.f.biUnion sides
  let H := fun e : Pair n => F e.1 e.2
  have dis : (↑g.f : Set (Face n)).PairwiseDisjoint sides := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun e a b => ne (ok.1 x hx y hy e (sides_mem.mp a) (sides_mem.mp b))
  have all : ∑ e ∈ E, H e = 0 := by
    unfold E
    rw [sum_biUnion dis]
    apply sum_eq_zero
    rintro ⟨i,j,k⟩ m
    obtain ⟨a,b,c⟩ := ok.2.2.2 _ m
    have t := tri _ m
    dsimp at a b c t
    simp [sides,H,a,b,c,Ne.symm a,Ne.symm c]
    linarith [neg i k]
  have rev (e : Pair n) (m : e ∈ E \ g.b) : e.swap ∈ E \ g.b := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    have h := (ok.2.2.1 e a).mpr b
    exact mem_sdiff.mpr ⟨h,(ok.2.2.1 _ h).mp (by rw [Prod.swap_swap]; exact a)⟩
  have zero : ∑ e ∈ E \ g.b, H e = -(∑ e ∈ E \ g.b, H e) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun e _ => e.swap) rev ?_ ?_ ?_
    · intro e _ f _ eq
      simpa using congrArg Prod.swap eq
    · exact fun e m => ⟨_,rev e m,Prod.swap_swap e⟩
    exact fun e _ => neg _ _
  have h := sum_sdiff ok.2.1 (f:=H)
  change ∑ e ∈ g.b, H e = 0
  unfold E at all zero
  linarith

theorem closed_covers (ok : Surface g) (w : Witness g z s) : Covers z s := by
  intro p hp
  by_contra! miss
  let A := fun i => angle (z i-p)
  have tri : ∀ x ∈ g.f, delta (A x.1) (A x.2.1) + delta (A x.2.1) (A x.2.2) =
      delta (A x.1) (A x.2.2) := by
    rintro ⟨i,j,k⟩ h
    obtain ⟨x,_,u,v,r⟩ := w.2 _ h
    have a := shifted_hit (miss i) u
    have b := shifted_hit (miss j) v
    have c := shifted_hit (miss k) r
    dsimp only [A]
    rw [local_delta a b,local_delta b c,local_delta a c]
    ring
  have zero := cancellation ok (fun i j => delta (A i) (A j))
    (by intros; unfold delta; ring) tri
  obtain ⟨l,hl,u,θ,close,wrap,inj,edges,arcs⟩ := w.1
  have start (i) (hi : i ≤ l) : d (Plantri.pt (θ i)) (z (u i)) ≤ s := by
    rcases hi.eq_or_lt with rfl|hi
    · rw [close,wrap,DiskCover.Plantri.wrap]
      exact (arcs 0 (by omega)).2 _ ⟨le_rfl,(arcs 0 (by omega)).1⟩
    exact (arcs i hi).2 _ ⟨le_rfl,(arcs i hi).1⟩

  let G := fun i => θ i + Winding.turn (A (u i) - θ i)
  have step (i : ℕ) (hi : i < l) :
      delta (A (u i)) (A (u (i+1))) = G (i+1) - G i := by
    obtain ⟨ord,h⟩ := arcs i hi
    have along := arc_offset (c := A (u i)) ord
      (fun x m => (Winding.offset hp (miss _) (h x m)).1)
    have a := shifted_hit (miss _) (show d (Plantri.pt (θ (i+1))) _ ≤ s from h _ ⟨ord,le_rfl⟩)
    have b := shifted_hit (miss _) (start _ hi)
    have c := Winding.radial hp (miss _) (start _ hi)
    unfold G A at *
    rw [local_delta a b]
    linarith only [along,diff c a,diff c b]
  have eq : G l - G 0 = 0 := by
    rw [← sum_range_sub G,← zero]
    refine sum_bij (fun i _ => (u i,u (i+1))) ?_ ?_ ?_ ?_
    · exact fun i hi => (edges _).mpr ⟨i,mem_range.mp hi,rfl⟩
    · exact fun i hi j hj e => inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst e)
    · intro x m
      obtain ⟨i,h,rfl⟩ := (edges _).mp m
      exact ⟨i,mem_range.mpr h,rfl⟩
    exact fun i hi => (step _ (mem_range.mp hi)).symm
  have endpos := Winding.offset hp (miss _) (start l le_rfl)
  have init := Winding.offset hp (miss _) (start 0 (by omega))
  unfold G A at eq
  rw [close] at eq endpos
  linarith

#print axioms closed_covers
end DiskCover.TwentyOne

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Finset
variable {n : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ}

def used (g : Mesh n) := (g.f.biUnion sides).image Prod.fst

theorem used_bound (ok : Surface g) (w : Witness g z s) (lt : s < limit) :
    g.b.card + 7 ≤ (used g).card := by
  classical
  let B := g.b.image Prod.fst
  have inc : B ⊆ used g := image_mono Prod.fst ok.2.1
  let y : Layout n := fun i => if i ∈ used g then z i else (1,0)
  have eq (i) (m : i ∈ used g) : y i = z i := ite_eq_left m
  have wy : Witness g y s := by
    constructor
    · obtain ⟨l,h,u,t,c,p,i,e,a⟩ := w.1
      refine ⟨l,h,u,t,c,p,i,e,?_⟩
      intro j hj
      have m : u j ∈ B := mem_image.mpr ⟨_,(e _).mpr ⟨j,hj,rfl⟩,rfl⟩
      rw [eq _ (inc m)]
      exact a j hj
    rintro ⟨i,j,k⟩ m
    have hit {a b} (s : sideOf (a,b) (i,j,k)) : y a = z a :=
      eq _ (mem_image.mpr ⟨_,mem_biUnion.mpr ⟨_,m,sides_mem.mpr s⟩,rfl⟩)
    have u := hit (a:=i) (b:=j) (.inl rfl)
    have v := hit (a:=j) (b:=k) (.inr (.inl rfl))
    have q := hit (a:=k) (b:=i) (.inr (.inr rfl))
    simpa only [meet,u,v,q] using w.2 _ m
  have cov := closed_covers ok wy
  obtain ⟨hb,card⟩ := rimOwners wy
  have outer : Outer y s (B ∪ (used g)ᶜ) := by
    constructor
    · intro p hp
      obtain ⟨i,m,a⟩ := hb.1 p hp
      exact ⟨i,mem_union_left _ m,a⟩
    intro i m
    rcases mem_union.mp m with h|h
    · exact hb.2 _ h
    obtain ⟨_,v⟩ := cov (0,0) (by simp [D,sq])
    have pos := le_trans (by unfold d; positivity) v
    refine ⟨(1,0),by norm_num [sq],?_⟩
    simp [y,mem_compl.mp h,d,pos]
  have a := (rim_range cov outer lt).2
  have dis : Disjoint B (used g)ᶜ := disjoint_left.mpr fun _ m h => mem_compl.mp h (inc m)
  change B.card = _ at card
  rw [card_union_of_disjoint dis,card_compl,Fintype.card_fin,card] at a
  omega

instance (h : Mesh n) : Decidable (Surface h) := by
  unfold Surface UniqueSides
  repeat apply instDecidableAnd

def enough (R : List (Pair n)) (A : Pack n) := decide
  (Surface (mesh R A) → R.toFinset.card + 7 ≤ (used (mesh R A)).card)

theorem enough_ok {R : List (Pair n)} (w : Witness g z s) (lt : s < limit)
    (b : g.b = R.toFinset) (A : Pack n) (sub : A ⊆ g.f) : enough R A = true := by
  rw [enough,decide_eq_true_eq]
  intro ok
  have m : Witness (mesh R A) z s := by
    refine ⟨?_,fun x h => w.2 _ (sub h)⟩
    simpa only [boundary,mesh,b] using w.1
  exact used_bound ok m lt

#print axioms used_bound
#print axioms enough_ok
end DiskCover.TwentyOne
