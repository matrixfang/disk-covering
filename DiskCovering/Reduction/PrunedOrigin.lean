import DiskCovering.Reduction.PrunedRim
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace DiskCover.Plantri
open Finset Real
noncomputable section
variable {n : ℕ} {g : Mesh n} {s t : ℝ} {z : Layout n}
namespace Winding

-- A closed edge increment on a triangulated disk integrates on the rim.
theorem potential (W : Fin n → Fin n → ℝ) (rev : ∀ i j, W i j = -W j i)
    (ok : Disk g)
    (tri : ∀ x ∈ g.f, W x.1 x.2.1 + W x.2.1 x.2.2 = W x.1 x.2.2) :
    ∃ F : Fin n → ℝ, ∀ i j, (i,j) ∈ g.b → W i j = F j - F i := by
  induction ok with
  | tri i j k _ _ _ =>
    have q : W i j + W j k = W i k := tri (i,j,k) (by simp)
    refine ⟨W i, ?_⟩
    intro a b m
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at m
    have ii := rev i i
    have ik := rev i k
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  | @ear g i j a d e new ih =>
    obtain ⟨F,p⟩ := ih fun x m => tri x (mem_insert_of_mem m)
    have q : W j i + W i a = W j a := tri (j,i,a) (mem_insert_self ..)
    have ne (b) (m : b ∈ g.v) : b ≠ a := by rintro rfl; exact new m
    obtain ⟨u,v⟩ := (incidence d).2.2 _ e
    refine ⟨fun b => if b = a then F i + W i a else F b,?_⟩
    intro x y m
    rcases mem_insert.mp m with h|m
    · cases h
      simp [ne i u]
    rcases mem_insert.mp m with h|m
    · cases h
      simp [ne j v]
      linarith [rev j i,rev j a,p i j e]
    obtain ⟨hx,hy⟩ := (incidence d).2.2 _ (mem_of_mem_erase m)
    simp only [ite_eq_right (ne x hx),ite_eq_right (ne y hy)]
    exact p x y (mem_of_mem_erase m)
  | @join g i j k _ e f _ _ ih =>
    obtain ⟨F,p⟩ := ih fun x m => tri x (mem_insert_of_mem m)
    have q : W k j + W j i = W k i := tri (k,j,i) (mem_insert_self ..)
    refine ⟨F,?_⟩
    intro x y m
    rcases mem_insert.mp m with h|m
    · cases h
      linarith [rev k j,rev j i,rev k i,p i j e,p j k f]
    exact p x y (mem_of_mem_erase (mem_of_mem_erase m))
  | @refineFace g i j k a _ _ _ ih =>
    apply ih
    intro x m
    by_cases e : x = (i,j,k)
    · subst x
      have p : W i j + W j a = W i a := tri (i,j,a) (by simp [split])
      have q : W j k + W k a = W j a := tri (j,k,a) (by simp [split])
      have r : W k i + W i a = W k a := tri (k,i,a) (by simp [split])
      change W i j + W j k = W i k
      linarith [rev i k]
    exact tri x (by simp [split,e,m])

def turn (a : ℝ) := a - (existsUnique_sub_zsmul_mem_Ico
  (by positivity : 0 < 2*π) a (-π)).choose • (2*π)

theorem spec (a : ℝ) : ∃ k : ℤ, turn a = a - k • (2*π) ∧ -π ≤ turn a ∧ turn a < π := by
  have h := (existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) a (-π)).choose_spec.1
  change turn a ∈ Set.Ico (-π) (-π + 2*π) at h
  rw [show -π + 2*π = π by ring] at h
  exact ⟨_,rfl,h⟩

theorem unique {a x : ℝ} (lo : -π < x) (hi : x < π)
    (k : ℤ) (e : x = a - k • (2*π)) : turn a = x := by
  obtain ⟨l,q,u,v⟩ := spec a
  have h := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) a (-π)
  rw [show -π + 2*π = π by ring] at h
  have kl := h.unique (y₁ := l) (y₂ := k) (by rw [← q]; exact ⟨u,v⟩)
    (by rw [← e]; exact ⟨lo.le,hi⟩)
  rw [q,kl,e]

def angle (p : P) := Complex.arg ⟨p.1,p.2⟩

theorem acute {p q : P} (pos : 0 < dot p q) : 0 < cos (angle p - angle q) := by
  let a : ℂ := ⟨p.1,p.2⟩
  let b : ℂ := ⟨q.1,q.2⟩
  change 0 < a.re*b.re + a.im*b.im at pos
  have ha : a ≠ 0 := by intro e; rw [e] at pos; simp at pos
  have hb : b ≠ 0 := by intro e; rw [e] at pos; simp at pos
  change 0 < cos (a.arg - b.arg)
  rw [cos_sub,Complex.cos_arg ha,Complex.cos_arg hb,Complex.sin_arg,Complex.sin_arg,
    div_mul_div_comm,div_mul_div_comm,← add_div]
  exact div_pos pos (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))

theorem small {a : ℝ} (pos : 0 < cos a) : -π/2 < turn a ∧ turn a < π/2 := by
  obtain ⟨k,e,u,v⟩ := spec a
  have p : 0 < cos (turn a) := by rw [e,zsmul_eq_mul,cos_sub_int_mul_two_pi]; exact pos
  constructor
  · by_contra! h
    rw [← cos_neg] at p
    exact p.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
  · by_contra! h
    exact p.not_ge (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos]))

def delta (a b : ℝ) := (turn (b-a) - turn (a-b))/2

theorem diff {a b c : ℝ} (p : 0 < cos (a-c)) (q : 0 < cos (b-c)) :
    turn (b-a) = turn (b-c) - turn (a-c) := by
  obtain ⟨j,e,_⟩ := spec (a-c)
  obtain ⟨k,f,_⟩ := spec (b-c)
  obtain ⟨u,v⟩ := small p
  obtain ⟨x,y⟩ := small q
  apply unique (by linarith) (by linarith) (k-j)
  rw [e,f,sub_smul]; ring

theorem local_delta {a b c : ℝ} (p : 0 < cos (a-c)) (q : 0 < cos (b-c)) :
    delta a b = turn (b-c) - turn (a-c) := by
  rw [delta,diff p q,diff q p]; ring

theorem positive {p q : P} (miss : s < d (0,0) p) (hit : d q p ≤ s) : 0 < dot p q := by
  unfold d at *
  unfold dot
  nlinarith [sq_nonneg q.1,sq_nonneg q.2]

theorem on_arc {p : P} {a : ℝ} (miss : s < d (0,0) p) (hit : d (pt a) p ≤ s) :
    0 < cos (angle p - a) := by
  have pos := positive miss hit
  let b : ℂ := ⟨p.1,p.2⟩
  change 0 < b.re*cos a + b.im*sin a at pos
  have hb : b ≠ 0 := by intro e; rw [e] at pos; simp at pos
  change 0 < cos (b.arg - a)
  rw [cos_sub,Complex.cos_arg hb,Complex.sin_arg,div_mul_eq_mul_div,
    div_mul_eq_mul_div,← add_div]
  exact div_pos pos (norm_pos_iff.mpr hb)

theorem short_turn {x : ℝ} (l : -π < x) (h : x < π) : turn x = x :=
  unique l h 0 (by simp)

theorem along {a b c : ℝ} (ord : a ≤ b)
    (hit : ∀ x ∈ Set.Icc a b, 0 < cos (c-x)) :
    turn (c-a) - turn (c-b) = b-a := by
  have p := hit a ⟨le_rfl,ord⟩
  have q := hit b ⟨ord,le_rfl⟩
  have len : b < a + π := by
    by_contra! h
    have r := hit (a+π) ⟨by linarith [pi_pos],h⟩
    rw [← sub_sub,cos_sub_pi] at r
    linarith
  have x := small p
  have y := small q
  obtain ⟨j,e,_⟩ := spec (c-a)
  obtain ⟨k,f,_⟩ := spec (c-b)
  have eq : turn (b-a) = turn (c-a) - turn (c-b) := by
    apply unique (by linarith) (by linarith) (j-k)
    rw [e,f,sub_smul]; ring
  exact eq.symm.trans (short_turn (by linarith [pi_pos]) (by linarith))

theorem lap (w : Witness g z s) (miss : ∀ i, s < d (0,0) (z i))
    (F : Fin n → ℝ)
    (pot : ∀ i j, (i,j) ∈ g.b → delta (angle (z i)) (angle (z j)) = F j - F i) :
    False := by
  obtain ⟨l,hl,u,θ,close,wrap,_,edges,arcs⟩ := w.1
  let A := fun i => angle (z (u i))
  have start (i) (hi : i ≤ l) : 0 < cos (A i - θ i) := by
    rcases hi.eq_or_lt with rfl|hi
    · have h := arcs 0 (by omega)
      unfold A
      rw [close,wrap,← sub_sub,cos_sub_two_pi]
      exact on_arc (miss _) (h.2 _ ⟨le_rfl,h.1⟩)
    have h := arcs i hi
    exact on_arc (miss _) (h.2 _ ⟨le_rfl,h.1⟩)
  have walk (i) (hi : i ≤ l) :
      F (u i) - F (u 0) = θ i - θ 0 + turn (A i - θ i) - turn (A 0 - θ 0) := by
    induction i with
    | zero => ring
    | succ i ih =>
      obtain ⟨ord,h⟩ := arcs i hi
      have pos : ∀ x ∈ Set.Icc (θ i) (θ (i+1)), 0 < cos (A i - x) :=
        fun x m => on_arc (miss _) (h x m)
      have e : delta (A i) (A (i+1)) = F (u (i+1)) - F (u i) :=
        pot _ _ ((edges _).mpr ⟨i,hi,rfl⟩)
      rw [local_delta (pos _ ⟨ord,le_rfl⟩) (start _ hi)] at e
      linarith only [e,along ord pos,ih (by omega)]
  have eq := walk l le_rfl
  have endpos := small (start l le_rfl)
  have first := small (start 0 (by omega))
  rw [close] at eq
  linarith [pi_pos]

end Winding
open Winding

theorem witness_origin (ok : Disk g) (w : Witness g z s) : ∃ i, d (0,0) (z i) ≤ s := by
  by_contra! miss
  apply Exists.elim (potential (fun i j => delta (angle (z i)) (angle (z j)))
    (by intros; unfold delta; ring) ok ?_) (lap w miss)
  rintro ⟨i,j,k⟩ h
  obtain ⟨p,_,x,y,u⟩ := w.2 _ h
  have a := acute (positive (miss i) x)
  have b := acute (positive (miss j) y)
  have c := acute (positive (miss k) u)
  dsimp only
  rw [local_delta a b,local_delta b c,local_delta a c]
  ring

-- A disk of diameter less than one cannot contain both the origin and
-- even the initial point of a responsibility arc of length zero.
theorem rim_lt_sites (ok : Disk g) (w : Witness g z s) (lt : s < 1/4) :
    g.b.card < n := by
  obtain ⟨a,ha⟩ := witness_origin ok w
  obtain ⟨l,_,u,θ,_,_,inj,edges,arcs⟩ := w.1
  have bound : g.b.card ≤ (univ.erase a).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := (edges x).mp hx
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      change u i ≠ a
      intro e
      have h : d (pt (θ i)) (z (u i)) ≤ s := (arcs i hi).2 _ ⟨le_rfl,(arcs i hi).1⟩
      rw [e] at h
      have unit := onCircle (θ i)
      unfold sq at unit
      unfold d at ha h
      nlinarith only [unit,lt,ha,h,sq_nonneg ((pt (θ i)).1-2*(z a).1),
        sq_nonneg ((pt (θ i)).2-2*(z a).2)]
    · intro x hx y hy eq
      obtain ⟨i,hi,rfl⟩ := (edges _).mp hx
      obtain ⟨j,hj,rfl⟩ := (edges _).mp hy
      rw [inj i hi j hj eq]
  simpa using bound.trans_lt (card_erase_lt_of_mem (mem_univ a))

theorem rim_bounds {m : ℕ} {α : ℝ} (ok : Disk g) (le : t ≤ 1/4)
    (angle : 0 < α) (total : (m : ℝ)*α ≤ 2*π)
    (chord : 4*t ≤ 2 - 2*cos α) (w : FeasibleBelow t g) :
    m < g.b.card ∧ g.b.card < n := by
  refine ⟨rim_required angle total chord w,?_⟩
  obtain ⟨_,_,lt,h⟩ := w
  exact rim_lt_sites ok h (lt.trans_le le)

theorem Same.rim_eq {h : Mesh n} (e : Same g h) : g.b.card = h.b.card := by
  have aux {k : Mesh n} {σ} (r : Relabel g k σ) : g.b.card = k.b.card := by
    apply card_bij (fun x _ => (σ x.1,σ x.2))
    · exact fun _ m => (r.1 _ _).mpr m
    · exact fun _ _ _ _ eq => Prod.ext (σ.injective (congrArg Prod.fst eq))
        (σ.injective (congrArg Prod.snd eq))
    · rintro ⟨x,y⟩ m
      obtain ⟨i,rfl⟩ := σ.surjective x
      obtain ⟨j,rfl⟩ := σ.surjective y
      exact ⟨(i,j),(r.1 _ _).mp m,rfl⟩
  obtain ⟨_,r|r⟩ := e
  · exact aux r
  exact (aux r).trans (card_image_of_injective _ Prod.swap_injective)

-- Filter final representatives only. A join can remove a boundary vertex.
theorem PrunedSafe.restrict_rim {cat : Finset (Mesh n)} {a b c : Fin n}
    {m : ℕ} {α : ℝ} (root : PrunedSafe cat t (seedTri a b c))
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (le : t ≤ 1/4)
    (angle : 0 < α) (total : (m : ℝ)*α ≤ 2*π) (chord : 4*t ≤ 2 - 2*cos α) :
    PrunedSafe (cat.filter fun h => m < h.b.card ∧ h.b.card < n) t (seedTri a b c) := by
  apply (pruned_iff ab bc ca).mpr
  intro g d full w
  obtain ⟨h,u,e⟩ := pruned_complete ab bc ca root g d full w
  have bnd := rim_bounds d le angle total chord w
  rw [e.rim_eq] at bnd
  exact ⟨h,mem_filter.mpr ⟨u,bnd⟩,e⟩

#print axioms witness_origin
#print axioms rim_lt_sites
#print axioms rim_bounds
#print axioms PrunedSafe.restrict_rim
end
end DiskCover.Plantri
