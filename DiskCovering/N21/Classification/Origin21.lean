import DiskCovering.N21.Classification.Bridge21
import DiskCovering.Optimization.CosineBounds
import DiskCovering.Reduction.SpanGenerate
import DiskCovering.Combinatorics.FaceClosure

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Plantri.Grid Real Finset
noncomputable section
def limit : ℝ := (131423/500000:ℝ)^2
def cap : ℝ := 847000*Grid.unit

theorem upperCos (n : ℤ) (hn : |n| ≤ 15000000) (a : ℤ)
    (chk : (C n + E)*100000 ≤ a*S) : cos (n*Grid.unit) ≤ a/100000 := by
  have h := (abs_le.mp (approx n hn)).1
  have c : ((C n:ℝ)+E)*100000 ≤ a*(S:ℝ) := by exact_mod_cast chk
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S])
  linarith

theorem span : SpanBound limit cap 9 := by
  refine ⟨by unfold cap Grid.unit; positivity,?_,?_,?_⟩
  · have h := upperCos 847000 (by decide) 86180 (by decide +kernel)
    norm_num at h
    unfold limit cap
    linarith
  · norm_num [cap,Grid.unit]; linarith [pi_pos]
  have h := upperCos 7623000 (by decide) 10000 (by decide +kernel)
  norm_num at h
  norm_num [limit,cap]
  rw [← mul_assoc]; norm_num
  linarith

def stages21 := (Icc 12 15).biUnion (fun l => layer 21 l 9)

private theorem member (l : ℕ) (h : Mesh 21) (a : 12 ≤ l) (b : l ≤ 15) (m : h ∈ layer 21 l 9) :
    h ∈ stages21 := by
  unfold stages21
  rw [Finset.mem_biUnion]
  exact ⟨l,mem_Icc.mpr ⟨a,b⟩,m⟩

attribute [local irreducible] stages21 FixedRim.layer

theorem start {t : ℝ} (le : t ≤ limit) : ImprovementPreserved stages21 t := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [limit])))
  obtain ⟨hb,e⟩ := rimOwners w
  have b := bounds (witness_covers d w) hb (lt.trans_le le)
  rw [e] at b
  obtain ⟨h,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le le,w⟩ span (by omega) (by omega)
  have a : h ∈ stages21 := by
    apply TwentyOne.member g.b.card h b.1 _ m
    omega
  have f : FeasibleBelow t h := eq.dominates.below ⟨z,s,lt,w⟩
  exact Exists.intro h (And.intro a f)

theorem twoGap : 36*limit ≤ 2-2*cos (8*cap) := by
  have h := upperCos 6776000 (by decide) (-40000) (by decide +kernel)
  norm_num at h
  unfold limit cap
  rw [← mul_assoc]; norm_num
  linarith

end
end DiskCover.TwentyOne

namespace DiskCover
open Plantri Plantri.FixedRim Real

theorem commonChord {p q t : P} {a b k : ℝ} (hp : sq p = 1) (hq : sq q = 1)
    (u : d p t ≤ a) (v : d q t ≤ a) (h : sq t ≤ b) (hk : 2 ≤ k) :
    d p q ≤ 4 - 2*k + 2*k*a + (k^2-2*k)*b := by
  have pos : 0 ≤ k := by linarith
  have coef : 0 ≤ k^2-2*k := by nlinarith
  have l := mul_le_mul_of_nonneg_left u pos
  have r := mul_le_mul_of_nonneg_left v pos
  have c := mul_le_mul_of_nonneg_left h coef
  unfold sq at hp hq c
  unfold d at l r ⊢
  linarith only [l,r,c,hp,hq,congrArg (k*·) hp,congrArg (k*·) hq,
    sq_nonneg (p.1+q.1-k*t.1),sq_nonneg (p.2+q.2-k*t.2)]

variable {n : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}

def together (A : Finset (Face n)) (v i j : Fin n) : Bool :=
  decide (∃ f ∈ A, v ∈ [f.1,f.2.1,f.2.2] ∧ i ∈ [f.1,f.2.1,f.2.2] ∧ j ∈ [f.1,f.2.1,f.2.2])

theorem common_origin (w : Witness h z s) {v i j : Fin n}
    (c : d (0,0) (z v) ≤ s) {A} (sub : A ⊆ h.f) (m : together A v i j)
    {p q : P} (hp : sq p = 1) (hq : sq q = 1)
    (a : d p (z i) ≤ s) (b : d q (z j) ≤ s) :
    d p q ≤ 4 - 2*(362/100) + (362/100)^2*(4*s) := by
  unfold together at m
  obtain ⟨f,r,hv,hi,hj⟩ := of_decide_eq_true m
  obtain ⟨t,_,x,y,u⟩ := w.2 _ (sub r)
  have hit (l) (hl : l ∈ [f.1,f.2.1,f.2.2]) : d t (z l) ≤ s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> assumption
  have e : sq t ≤ 4*s := by simpa [d,sq] using diameter_sq (hit _ hv) c
  linarith only [commonChord hp hq (diameter_sq a (hit _ hi)) (diameter_sq b (hit _ hj)) e
    (by norm_num : (2:ℝ) ≤ 362/100)]

end DiskCover

namespace DiskCover.TwentyOne
open Plantri Real
variable {n k l r : ℕ} {g : Mesh n} {z : Layout n} {s t α : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem three_rods {p q x y : P} (a : d p x ≤ s) (b : d q y ≤ s)
    (f : d x y ≤ 16*s) : d p q ≤ 36*s := by
  unfold d at *
  linarith only [a,b,f,sq_nonneg (p.1-x.1+q.1-y.1),sq_nonneg (p.2-x.2+q.2-y.2),
    sq_nonneg (2*(p.1-q.1)-3*(x.1-y.1)),sq_nonneg (2*(p.2-q.2)-3*(x.2-y.2))]

-- Generalizes the one-edge argument of PrunedSpan to a common neighbour.
private theorem cos_bound {x y : ℝ} (cap : y ≤ 2*π) (lo : 2*π-y ≤ x) (hi : x ≤ y) :
    cos x ≤ cos y := by
  have h : 0 ≤ 2*π-y := by linarith
  by_cases p : x ≤ π
  · simpa only [cos_two_pi_sub] using cos_le_cos_of_nonneg_of_le_pi h p lo
  simpa only [cos_two_pi_sub] using cos_le_cos_of_nonneg_of_le_pi h (by linarith : 2*π-x ≤ π) (by linarith)

theorem hop_span (bound : SpanBound t α r) (gap : 36*t ≤ 2-2*cos (k*α)) (total : k*α ≤ 2*π) (lt : s < t) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j a b : ℕ} (e : Walk g 2 (u i) (u j))
    (p : d (Plantri.pt (θ a)) (z (u i)) ≤ s) (q : d (Plantri.pt (θ b)) (z (u j)) ≤ s)
    (ab : a ≤ b) (bl : b ≤ l) : k < b-a ∨ k < l-(b-a) := by
  by_contra! no
  have left : (b:ℝ) ≤ k + (a:ℝ) := by exact_mod_cast (show b ≤ k+a by omega)
  have right : (l:ℝ) + a ≤ (k:ℝ) + b := by exact_mod_cast (show l+a ≤ k+b by omega)
  have hi : θ b - θ a ≤ k*α := by
    linarith [span_sum bound lt arcs ab bl,mul_le_mul_of_nonneg_right left bound.pos.le]
  have lo : 2*π-k*α ≤ θ b - θ a := by
    have x := span_sum bound lt arcs (Nat.zero_le a) (ab.trans bl)
    rw [Nat.cast_zero] at x
    linarith [span_sum bound lt arcs bl le_rfl,mul_le_mul_of_nonneg_right right bound.pos.le]
  have h : d (Plantri.pt (θ a)) (Plantri.pt (θ b)) ≤ 36*s := by
    have f := walk_distance w e
    norm_num at f
    exact three_rods p q f
  have eq := chord_length (θ a) (θ b - θ a)
  rw [add_sub_cancel] at eq
  linarith [cos_bound total lo hi,gap]

-- The shorter cyclic index distance d satisfies d + k + 2 ≤ l.
-- At an even antipodal split, use two initial anchors as well.
theorem hop_diagonal (bound : SpanBound t α r) (gap : 36*t ≤ 2-2*cos (k*α)) (total : k*α ≤ 2*π) (lt : s < t) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j : ℕ} (ij : i < j) (jl : j < l) (e : Walk g 2 (u i) (u j))
    (size : l ≤ 2*k) : min (j-i) (l-(j-i)) + k + 2 ≤ l := by
  obtain ⟨oi,ci⟩ := arcs i (by omega)
  obtain ⟨oj,cj⟩ := arcs j jl
  have f := hop_span bound gap total lt w arcs lap (a := i) (b := j+1) e
    (ci _ ⟨le_rfl,oi⟩) (cj _ ⟨oj,le_rfl⟩) (by omega) jl
  have r := hop_span bound gap total lt w arcs lap (a := i+1) (b := j) e
    (ci _ ⟨oi,le_rfl⟩) (cj _ ⟨le_rfl,oj⟩) ij jl.le
  have m := hop_span bound gap total lt w arcs lap (a := i) (b := j) e
    (ci _ ⟨le_rfl,oi⟩) (cj _ ⟨le_rfl,oj⟩) ij.le jl.le
  omega

theorem shared (lt : s < limit) (w : Witness g z s)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    {i j : ℕ} (ij : i < j) (jl : j < l) {v : Fin n}
    (a : edge g (u i) v) (b : edge g v (u j)) (size : l ≤ 15) :
    min (j-i) (l-(j-i)) + 10 ≤ l := by
  apply hop_diagonal (k:=8) span (by norm_num; exact twoGap) _ lt w arcs lap ij jl
    (.cons a (.cons b (.nil _))) (by omega)
  norm_num [cap,Grid.unit]
  linarith [pi_pos]

end DiskCover.TwentyOne

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Real
variable {n l : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}

theorem narrowChord {p q x y : P} (hp : sq p = 1) (hq : sq q = 1)
    (a : d p x ≤ s) (b : d q x ≤ s) (e : d x y ≤ 4*s) (c : d (0,0) y ≤ s) :
    4*d p q + 4 ≤ 65*s := by
  have bound : sq x ≤ 9*s := by
    unfold d at e c
    unfold sq
    linarith only [e,c,sq_nonneg (x.1-3*y.1),sq_nonneg (x.2-3*y.2)]
  unfold sq at hp hq bound
  unfold d at a b ⊢
  linarith only [a,b,hp,hq,bound,sq_nonneg (5*x.1-2*p.1-2*q.1),
    sq_nonneg (5*x.2-2*p.2-2*q.2)]

theorem origin_far {u : ℕ → Fin n} {θ : ℕ → ℝ} (w : Witness h z s)
    (lt : s < limit) (a : Arcs z s 12 u θ) (lap : θ 12 = θ 0 + 2*π)
    {v : Fin n} (c : d (0,0) (z v) ≤ s) {i : ℕ} (hi : i < 12) :
    ¬ edge h (u i) v := by
  intro e
  have pre := span_sum span lt a (Nat.zero_le i) hi.le
  have post := span_sum span lt a (show i+1 ≤ 12 from hi) le_rfl
  norm_num [cap,Grid.unit] at pre post
  obtain ⟨ord,hit⟩ := a i hi
  have len : θ i + 640000*Grid.unit ≤ θ (i+1) := by
    unfold Grid.unit
    linarith [pi_pos]
  have q := narrowChord (onCircle (θ i)) (onCircle (θ i + 640000*Grid.unit))
    (hit _ ⟨le_rfl,ord⟩) (hit _ ⟨le_add_of_nonneg_right (by unfold Grid.unit; positivity),len⟩)
    (edge_distance w e) c
  rw [chord_length] at q
  have co := upperCos 640000 (by decide) 92100 (by decide +kernel)
  norm_num at co
  unfold limit at lt
  linarith

def reserve (l : ℕ) (A : Pack n) : Bool := decide (l = 12 →
  ∃ v : Fin n, l ≤ v.val ∧ ∀ i : Fin n, i.val < l → ¬ edge (mesh [] A) i v)

theorem reserve_ok {u : ℕ → Fin n} {θ : ℕ → ℝ}
    (w : Witness h z s) (lt : s < limit) (origin : ∃ v, d (0,0) (z v) ≤ s)
    (a : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    (seq : ∀ i < l, (u i).val = i) (A : Pack n) (sub : A ⊆ h.f) :
    reserve l A = true := by
  rw [reserve,decide_eq_true_eq]
  rintro rfl
  obtain ⟨v,c⟩ := origin
  refine ⟨v,?_,?_⟩
  · by_contra! low
    obtain ⟨ord,p⟩ := a v.val low
    have m : d (Plantri.pt (θ v.val)) (z (u v.val)) ≤ s := p _ ⟨le_rfl,ord⟩
    rw [show u v.val = v from Fin.ext (seq _ low)] at m
    have q := diameter_sq m c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at t
    unfold limit at lt
    linarith
  intro i hi e
  apply origin_far w lt a lap c hi
  rw [show u i.val = i from Fin.ext (seq _ hi)]
  obtain ⟨x,m,b⟩ := e
  exact ⟨x,sub m,b⟩

end DiskCover.TwentyOne
