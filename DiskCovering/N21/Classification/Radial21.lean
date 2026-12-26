import DiskCovering.N21.Classification.CommonPoint
import DiskCovering.N21.Classification.Origin21
import DiskCovering.N21.Classification.Windows21

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Real
variable {n l : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

theorem reach {p x y : P} (a : d p x ≤ s) (e : d x y ≤ 4*s) : d p y ≤ 9*s := by
  unfold d at *
  linarith only [a,e,sq_nonneg (2*p.1-3*x.1+y.1),sq_nonneg (2*p.2-3*x.2+y.2)]

-- A disk covering the origin can only reach a short sector of the rim
-- through neighbouring disks. The multiplier 13/2 approximates the optimum.
theorem sector {p q y : P} (hp : sq p = 1) (hq : sq q = 1)
    (a : d p y ≤ 9*s) (b : d q y ≤ 9*s) (c : d (0,0) y ≤ s) :
    4*d p q + 36 ≤ 585*s := by
  unfold sq at hp hq
  unfold d at *
  linarith only [a,b,c,hp,hq,sq_nonneg (2*p.1+2*q.1-13*y.1),
    sq_nonneg (2*p.2+2*q.2-13*y.2)]

theorem angleCut {p q : ℝ} {k : ℤ} (len : q-p ≤ π) (pos : 0 ≤ k)
    (small : d (Plantri.pt p) (Plantri.pt q) ≤ 2-2*cos (k*Grid.unit)) :
    q-p ≤ k*Grid.unit := by
  by_contra! far
  have a : 0 ≤ (k:ℝ)*Grid.unit := by unfold Grid.unit; positivity
  have eq := chord_length p (q-p)
  rw [add_sub_cancel] at eq
  linarith [cos_lt_cos_of_nonneg_of_le_pi a len far]

def common (A : Pack n) (i j : Fin n) : Bool :=
  decide (∃ v : Fin n, edge (mesh [] A) i v ∧ edge (mesh [] A) j v)

def fee (A : Pack n) (v i j : Fin n) : ℤ :=
  if edge (mesh [] A) i v ∧ edge (mesh [] A) j v then
    if i = j then 562000 else if together A v i j then 1000000 else 1770000
  else if common A i j then 2895000 else 5000000

theorem fee_ok (w : Witness h z s) (lt : s < limit) {v i j : Fin n}
    (c : d (0,0) (z v) ≤ s) (A : Pack n) (sub : A ⊆ h.f)
    {p q : ℝ} (len : q-p ≤ π)
    (a : d (Plantri.pt p) (z i) ≤ s) (b : d (Plantri.pt q) (z j) ≤ s) :
    q-p ≤ (fee A v i j:ℝ)*Grid.unit := by
  have lift {x y} (e : edge (mesh [] A) x y) : d (z x) (z y) ≤ 4*s := by
    obtain ⟨f,m,r⟩ := e
    exact edge_distance w (i:=x) (j:=y) ⟨f,sub m,r⟩
  unfold limit at lt
  unfold fee
  split
  · rename_i adj
    split
    · subst j
      have k := narrowChord (onCircle p) (onCircle q) a b (lift adj.1) c
      have co := upperCos 562000 (by decide) 93850 (by decide +kernel)
      apply angleCut len (by decide)
      norm_num at co ⊢
      linarith
    split
    · rename_i m
      have k := common_origin w c sub m (onCircle p) (onCircle q) a b
      have co := upperCos 1000000 (by decide) 80910 (by decide +kernel)
      apply angleCut len (by decide)
      norm_num at co ⊢
      linarith
    have k := sector (onCircle p) (onCircle q) (reach a (lift adj.1)) (reach b (lift adj.2)) c
    have co := upperCos 1770000 (by decide) 44300 (by decide +kernel)
    apply angleCut len (by decide)
    norm_num at co ⊢
    linarith
  split
  · rename_i test
    unfold common at test
    obtain ⟨x,f,g⟩ := of_decide_eq_true test
    have k := diameter_sq (reach a (lift f)) (reach b (lift g))
    have co := upperCos 2895000 (by decide) (-24500) (by decide +kernel)
    apply angleCut len (by decide)
    norm_num at co ⊢
    linarith
  norm_num [Grid.unit]
  linarith

#print axioms fee_ok
end DiskCover.TwentyOne

namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Real
variable {n l : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ}

def radial (l : ℕ) (A : Pack n) (v : Fin n) (i : ℕ) : List (ℕ × ℤ) :=
  jumps l A i ++
  if hi : i < l ∧ i < n then
    (List.range l).filterMap fun j =>
      if hj : j < n then
        let k := fee A v ⟨i,hi.2⟩ ⟨j,hj⟩
        if i ≤ j ∧ j+1 ≤ i+5 ∧ k < (j+1-i:ℤ)*847000 then some (j+1,k)
        else if j < i ∧ l+j+1 ≤ i+5 ∧ k < (l+j+1-i:ℤ)*847000 then
          some (j+1,k-10000000)
        else none
      else none
  else []

theorem radial_ok (w : Witness h z s) (lt : s < limit) (a : Arcs z s l u θ)
    (lap : θ l = θ 0 + 2*π) (seq : ∀ i < l, (u i).val = i)
    (A : Pack n) (sub : A ⊆ h.f) (v : Fin n) (c : d (0,0) (z v) ≤ s)
    (i : ℕ) (p : ℕ × ℤ) (m : p ∈ radial l A v i) : Cost θ i p.1 p.2 := by
  rcases List.mem_append.mp m with m|m
  · exact jumps_sound w lt a lap seq A sub i p m
  split at m
  · rename_i hi
    obtain ⟨j,hj,m⟩ := List.mem_filterMap.mp m
    have jl := List.mem_range.mp hj
    split at m
    · rename_i jn
      obtain ⟨o,x⟩ := a i hi.1
      obtain ⟨r,y⟩ := a j jl
      have b := x _ ⟨le_rfl,o⟩
      have d := y _ ⟨r,le_rfl⟩
      rw [show u i = ⟨i,hi.2⟩ from Fin.ext (seq _ hi.1)] at b
      rw [show u j = ⟨j,jn⟩ from Fin.ext (seq _ jl)] at d
      dsimp only at m
      split at m
      · rename_i e
        cases m
        refine fee_ok w lt c A sub ?_ b d
        have t := span_sum span lt a (show i ≤ j+1 by omega) jl
        have k : ((j+1:ℕ):ℝ) - i ≤ 5 := by
          have : ((j+1:ℕ):ℝ) ≤ i+5 := by exact_mod_cast e.2.1
          linarith
        have hp := t.trans (mul_le_mul_of_nonneg_right k span.pos.le)
        unfold cap Grid.unit at hp
        linarith [pi_pos]
      split at m
      · rename_i e
        cases m
        rw [← Plantri.wrap (θ (j+1))] at d
        have t := span_sum span lt a hi.1.le le_rfl
        have f := span_sum span lt a (Nat.zero_le _) jl
        have k : (l:ℝ)+j+1 ≤ i+5 := by exact_mod_cast e.2.1
        rw [Nat.cast_zero,Nat.cast_succ] at f
        have hp : θ (j+1)+2*π-θ i ≤ 5*cap := by
          linarith [mul_le_mul_of_nonneg_right k span.pos.le]
        unfold cap Grid.unit at hp
        have q := fee_ok w lt c A sub (by linarith [pi_pos] : θ (j+1)+2*π-θ i ≤ π) b d
        norm_num [Cost,Grid.unit]
        unfold Grid.unit at q
        linarith
      contradiction
    contradiction
  contradiction

def room (l : ℕ) (A : Pack n) : Bool :=
  decide (∃ v : Fin n, l ≤ v.val ∧
    (List.range l).all (fun i => safePaths (radial l A v) i (l+1) i 0) = true)

theorem room_ok (w : Witness h z s) (lt : s < limit) (origin : ∃ v, d (0,0) (z v) ≤ s)
    (a : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    (seq : ∀ i < l, (u i).val = i) (A : Pack n) (sub : A ⊆ h.f) :
    room l A = true := by
  obtain ⟨v,c⟩ := origin
  rw [room,decide_eq_true_eq]
  refine ⟨v,?_,List.all_eq_true.mpr ?_⟩
  · by_contra! low
    obtain ⟨ord,p⟩ := a v.val low
    have m := p _ ⟨le_rfl,ord⟩
    rw [show u v.val = v from Fin.ext (seq _ low)] at m
    have q := diameter_sq m c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at t
    unfold limit at lt
    linarith
  intro i _
  exact paths_ok (radial_ok w lt a lap seq A sub v c) i _ i 0 (by simp [Cost])

#print axioms room_ok
end DiskCover.TwentyOne
