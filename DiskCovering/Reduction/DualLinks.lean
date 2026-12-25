import Mathlib.Tactic.Abel
import DiskCovering.Reduction.DualEdges

-- Order sites by distance at q. Earlier neighbors are connected by triples, so local differences integrate globally.
open Set
noncomputable section
namespace DiskCover.Plantri

variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)} {i j k : Fin n} {p q x : P}
theorem near_mix {t : ℝ} (h : Near c v i p) (g : Near c v i q) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Near c v i (mix p q t) := by
  intro l hl
  have af := aff_dist (c l) (c i) p q t
  dsimp at af
  linarith only [af, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (h l hl)),
    mul_nonneg h0 (sub_nonneg.mpr (g l hl))]

def Earlier (c : Layout n) (v : Finset (Fin n)) (q : P) (i j : Fin n) :=
  j ∈ v ∧ d q (c j) < d q (c i) ∧ Touch c v i j

theorem stop_order {s t : ℝ} (hi : i ∈ v) (hj : j ∈ v)
    (first : Near c v i (mix p q s)) (other : Near c v j (mix p q s))
    (later : Near c v i (mix p q t)) (better : d q (c j) < d q (c i)) (st : t ≤ 1) :
    t ≤ s := by
  let F := fun z => d z (c i) - d z (c j)
  have id : (1-s)*F (mix p q t) - (1-t)*F (mix p q s) = (t-s)*F q := by
    have af : Aff F := aff_dist _ _
    rw [af,af]; ring
  have zero : F (mix p q s) = 0 := sub_eq_zero.mpr (le_antisymm (first j hj) (other i hi))
  have le : F (mix p q t) ≤ 0 := sub_nonpos.mpr (later j hj)
  by_contra! h
  have lt : 0 < F q := sub_pos.mpr better
  rw [zero] at id
  linarith only [id,mul_pos (sub_pos.mpr h) lt,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.le.trans st)) le]

def BlockAt (c : Layout n) (v : Finset (Fin n)) (p x q : P) (i j : Fin n) : Set ℝ :=
  {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ r ∈ Icc (0:ℝ) 1,
    Near c v i (mix (mix p x t) q r) ∧ Near c v j (mix (mix p x t) q r)}

theorem block_closed : IsClosed (BlockAt c v p x q i j) := by
  let U := Icc (0:ℝ) 1
  let f := fun z : ℝ × ℝ => mix (mix p x z.1) q z.2
  have cl (a : Fin n) : IsClosed {z | Near c v a (f z)} := by
    simp only [Near,ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (by unfold d f mix; fun_prop) (by unfold d f mix; fun_prop)
  have cu : IsCompact U := isCompact_Icc
  have co := ((cu.prod cu).inter_right ((cl i).inter (cl j))).image continuous_fst
  have eq : BlockAt c v p x q i j = Prod.fst '' ((U ×ˢ U) ∩
      ({z | Near c v i (f z)} ∩ {z | Near c v j (f z)})) := by
    ext t
    constructor
    · rintro ⟨ht,r,hr,a,b⟩
      exact ⟨(t,r),⟨⟨ht,hr⟩,a,b⟩,rfl⟩
    rintro ⟨⟨t,r⟩,⟨⟨ht,hr⟩,a,b⟩,rfl⟩
    exact ⟨ht,r,hr,a,b⟩
  rw [eq]; exact co.isClosed

theorem lower_link (hi : i ∈ v) (hq : q ∈ D)
    (ej : Earlier c v q i j) (ek : Earlier c v q i k) (A : Fin n → Prop)
    (start : A j) (step : ∀ a b, Earlier c v q i a → Earlier c v q i b →
      Common c v (i,a,b) → A a → A b) : A k := by
  classical
  by_contra nk
  obtain ⟨p,hp,ip,jp⟩ := ej.2.2
  obtain ⟨x,hx,ix,kx⟩ := ek.2.2
  let S (R : Fin n → Prop) := v.filter (fun a => d q (c a) < d q (c i) ∧ R a)
  let L (R : Fin n → Prop) := ⋃ a ∈ S R, BlockAt c v p x q i a
  have closed (R) : IsClosed (L R) := isClosed_biUnion_finset fun _ _ => block_closed
  have mem (t : ℝ) (R) : t ∈ L R ↔ ∃ a ∈ v, d q (c a) < d q (c i) ∧ R a ∧
      t ∈ BlockAt c v p x q i a := by
    simp only [L,S,mem_iUnion,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨ha,h,r⟩,b⟩
      exact ⟨a,ha,h,r,b⟩
    rintro ⟨a,ha,h,r,b⟩
    exact ⟨a,⟨ha,h,r⟩,b⟩
  let B := fun a => ¬ A a
  have pair : Icc (0:ℝ) 1 ⊆ L A ∪ L B := by
    intro t ht
    obtain ⟨r,hr,_,u,a,ha,z,lt⟩ := blocked (mixD hp hx ht.1 ht.2) hq
      (near_mix ip ix ht.1 ht.2) (fun e => ej.2.1.not_ge (e j ej.1))
    by_cases rA : A a
    · exact .inl ((mem t A).mpr ⟨a,ha,lt,rA,ht,r,hr,u,z⟩)
    exact .inr ((mem t B).mpr ⟨a,ha,lt,rA,ht,r,hr,u,z⟩)
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have left : (Icc (0:ℝ) 1 ∩ L A).Nonempty := by
    refine ⟨0,z0,(mem _ _).mpr ⟨j,ej.1,ej.2.1,start,z0,0,z0,?_⟩⟩
    simpa [mix] using And.intro ip jp
  have right : (Icc (0:ℝ) 1 ∩ L B).Nonempty := by
    refine ⟨1,z1,(mem _ _).mpr ⟨k,ek.1,ek.2.1,nk,z1,0,z0,?_⟩⟩
    simpa [mix] using And.intro ix kx
  obtain ⟨t,ht,hA,hB⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    _ _ (closed A) (closed B) pair left right
  obtain ⟨a,ha,la,ra,_,r,hr,ir,ar⟩ := (mem t A).mp hA
  obtain ⟨b,hb,lb,rb,_,s,hs,is',bs⟩ := (mem t B).mp hB
  have eq := le_antisymm (stop_order hi hb is' bs ir lb hr.2) (stop_order hi ha ir ar is' la hs.2)
  subst s
  have inside := mixD (mixD hp hx ht.1 ht.2) hq hr.1 hr.2
  exact rb (step a b ⟨ha,la,_,inside,ir,ar⟩ ⟨hb,lb,_,inside,ir,bs⟩
    ⟨_,inside,ir,ar,bs⟩ ra)

#print axioms lower_link

def closer (c : Layout n) (q : P) (i j : Fin n) := d q (c i) < d q (c j)

theorem descending (c : Layout n) (q : P) : WellFounded (closer c q) := by
  have : IsTrans _ (closer c q) := ⟨fun _ _ _ x y => lt_trans x y⟩
  have : Std.Irrefl (closer c q) := ⟨fun _ => lt_irrefl _⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem same_level (hq : q ∈ D) (hi : i ∈ v) (hj : j ∈ v)
    (miss : ¬ Near c v i q) (touch : Touch c v i j) (eq : d q (c i) = d q (c j)) :
    ∃ k ∈ v, d q (c k) < d q (c i) ∧ Common c v (i,j,k) := by
  obtain ⟨p,hp,x,y⟩ := touch
  obtain ⟨t,_,hd,a,k,hk,b,lt⟩ := blocked hp hq x miss
  have af := aff_dist (c i) (c j) p q t
  dsimp at af
  rw [eq,le_antisymm (x j hj) (y i hi)] at af
  have tie : d (mix p q t) (c i) = d (mix p q t) (c j) := by linarith only [af]
  exact ⟨k,hk,lt,_,hd,a,fun l hl => tie.symm.le.trans (a l hl),b⟩

variable {G : Type} [AddCommGroup G]

theorem assign (c : Layout n) (v : Finset (Fin n)) (q : P) (W : Fin n → Fin n → G) :
    ∃ F : Fin n → G, ∀ i, (∃ j, Earlier c v q i j) →
      ∃ j, Earlier c v q i j ∧ W i j = F j - F i := by
  classical
  let pick (i : Fin n) (f : ∀ j, closer c q j i → G) : G :=
    if h : ∃ j, Earlier c v q i j then
      f h.choose h.choose_spec.2.1 - W i h.choose else 0
  let F := (descending c q).fix (C := fun _ => G) pick
  refine ⟨F,fun i h => ⟨h.choose,h.choose_spec,?_⟩⟩
  have e : F i = F h.choose - W i h.choose := by
    rw [show F i = pick i (fun j _ => F j) from WellFounded.fix_eq _ _ _]
    simp only [pick,dite_eq_left h]
  rw [e,sub_sub_cancel]

-- A local triangle identity implies a single potential on the entire nerve.
theorem exact_weights (strict : StrictCells c v) (ne : v.Nonempty)
    (W : Fin n → Fin n → G)
    (add : ∀ i ∈ v, ∀ j ∈ v, ∀ k ∈ v, Common c v (i,j,k) → W i j + W j k = W i k) :
    ∃ F : Fin n → G, ∀ i ∈ v, ∀ j ∈ v, Touch c v i j → W i j = F j - F i := by
  obtain ⟨o,ho⟩ := ne
  obtain ⟨q,hq,base⟩ := strict o ho
  obtain ⟨F,choose⟩ := assign c v q W
  have diag (i) (hi : i ∈ v) : W i i = 0 := by
    obtain ⟨p,hp,sp⟩ := strict i hi
    have np : Near c v i p := by
      intro a ha
      by_cases e : a = i
      · simp [e]
      exact (sp a ha e).le
    have id := add i hi i hi i hi ⟨p,hp,np,np,np⟩
    exact add_left_cancel (id.trans (add_zero _).symm)
  have rev (i j) (hi : i ∈ v) (hj : j ∈ v) (t : Touch c v i j)
      (e : W j i = F i - F j) : W i j = F j - F i := by
    obtain ⟨p,hp,x,y⟩ := t
    have id := add i hi j hj i hi ⟨p,hp,x,y,x⟩
    rw [diag _ hi,e] at id
    exact (eq_neg_of_add_eq_zero_left id).trans (neg_sub _ _)
  have swap (a b) (t : Touch c v a b) : Touch c v b a := by
    obtain ⟨p,hp,x,y⟩ := t
    exact ⟨p,hp,y,x⟩
  have down (i : Fin n) : i ∈ v → ∀ j, Earlier c v q i j → W i j = F j - F i := by
    induction i using (descending c q).induction with
    | h i ih =>
      intro hi j ej
      obtain ⟨a,ea,start⟩ := choose i ⟨j,ej⟩
      apply lower_link hi hq ea ej (fun k => W i k = F k - F i) start
      intro b k eb ek triangle eq
      have touch : Touch c v b k := by
        obtain ⟨p,hp,_,u,x⟩ := triangle
        exact ⟨p,hp,u,x⟩
      have bk : W b k = F k - F b := by
        rcases lt_trichotomy (d q (c k)) (d q (c b)) with lt|same|gt
        · exact ih b eb.2.1 eb.1 k ⟨ek.1,lt,touch⟩
        · by_cases miss : Near c v b q
          · have bo : b = o := by
              by_contra h; exact (base b eb.1 h).not_ge (miss o ho)
            have ko : k = o := by
              by_contra h
              exact (base k ek.1 h).not_ge (same.le.trans (miss o ho))
            rw [bo,ko,diag _ ho,sub_self]
          obtain ⟨l,hl,ll,p,hp,u,x,y⟩ := same_level hq eb.1 ek.1 miss touch same.symm
          have bl := ih b eb.2.1 eb.1 l ⟨hl,ll,p,hp,u,y⟩
          have kl := ih k ek.2.1 ek.1 l ⟨hl,ll.trans_le same.ge,p,hp,x,y⟩
          have id := add b eb.1 k ek.1 l hl ⟨p,hp,u,x,y⟩
          rw [bl,kl] at id
          exact add_right_cancel (id.trans (by abel : F l - F b = F k - F b + (F l - F k)))
        exact rev _ _ eb.1 ek.1 touch (ih k ek.2.1 ek.1 b ⟨eb.1,gt,swap _ _ touch⟩)
      have id := add i hi b eb.1 k ek.1 triangle
      rw [←id,eq,bk]
      abel
  refine ⟨F,?_⟩
  intro i hi j hj touch
  rcases lt_trichotomy (d q (c j)) (d q (c i)) with lt|same|gt
  · exact down i hi j ⟨hj,lt,touch⟩
  · by_cases miss : Near c v i q
    · have io : i = o := by
        by_contra h; exact (base i hi h).not_ge (miss o ho)
      have jo : j = o := by
        by_contra h; exact (base j hj h).not_ge (same.le.trans (miss o ho))
      rw [io,jo,diag _ ho,sub_self]
    obtain ⟨l,hl,ll,p,hp,u,x,y⟩ := same_level hq hi hj miss touch same.symm
    have il := down i hi l ⟨hl,ll,p,hp,u,y⟩
    have jl := down j hj l ⟨hl,ll.trans_le same.ge,p,hp,x,y⟩
    have id := add i hi j hj l hl ⟨p,hp,u,x,y⟩
    rw [il,jl] at id
    exact add_right_cancel (id.trans (by abel : F l - F i = F j - F i + (F l - F j)))
  exact rev _ _ hi hj touch (down j hj i ⟨hi,gt,swap _ _ touch⟩)

#print axioms exact_weights
end DiskCover.Plantri
