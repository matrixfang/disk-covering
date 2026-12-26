import DiskCovering.N21.Classification.RimForest

namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier
variable {n : ℕ} {L : List (Face n)} {i j k : Fin n}

def pos (a b : Fin n) := a.val*n+b.val
theorem pos_eq (a b c d : Fin n) : pos a b = pos c d ↔ a=c ∧ b=d := by
  unfold pos
  constructor
  · intro h
    have aux (u v : Fin n) (lt : u < v) : u.val*n+n ≤ v.val*n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right n lt
    rcases lt_trichotomy a c with t|rfl|t
    · have := aux _ _ t
      omega
    · exact ⟨rfl,Fin.ext (by omega)⟩
    have := aux _ _ t
    omega
  rintro ⟨rfl,rfl⟩
  rfl

def bit (a b : Fin n) : ℕ := 1 <<< pos a b
def tri (x : Face n) := bit x.1 x.2.1 ||| bit x.2.1 x.2.2 ||| bit x.2.2 x.1
def matrix : List (Face n) → ℕ
  | [] => 0
  | x::xs => matrix xs ||| tri x

theorem query (L : List (Face n)) (i j : Fin n) :
    (matrix L).testBit (pos i j) = hasSide L i j := by
  induction L with
  | nil => simp [matrix,hasSide]
  | cons x xs ih =>
    rw [matrix,Nat.testBit_or,ih]
    apply Bool.eq_iff_iff.mpr
    simp [tri,bit,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,pos_eq,hasSide,sideOf]
    grind

def adj : List (Face n) → ℕ
  | [] => 0
  | (a,b,c)::xs => adj xs ||| tri (a,b,c) ||| tri (c,b,a)

theorem neighbor (L : List (Face n)) (i j : Fin n) :
    (adj L).testBit (pos i j) = true ↔ hasSide L i j ∨ hasSide L j i := by
  induction L with
  | nil => simp [adj,hasSide]
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    rw [adj,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,ih]
    simp [tri,bit,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,pos_eq,hasSide,sideOf]
    grind

theorem support (p : (adj L).testBit (pos i j)) : ∃ t, linkAt L t i j := by
  have aux {a b : Fin n} (e : hasSide L a b) : ∃ t, linkAt L t a b := by
    obtain ⟨x,h,q⟩ := List.any_eq_true.mp e
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem h
    refine ⟨t,?_⟩
    simp [linkAt,ht,touch]
    simp [sideOf] at q
    grind
  rcases (neighbor L i j).mp p with h|h
  · exact aux h
  obtain ⟨t,a⟩ := aux h
  exact ⟨t,by unfold linkAt at *; split at * <;> simp_all [Bool.and_comm]⟩

def spread (B a b : ℕ) :=
  decide (a < b ∧ b < B ∧ B < min (b-a) (B-(b-a))+10)
def gaps (B : ℕ) (x : Fin n) : ℕ :=
  (List.finRange n).foldr (fun (y : Fin n) w =>
    if spread B x y || spread B y x then (1 <<< y.val) ||| w else w) 0

theorem gaps_sound {B t : ℕ} {x : Fin n} (p : (gaps B x).testBit t) :
    ∃ y : Fin n, t=y.val ∧ (spread B x y ∨ spread B y x) := by
  unfold gaps at p
  revert p
  induction List.finRange n with
  | nil => simp
  | cons a xs ih =>
    intro p
    rw [List.foldr_cons] at p
    split at p
    · rename_i h
      simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow] at p ih
      exact p.elim (fun e => ⟨a,e.symm,Bool.or_eq_true _ _ |>.mp h⟩) ih
    exact ih p

def clash (B : ℕ) (L : List (Face n)) (v x : Fin n) :=
  decide (((adj L >>> (v.val*n)) &&& gaps B x) ≠ 0)

theorem clash_sound {B} (p : clash B L i j) :
    ∃ y : Fin n, (spread B j y ∨ spread B y j) ∧ ∃ t, linkAt L t i y := by
  by_contra h
  apply of_decide_eq_true p
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases v : (gaps B j).testBit t
  · obtain ⟨y,rfl,e⟩ := gaps_sound v
    have s : ¬ (adj L).testBit (pos i y) = true := fun r => h ⟨y,e,support r⟩
    unfold pos at s; simp [v,s]
  simp [v]

#print axioms clash_sound
end DiskCover.Compact
