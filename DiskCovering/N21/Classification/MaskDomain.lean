import DiskCovering.N21.Classification.Batch
namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier
variable {n B : ℕ}

-- Fixed geometric permissions and separation masks. Tables are untrusted input.
structure Tables where
  incoming : ℕ
  outgoing : ℕ
  far : ℕ
def slice (w : ℕ) (i : Fin n) := (w >>> (i.val*n)) % (1 <<< n)
def checked (n B : ℕ) (t : Tables) :=
  (List.finRange n).all fun i =>
    (slice t.far i == gaps B i) && (List.finRange n).all fun k =>
      ((slice t.incoming i).testBit k.val == (decide (k ≠ i) && permitted n B 9 k i)) &&
      ((slice t.outgoing i).testBit k.val == (decide (i ≠ k) && permitted n B 9 i k))

structure Index where
  direct : ℕ
  inverse : ℕ
  fresh : ℕ

def index (B : ℕ) : State n → Index
  | [] => ⟨0,0,B⟩
  | (a,b,c)::xs =>
    let prev := index B xs
    ⟨prev.direct ||| tri (a,b,c),prev.inverse ||| tri (c,b,a),
      max prev.fresh (max a.val (max b.val c.val)+1)⟩

theorem index_ok (B : ℕ) (L : State n) :
    (index B L).direct = matrix L ∧ (index B L).fresh = next B L ∧
    ((index B L).direct ||| (index B L).inverse) = adj L ∧
    ∀ i j : Fin n, (index B L).inverse.testBit (pos i j) =
      (matrix L).testBit (pos j i) := by
  induction L with
  | nil => simp [matrix,adj,index,next]
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    simp only [matrix,index,adj,next]
    refine ⟨by rw [ih.1],by rw [ih.2.1],?_,?_⟩
    · rw [← ih.2.2.1]
      ac_rfl
    intro i j
    rw [Nat.testBit_or,Nat.testBit_or,ih.2.2.2]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [tri,bit,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,pos_eq]
    grind

def combined (t : Tables) (B : ℕ) (L : State n) (i j : Fin n) :=
  let s := index B L
  let free := slice t.incoming i &&& slice t.outgoing j &&& ((1 <<< (s.fresh+1))-1)
  let used := (s.inverse >>> (i.val*n)) ||| (s.direct >>> (j.val*n))
  let pool := free ^^^ (free &&& used)
  let row := fun v : Fin n => (s.direct ||| s.inverse) >>> (v.val*n)
  let fixed := row i ||| row j
  let away := slice t.far i ||| slice t.far j
  (List.finRange n).filter fun k => pool.testBit k.val &&
    ((row k &&& away) == 0) && ((fixed &&& slice t.far k) == 0)

theorem merge_and (a b c : ℕ) : (a &&& (b ||| c)) = ((a &&& b) ||| (a &&& c)) := by
  apply Nat.eq_of_testBit_eq
  intro u
  simp only [Nat.testBit_and,Nat.testBit_or]
  cases a.testBit u <;> simp

set_option maxHeartbeats 1000000 in
theorem combined_eq {t : Tables} (ok : checked n B t) (L : State n) (i j : Fin n) :
    combined t B L i j = live B L i j := by
  have q (v : Fin n) := (List.all_eq_true.mp ok) v (by simp)
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,forall_const] at q
  obtain ⟨d,m,a,r⟩ := index_ok B L
  unfold combined live candidates
  rw [List.filter_filter]
  apply List.filter_congr
  intro k _
  have bx (u v : Bool) : (u ^^ (u && v)) = (u && !v) := by cases u <;> cases v <;> rfl
  have rev (u v : Fin n) : (index B L).inverse.testBit (u.val*n+v.val) = (matrix L).testBit (pos v u) := r _ _
  simp only [a]
  simp only [m,(q i).1,(q j).1,(q k).1,Nat.testBit_xor,Nat.testBit_and,
    Nat.testBit_or,Nat.testBit_shiftRight,rev,d,bx,(q i).2 k |>.1,(q j).2 k |>.2,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Nat.lt_succ_iff]
  rw [merge_and,Nat.and_comm (_ ||| _) (gaps B k),merge_and]
  apply Bool.eq_iff_iff.mpr
  simp [ban,clash,allowed,Nat.and_comm,Nat.or_eq_zero_iff,pos]
  tauto
#print axioms combined_eq
end DiskCover.Compact
