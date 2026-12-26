import DiskCovering.N21.Classification.Matrix
namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier ProofDag
abbrev State (n : ℕ) := List (Face n)
variable {n B : ℕ} {L : State n} {i j k : Fin n} {C : Type}

def next (B : ℕ) : State n → ℕ
  | [] => B
  | (a,b,c)::xs => max (next B xs) (max a.val (max b.val c.val)+1)

theorem bounded (L : State n) (B : ℕ) : below (cycle n B) L (next B L) := by
  simp only [below,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  induction L with
  | nil =>
    refine ⟨?_,by simp⟩
    intro e he
    obtain ⟨a,t,h⟩ := List.mem_filterMap.mp he
    have := List.mem_range.mp t
    split at h
    · split at h <;> cases h <;> simp [next] <;> omega
    cases h
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    simp only [next,List.forall_mem_cons]
    exact ⟨fun e he => by have := ih.1 e he; omega,by omega,
      fun y hy => by have := ih.2 y hy; omega⟩

def pendingAt (B : ℕ) (L : State n) (i j : Fin n) :=
  ((matrix L).testBit (pos j i) || decide ((i,j) ∈ cycle n B)) &&
    !((matrix L).testBit (pos i j) || decide ((j,i) ∈ cycle n B))

theorem pending_eq : pendingAt B L i j = demand (cycle n B) L i j := by
  simp [pendingAt,query,demand,occ]

def allowed (B : ℕ) (L : State n) (i j k : Fin n) :=
  decide (k.val ≤ next B L ∧ j ≠ k ∧ k ≠ i) && permitted n B 9 j k &&
  permitted n B 9 k i && !(matrix L).testBit (pos j k) && !(matrix L).testBit (pos k i)

def candidates (B : ℕ) (L : State n) (i j : Fin n) :=
  (List.finRange n).filter (allowed B L i j)

theorem cand {k : Fin n} : k ∈ candidates B L i j ↔ allowed B L i j k := by
  simp [candidates]

theorem domain_all (p : pendingAt B L i j) :
    domain B L i j (next B L) (candidates B L i j) &&
    ((candidates B L i j).all fun k => decide (j ≠ k ∧ k ≠ i)) := by
  rw [pending_eq] at p
  simp only [domain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨p,bounded L B⟩,?_⟩,?_⟩
  · intro k _
    by_cases h : allowed B L i j k
    · simp [cand,h]
    have hh := Bool.eq_false_iff.mpr h
    simp only [allowed,query] at hh
    simp only [Bool.or_eq_true]
    left
    rw [hh]; rfl
  intro k h
  simp only [cand,allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.2

theorem expand_all (p : pendingAt 14 L i j) :
    splitCheck (cycle n 14) L i j (next 14 L) (candidates 14 L i j) := by
  obtain ⟨d,v⟩ := Bool.and_eq_true _ _ |>.mp (domain_all p)
  simp only [domain,Bool.and_eq_true,List.all_eq_true] at d
  refine Bool.and_eq_true _ _ |>.mpr ⟨?_,v⟩
  simp only [expand,Bool.and_eq_true,List.all_eq_true]
  refine ⟨d.1,fun k hk => ?_⟩
  simpa [legal,or_assoc] using d.2 k hk

def ban (B : ℕ) (L : State n) (i j k : Fin n) :=
  clash B L k i || clash B L k j || clash B L i k || clash B L j k

def live (B : ℕ) (L : State n) (i j : Fin n) :=
  (candidates B L i j).filter fun k => !ban B L i j k

def BranchLaw (B : ℕ) (check : State n → C → List (State n) → Bool) :=
  ∀ (L : State n) (i j : Fin n), pendingAt B L i j →
    ∃ c, check L c ((candidates B L i j).map fun k => (i,j,k)::L)
def SpanLaw (B : ℕ) (check : State n → C → List (State n) → Bool) :=
  ∀ (L : State n) (i j v : Fin n) (a b : ℕ), Rim12.wide B L i j v a b →
    ∃ c, check L c []

variable {check : State n → C → List (State n) → Bool} {bad : State n → Prop}

theorem flipLink {a} (h : linkAt L a i j) : linkAt L a j i := by
  unfold linkAt at *
  split at * <;> simp_all

theorem remove (s : SpanLaw B check) (r : Rule _ _ bad) (eq : r.check=check)
    {x : Face n} {v w : Fin n} (new : linkAt [x] 0 v w) (hit : clash B L v w) :
    ¬ bad (x::L) := by
  obtain ⟨y,e,t,h⟩ := clash_sound hit
  have u : linkAt (x::L) 0 v w := new
  have z : linkAt (x::L) (t+1) v y := by simpa [linkAt] using h
  have cut : ∃ c, check (x::L) c [] := by
    rcases e with e|e
    · exact s _ w y v 0 (t+1) (by simp only [Rim12.wide,Bool.and_eq_true]; exact ⟨⟨e,flipLink u⟩,z⟩)
    exact s _ y w v (t+1) 0 (by simp only [Rim12.wide,Bool.and_eq_true]; exact ⟨⟨e,flipLink z⟩,u⟩)
  obtain ⟨c,p⟩ := cut
  rw [← eq] at p
  intro b
  simpa using r.sound _ _ _ p b

theorem batch (d : BranchLaw B check) (s : SpanLaw B check)
    (r : Rule _ _ bad) (eq : r.check=check) (p : pendingAt B L i j) (b : bad L) :
    ∃ k ∈ live B L i j, bad ((i,j,k)::L) := by
  obtain ⟨c,h⟩ := d _ _ _ p
  rw [← eq] at h
  obtain ⟨_,m,v⟩ := r.sound _ _ _ h b
  obtain ⟨k,t,rfl⟩ := List.mem_map.mp m
  refine ⟨k,List.mem_filter.mpr ⟨t,?_⟩,v⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [ban,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h <;> exact remove s r eq (x:=(i,j,k)) (by simp [linkAt,touch]) h v
#print axioms batch
end DiskCover.Compact
