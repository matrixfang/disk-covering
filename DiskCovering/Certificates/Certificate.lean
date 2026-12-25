import DiskCovering.Certificates.Ticket

namespace DiskCover.Plantri.Cert
open Finset
variable {n : ℕ} {r s : Row n} {p : Equiv.Perm (Fin n)}

def bits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => 2 ^ f x ||| bits f xs

theorem bits_mem {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :
    (bits f xs).testBit i = true ↔ ∃ x ∈ xs, f x = i := by
  induction xs with
  | nil => simp [bits]
  | cons a xs ih => simp [bits,Nat.testBit_or,Nat.testBit_two_pow,ih]

theorem find_bit {α : Type} {f g : α → Nat} {xs ys : List α} (eq : bits f xs = bits g ys)
    {x : α} (m : x ∈ xs) : ∃ y ∈ ys, g y = f x := by
  apply (bits_mem _ _ _).mp
  rw [← eq]
  exact (bits_mem _ _ _).mpr ⟨_,m,rfl⟩

def pair (i j : Fin n) := n * i.val + j.val
def triple (i j k : Fin n) := n * pair i j + k.val
def key (p : Fin n → Fin n) (x : Face n) :=
  let a := p x.1
  let b := p x.2.1
  let c := p x.2.2
  min (triple a b c) (min (triple b c a) (triple c a b))

theorem digit_eq {u v : ℕ} {i j : Fin n} (e : n*u+i.val = n*v+j.val) :
    u = v ∧ i = j := by
  have x := congrArg (· % n) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at x
  have eq := Fin.ext x
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (Nat.add_right_cancel e),rfl⟩

theorem pair_eq {i j a b : Fin n} (e : pair i j = pair a b) : i = a ∧ j = b :=
  ⟨Fin.ext (digit_eq e).1,(digit_eq e).2⟩

theorem triple_eq {i j k a b c : Fin n} (e : triple i j k = triple a b c) :
    i = a ∧ j = b ∧ k = c := by
  obtain ⟨u,v⟩ := digit_eq e
  exact ⟨(pair_eq u).1,(pair_eq u).2,v⟩

theorem chosen (p : Fin n → Fin n) (x : Face n) :
    key p x = triple (p x.1) (p x.2.1) (p x.2.2) ∨
    key p x = triple (p x.2.1) (p x.2.2) (p x.1) ∨
    key p x = triple (p x.2.2) (p x.1) (p x.2.1) := by
  unfold key
  dsimp only
  omega

theorem key_match {x y : Face n} (e : key p x = key id y) : MapsFace p x y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨i,j,k⟩
  have h := chosen p (a,b,c)
  rw [e] at h
  rcases h with h|h|h <;> rcases chosen id (i,j,k) with q|q|q <;>
    have u := triple_eq (q.symm.trans h) <;> simp only [id_eq] at u <;>
    simp only [MapsFace,Prod.mk.injEq] <;> tauto

def edgeKey (p : Fin n → Fin n) (x : Fin n × (Fin n)) := pair (p x.1) (p x.2)
def compareRows (r s : Row n) (p : Equiv.Perm (Fin n)) : Bool :=
  decide (∀ i, p i ∈ s.v ↔ i ∈ r.v) &&
  (bits (edgeKey p) r.b == bits (edgeKey id) s.b) &&
  (bits (key p) r.f == bits (key id) s.f)

theorem compare_ok (ok : compareRows r s p = true) : Shift r.mesh s.mesh p := by
  simp only [compareRows,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨v,b⟩,f⟩ := ok
  refine ⟨v,?_,?_,?_⟩
  · intro i j
    simp only [Row.mesh,List.mem_toFinset]
    constructor
    · intro m
      obtain ⟨⟨a,c⟩,u,e⟩ := find_bit b.symm m
      simp only [edgeKey,id_eq] at e
      obtain ⟨x,y⟩ := pair_eq e
      rwa [← p.injective x,← p.injective y]
    · intro m
      obtain ⟨⟨a,c⟩,u,e⟩ := find_bit b m
      simp only [edgeKey,id_eq] at e
      obtain ⟨x,y⟩ := pair_eq e
      rwa [← x,← y]
  · intro y m
    obtain ⟨x,u,e⟩ := find_bit f.symm (List.mem_toFinset.mp m)
    exact ⟨_,List.mem_toFinset.mpr u,key_match e⟩
  · intro x m
    obtain ⟨y,u,e⟩ := find_bit f (List.mem_toFinset.mp m)
    exact ⟨_,List.mem_toFinset.mpr u,key_match e.symm⟩

def remove {α : Type} [DecidableEq α] (l : List α) (x : α) := l.filter (· != x)

@[simp] theorem remove_eq {α : Type} [DecidableEq α] (l : List α) (x : α) :
    (remove l x).toFinset = l.toFinset.erase x := by
  ext y
  simp [remove,and_comm]

def freshEdge (r : Row n) (i k : Fin n) : Bool :=
  !(r.f.any fun x => [x.1,x.2.1,x.2.2].contains i && [x.1,x.2.1,x.2.2].contains k)

theorem freshEdge_iff (r : Row n) (i k : Fin n) : freshEdge r i k = true ↔ ¬ edge r.mesh i k := by
  simp [freshEdge,edge,Row.mesh,List.any_eq_true,← Bool.not_eq_true]

def expand (r : Row n) : List (Row n) :=
  let free := (List.finRange n).filter fun i => i ∉ r.v
  (r.b.flatMap fun (i,j) => free.map fun a =>
    ⟨insert a r.v,(i,a)::(a,j)::remove r.b (i,j),(j,i,a)::r.f⟩) ++
  (r.b.flatMap fun (i,j) => r.b.filterMap fun (u,k) =>
    if j = u ∧ i ≠ k ∧ freshEdge r i k = true then
      some ⟨r.v,(i,k)::remove (remove r.b (i,j)) (j,k),(k,j,i)::r.f⟩ else none) ++
  (r.f.flatMap fun (i,j,k) => free.map fun a =>
    ⟨insert a r.v,r.b,(i,j,a)::(j,k,a)::(k,i,a)::remove r.f (i,j,k)⟩)

theorem expand_ok (r : Row n) : (expand r).map Row.mesh = r.children := by
  simp only [expand,Row.children,List.map_append,List.map_flatMap,List.map_map,
    List.map_filterMap,Function.comp_def,Row.mesh,List.toFinset_cons,remove_eq,
    freshEdge_iff,addJoin,apply_ite,Option.map_some,Option.map_none]
  rfl

def unique (r : Row n) : Bool := r.f.all fun x => !(r.f.contains (turnF x))

theorem unique_ok (ok : unique r = true) : Clean r.mesh := by
  simpa [unique,Clean,Row.mesh] using ok

variable {cat : Finset (Mesh n)}
structure Link (cat : Finset (Mesh n)) where
  row : Row n
  perm : Equiv.Perm (Fin n)
  valid : Safe cat row.mesh

def link {r : Row n} (p : Equiv.Perm (Fin n)) (s : Safe cat r.mesh) : Link cat := ⟨r,p,s⟩

def verify : List (Row n) → List (Link cat) → Bool
  | [], [] => true
  | x::xs, t::ts => compareRows x t.row t.perm && verify xs ts
  | _, _ => false

theorem verify_ok {xs : List (Row n)} {ts : List (Link cat)} (ok : verify xs ts = true) :
    ∀ x ∈ xs.map Row.mesh, ∃ y ∈ ts.map (fun t => t.row.mesh), ∃ σ, Shift x y σ := by
  induction xs generalizing ts with
  | nil => simp
  | cons a xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨t.row.mesh,List.mem_cons_self,_,compare_ok p⟩
      obtain ⟨y,u,v⟩ := ih q x m
      exact ⟨y,List.mem_cons_of_mem _ u,v⟩

theorem fast (r : Row n)
    (done : r.mesh.v = univ → ∃ k ∈ cat, Same r.mesh k)
    (ts : List (Link cat))
    (ok : unique r && verify (expand r) ts = true) : Safe cat r.mesh := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  have h := verify_ok q
  rw [expand_ok] at h
  apply Safe.node r (unique_ok p) done _ h
  intro y m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  exact t.valid

-- Each digit in a suggested permutation is verified by both inverse laws.
def unpack (n : ℕ) [NeZero n] (s : ℕ) (i : Fin n) : Fin n :=
  Fin.ofNat n (s / n ^ i.val)

def perm (n : ℕ) [NeZero n] (s t : ℕ)
    (l : ∀ x, unpack n t (unpack n s x) = x)
    (r : ∀ x, unpack n s (unpack n t x) = x) : Equiv.Perm (Fin n) :=
  ⟨unpack n s,unpack n t,l,r⟩

#print axioms fast
end DiskCover.Plantri.Cert
