import DiskCovering.N21.Classification.MaskStream
namespace DiskCover.Compact
open Plantri Plantri.FixedRim ProofDag Frontier
variable {n B : ℕ} {C : Type} {t : Tables}

structure Frame (n B : ℕ) where
  faces : State n
  cache : Index
  valid : cache = index B faces

def start (B : ℕ) (L : State n) : Frame n B := ⟨L,index B L,rfl⟩
def add (f : Frame n B) (a b c : Fin n) : Frame n B :=
  ⟨(a,b,c)::f.faces,
   ⟨f.cache.direct ||| tri (a,b,c),f.cache.inverse ||| tri (c,b,a),
      max f.cache.fresh (max a.val (max b.val c.val)+1)⟩,by rw [f.valid]; rfl⟩

def available (t : Tables) (s : Index) (i j : Fin n) :=
  let free := slice t.incoming i &&& slice t.outgoing j &&& ((1 <<< (s.fresh+1))-1)
  let used := (s.inverse >>> (i.val*n)) ||| (s.direct >>> (j.val*n))
  let pool := free ^^^ (free &&& used)
  let row := fun v : Fin n => (s.direct ||| s.inverse) >>> (v.val*n)
  let fixed := row i ||| row j
  let away := slice t.far i ||| slice t.far j
  (List.finRange n).filter fun k => pool.testBit k.val &&
    ((row k &&& away) == 0) && ((fixed &&& slice t.far k) == 0)

def push (t : Tables) (f : Frame n B) (i j : Fin n) (xs : List (Frame n B)) :=
  (available t f.cache i j).foldr (fun k rest => add f i j k :: rest) xs

def demandAt (f : Frame n B) (i j : Fin n) :=
  ((f.cache.direct).testBit (pos j i) || decide ((i,j) ∈ cycle n B)) &&
    !((f.cache.direct).testBit (pos i j) || decide ((j,i) ∈ cycle n B))

theorem map_push (f : Frame n B) (i j : Fin n) (xs : List (Frame n B)) :
    (push t f i j xs).map Frame.faces = work t B f.faces i j (xs.map Frame.faces) := by
  unfold push work
  rw [f.valid]
  change List.map _ ((combined t B f.faces i j).foldr _ xs) = _
  induction combined t B f.faces i j with
  | nil => rfl
  | cons k ks ih => rw [List.foldr,List.map_cons,ih]; rfl

def walk (t : Tables) (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List ℕ → List (Frame n B) → Bool
  | [], xs => xs.isEmpty
  | _::_, [] => false
  | w::ws, f::xs =>
    match read w with
    | .fork i j => demandAt f i j && walk t B check read db ws (push t f i j xs)
    | .use a => (db[a]? == some f.faces) && walk t B check read db ws xs
    | .leaf a => check f.faces a [] && walk t B check read db ws xs

theorem walk_eq (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) (ws : List ℕ) (xs : List (Frame n B)) :
    walk t B check read db ws xs = scan t B check read db ws (xs.map Frame.faces) := by
  induction ws generalizing xs with
  | nil => cases xs <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => rfl
    | cons f ys =>
      rw [walk,List.map_cons,scan]
      cases read w <;> simp only [ih,map_push,demandAt,pendingAt,f.valid,(index_ok B f.faces).1]

theorem cached {check : State n → C → List (State n) → Bool}
    (h : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : walk t B check read db ws [start B L]) (good : ClosedDB check db) :
    Refuted check L := by
  rw [walk_eq] at ok
  exact certify h d s read (ws:=ws) ok good
#print axioms cached
end DiskCover.Compact
