import DiskCovering.N21.Classification.Stream
import DiskCovering.N21.Classification.MaskDomain
namespace DiskCover.Compact
open Plantri ProofDag
variable {n B : ℕ} {C : Type} {t : Tables}
set_option maxHeartbeats 20000000
def work (t : Tables) (B : ℕ) (L : State n) (i j : Fin n) (xs : List (State n)) :=
  (combined t B L i j).foldr (fun k rest => ((i,j,k)::L)::rest) xs

def scan (t : Tables) (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List ℕ → List (State n) → Bool
  | [], xs => xs.isEmpty
  | _::_, [] => false
  | w::ws, L::xs =>
    match read w with
    | .fork i j => pendingAt B L i j && scan t B check read db ws (work t B L i j xs)
    | .use a => (db[a]? == some L) && scan t B check read db ws xs
    | .leaf a => check L a [] && scan t B check read db ws xs


theorem same (h : checked n B t) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) (ws : List ℕ) (xs : List (State n)) :
    scan t B check read db ws xs = run B check read db ws xs := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    cases xs with
    | nil => rfl
    | cons L ys =>
      rw [scan,run]
      cases read w <;> simp only [ih,work,combined_eq h,stack]

theorem certify {check : State n → C → List (State n) → Bool}
    (h : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : scan t B check read db ws [L]) (good : ClosedDB check db) :
    Refuted check L := close d s read ((same h check read db ws [L]) ▸ ok) good
#print axioms certify
def mask13 : Tables := ⟨2839213089858240984337871835164225656995843031769018284799140768950680237254033279713303406454776663328484383475970220236504855214084,2839213089858240984337871835164225656995843031769018269985000953236455651159545167698661249110659032960458937133113113125775445321734,3647451680595707185077179436775506044090128319077789051644889046992453940282352⟩
theorem ok13 : checked 21 13 mask13 := by decide +kernel
#print axioms ok13
def mask14 : Tables := ⟨2839213089858240984337871835164225656995843031753583117793413586031191919584215266658511639670522469638309942690928415559067734374412,2839213089858240984337871835164225656995843031691432934807083637484470905421892746257936433913569244196602531970694369562527623272462,7527843752152511236589466276126978957443877097711327302008948237445222140497186784224⟩
theorem ok14 : checked 21 14 mask14 := by decide +kernel
#print axioms ok14
end DiskCover.Compact
