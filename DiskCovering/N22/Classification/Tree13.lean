import DiskCovering.N22.Classification.Cuts13

namespace DiskCover.TwentyTwo.Tree13
open Plantri Plantri.FixedRim TwentyOne Real Frontier Project22B13
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {u : ℕ → Site} {θ : ℕ → ℝ}
variable {L : Faces}

structure Hit13 where
  idx : ℕ
  j : Fin 13
  rev : Bool
  inner : List Site
  rows : List ℕ

def name13 (h : Hit13) (i : ℕ) : Site :=
  if i < 13 then ⟨index22 13 h.j h.rev i,by unfold index22; omega⟩
  else (h.inner[i-13]?).getD 0

def checkRows (L : Faces) (h : Hit13) : Pattern → List ℕ → Bool
  | [],_ => true
  | f::fs,k::ks => (L[k]?).any (fun x => f.all fun i => touch x (name13 h i)) &&
      checkRows L h fs ks
  | _,_ => false

theorem rows_ok (h : Hit13) {σ : Equiv.Perm Site} (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {F : Pattern} {ks : List ℕ} (b : checkRows L h F ks) : Occurs g (σ ∘ name13 h) F := by
  induction F generalizing ks with
  | nil => simp [Occurs]
  | cons f fs ih =>
    cases ks with
    | nil => simp [checkRows] at b
    | cons k ks =>
      simp only [checkRows,Bool.and_eq_true] at b
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · cases e : L[k]? with
        | none => simp [e] at b
        | some x =>
          have v : t.all (fun i => touch x (name13 h i)) := by simpa [e] using b.1
          obtain ⟨y,q,r⟩ := passes (ok x (List.mem_toFinset.mpr (List.mem_of_getElem? e)))
          refine ⟨y,q,?_⟩
          intro i hi
          apply r
          simpa [touch,or_assoc] using List.all_eq_true.mp v i hi
      exact ih b.2 t m

noncomputable def testHit (L : Faces) (h : Hit13) :=
  ((book 13)[h.idx]?).any fun F => checkRows L h F h.rows

theorem hit_ok (a : Good g z s u θ) {h : Hit13} (m : testHit L h) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  cases e : (book 13)[h.idx]? with
  | none => simp [testHit,e] at m
  | some F =>
    have c : checkRows L h F h.rows := by simpa [testHit,e] using m
    apply a.safe F (List.mem_of_getElem? e) h.j h.j.isLt h.rev (σ ∘ name13 h) _ (rows_ok h ok c)
    intro i hi
    simp only [Function.comp_apply,name13,ite_eq_left hi]
    exact owner a r (Nat.mod_lt _ (by decide : 0 < 13))

inductive Tree where
  | split (i j : Site) (m : ℕ) (kids : List (Site × Tree))
  | far (b : Bridge)
  | order (ts : List (Claim 22)) (a : ℕ)
  | disjoint (b c : Bridge) (k : ℕ)
  | origin (ts : List RejectOrigin)
  | pattern (h : Hit13)
  | ref (idx : ℕ)

noncomputable def verify (refs : List Faces) : ℕ → Faces → Tree → Bool
  | 0,_,_ => false
  | fuel+1,L,t => match t with
    | .split i j m kids => expand13 rim L i j m (kids.map Prod.fst) &&
        kids.all (fun child => verify refs fuel ((i,j,child.1)::L) child.2)
    | .far b => wide L b
    | .order ts a => orderCut 13 L ts a
    | .disjoint b c k => separate L b c k
    | .origin ts => allVeto L ts
    | .pattern h => testHit L h
    | .ref i => refs[i]? == some L

def Closed (L : Faces) :=
  ∀ {g z s u θ}, Good g z s u θ → ¬ embeds g rim L.toFinset

theorem checked {refs : List Faces} (r : ∀ f ∈ refs, Closed f) {fuel} {t : Tree}
    (h : verify refs fuel L t) : Closed L := by
  intro g z s u θ a emb
  induction fuel generalizing L t with
  | zero => simp [verify] at h
  | succ fuel ih =>
    cases t with
    | split i j m kids =>
      simp only [verify,Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨k,mk,e⟩ := branch13 a.surface a.boundary
        (simple_ok a.surface a.poolOK a.seq) h.1 emb
      obtain ⟨⟨v,t⟩,mv,rfl⟩ := List.mem_map.mp mk
      exact ih (h.2 _ mv) e
    | far b => exact wide_ok a (b:=b) h emb
    | order ts j => exact order_ok (ts:=ts) (a:=j) a.surface a.mark (fixed13 a) h emb
    | disjoint b c k => exact separate_ok a (b:=b) (c:=c) (k:=k) h emb
    | origin ts => exact allVeto_ok a (ts:=ts) h emb
    | pattern x => exact hit_ok a (h:=x) h emb
    | ref i =>
      have v : refs[i]? = some L := by simpa [verify] using h
      exact r L (List.mem_of_getElem? v) a emb

end DiskCover.TwentyTwo.Tree13
