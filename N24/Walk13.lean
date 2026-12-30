import N24Reduce13
namespace DiskCover.TwentyFour.Tree13.Walk
open Plantri Plantri.FixedRim TwentyOne Real Frontier Project24B13
variable {g : Mesh 24} {z : Layout 24} {s : ℝ} {u : ℕ → Site} {θ : ℕ → ℝ}
variable {L : Faces}
def apart (p q : Site) :=
  decide (p.val < 13 ∧ q.val < 13 ∧
    (p.val+3 ≤ q.val ∧ q.val ≤ p.val+10 ∨ q.val+3 ≤ p.val ∧ p.val ≤ q.val+10))

theorem separated (a : Good g z s u θ) {F : Faces} {p q v : Site} {r t : ℕ}
    (h : apart p q) (l : linkAt F r p v) (m : linkAt F t q v) :
    ¬ embeds g rim F.toFinset := by
  simp only [apart,decide_eq_true_eq] at h
  have one {x y : Site} {i j : ℕ} (hx : x.val < 13) (hy : y.val < 13)
      (d : x.val + 3 ≤ y.val ∧ y.val ≤ x.val + 10)
      (e : linkAt F i x v) (f : linkAt F j y v) : ¬ embeds g rim F.toFinset := by
    by_cases lo : y.val = x.val+3
    · apply impossibleWindow a (b:=⟨x,y,v,i,j⟩)
      simp only [win,links,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨hx,hy⟩,e⟩,f⟩,by omega⟩
    by_cases hi : y.val = x.val+10
    · apply impossibleWindow a (b:=⟨y,x,v,j,i⟩)
      simp only [win,links,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨hy,hx⟩,f⟩,e⟩,by omega⟩
    apply wide_ok a (b:=⟨x,y,v,i,j⟩)
    simp only [wide,links,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨hx,hy⟩,e⟩,f⟩,by omega,by omega⟩
  exact h.2.2.elim (fun d => one h.1 h.2.1 d l m) (fun d => one h.2.1 h.1 d m l)

def vertices (f : Plantri.Face 24) : List Site := [f.1,f.2.1,f.2.2]

def shadow (L : Faces) (i j : Site) : List Site :=
  L.flatMap fun f =>
    let xs := vertices f
    if xs.any (fun p => apart p i || apart p j) then xs else []

theorem shadow_ok (a : Good g z s u θ) {i j k : Site}
    (h : k ∈ shadow L i j) : ¬ embeds g rim ((i,j,k)::L).toFinset := by
  obtain ⟨f,m,e⟩ := List.mem_flatMap.mp h
  obtain ⟨t,et⟩ := List.mem_iff_getElem?.mp m
  dsimp only at e
  split at e
  · rename_i test
    obtain ⟨p,mp,hp⟩ := List.any_eq_true.mp test
    have edge : linkAt ((i,j,k)::L) (t+1) p k := by
      simp only [linkAt,List.getElem?_cons_succ,et,Bool.and_eq_true]
      constructor
      · simpa [vertices,touch,or_assoc] using mp
      · simpa [vertices,touch,or_assoc] using e
    rcases Bool.or_eq_true _ _ |>.mp hp with h|h
    · exact separated a h edge (t:=0) (by simp [linkAt,touch])
    · exact separated a h edge (t:=0) (by simp [linkAt,touch])
  · simp at e

inductive Block where
  | arc (x p : Site) (t : ℕ)

def sector (p : Site) : List Site :=
  (List.range 8).map fun h => ⟨(p.val+3+h)%13,by omega⟩

theorem sector_ok : ∀ p : Site, p.val < 13 → ∀ k ∈ sector p, apart p k = true := by
  decide +kernel

def banned (L : Faces) (i j : Site) : Block → List Site
  | .arc x p t =>
    if (x == i || x == j) && decide (p.val < 13) && linkAt L t p x then sector p else []

theorem banned_ok (a : Good g z s u θ) {i j k : Site} {b : Block}
    (h : k ∈ banned L i j b) : ¬ embeds g rim ((i,j,k)::L).toFinset := by
  cases b with
  | arc x p t =>
    simp only [banned] at h
    split at h
    · rename_i hx
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hx
      apply separated a (v:=x) (r:=t+1) (t:=0) (sector_ok p hx.1.2 _ h)
      · simpa [linkAt] using hx.2
      · rcases hx.1.1 with rfl|rfl <;> simp [linkAt,touch]
    · simp at h

def narrow (L : Faces) (i j : Site) (m : ℕ) (bs : List Block) (ks : List Site) :=
  expand13 rim L i j m (ks ++ (bs.flatMap (banned L i j) ++ shadow L i j))

theorem narrow_ok (a : Good g z s u θ) {i j : Site} {m bs ks}
    (h : narrow L i j m bs ks) (emb : embeds g rim L.toFinset) :
    ∃ k ∈ ks, embeds g rim ((i,j,k)::L).toFinset := by
  obtain ⟨k,mk,e⟩ := branch13 a.surface a.boundary (simple_ok a.surface a.poolOK a.seq) h emb
  rcases List.mem_append.mp mk with t|t
  · exact ⟨k,t,e⟩
  rcases List.mem_append.mp t with t|t
  case inr => exact (shadow_ok a t e).elim
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp t
  exact (banned_ok a (b:=b) hb e).elim

inductive Tree where
  | split (i j : Site) (m : ℕ) (bs : List Block) (kids : List (Site × Tree))
  | order (ts : List (Claim 24)) (a : ℕ)
  | origin (ts : List RejectOrigin)
  | pattern (h : Hit13)
  | ref (idx : ℕ)

noncomputable def verify (refs : List Faces) : ℕ → Faces → Tree → Bool
  | 0,_,_ => false
  | fuel+1,L,t => match t with
    | .split i j m bs kids => narrow L i j m bs (kids.map Prod.fst) &&
        kids.all (fun child => verify refs fuel ((i,j,child.1)::L) child.2)
    | .order ts a => orderCut 13 L ts a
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
    | split i j m bs kids =>
      simp only [verify,Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨k,mk,e⟩ := narrow_ok a h.1 emb
      obtain ⟨⟨v,t⟩,mv,rfl⟩ := List.mem_map.mp mk
      exact ih (h.2 _ mv) e
    | order ts j => exact order_ok (ts:=ts) (a:=j) a.surface a.mark (fixed13 a) h emb
    | origin ts => exact allVeto_ok a (ts:=ts) h emb
    | pattern x => exact hit_ok a (h:=x) h emb
    | ref i =>
      have v : refs[i]? = some L := by simpa [verify] using h
      exact r L (List.mem_of_getElem? v) a emb

#print axioms checked
end DiskCover.TwentyFour.Tree13.Walk
