import DiskCovering.N21.Classification.FaceBudget
import DiskCovering.N21.Classification.ProofDag
import DiskCovering.N21.Classification.PatternGuard
import DiskCovering.N21.Classification.Start21
import DiskCovering.N21.Classification.Origin21

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne ProofDag
variable {n : ℕ} {g : Mesh n} {R : List (Pair n)} {A : Pack n}

def rename (σ : Equiv.Perm (Fin n)) (x : Face n) : Face n :=
  (σ x.1,σ x.2.1,σ x.2.2)

def seen (g : Mesh n) (σ : Equiv.Perm (Fin n)) (x : Face n) :=
  ∃ y ∈ g.f, sides y = sides (rename σ x)

def embeds (g : Mesh n) (R : List (Pair n)) (A : Pack n) :=
  ∃ σ : Equiv.Perm (Fin n), (∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) ∧ ∀ x ∈ A, seen g σ x

def used (R : List (Pair n)) (A : Pack n) := vertices (occupied R A)

variable {σ : Equiv.Perm (Fin n)} {i j : Fin n}
theorem fixed {x y : Fin n} (hx : x ∉ used R A) (hy : y ∉ used R A)
    {a b} (e : (a,b) ∈ occupied R A) :
    Equiv.swap x y a = a ∧ Equiv.swap x y b = b := by
  have ha : a ∈ used R A := mem_union_left _ (mem_image.mpr ⟨_,e,rfl⟩)
  have hb : b ∈ used R A := mem_union_right _ (mem_image.mpr ⟨_,e,rfl⟩)
  exact ⟨Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction),
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)⟩

theorem fresh {x y : Fin n} (hx : x ∉ used R A) (hy : y ∉ used R A)
    (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) (ok : ∀ f ∈ A, seen g σ f)
    (p : (j,i) ∈ occupied R A) (t : seen g σ (i,j,x)) :
    embeds g R (insert (i,j,y) A) := by
  refine ⟨(Equiv.swap x y).trans σ,?_,?_⟩
  · rintro ⟨a,b⟩ m
    have q := fixed hx hy (a:=b) (b:=a)
      (mem_union_right _ (mem_image.mpr ⟨(a,b),List.mem_toFinset.mpr m,rfl⟩))
    simpa only [Equiv.trans_apply,q.1,q.2] using
      (show σ a=a ∧ σ b=b from rim _ m)
  intro f m
  rcases mem_insert.mp m with rfl|m
  · have q := fixed hx hy p
    simpa only [seen,rename,Equiv.trans_apply,q.1,q.2,Equiv.swap_apply_right] using t
  obtain ⟨a,b,c⟩ := f
  have side {e} (k : e ∈ sides (a,b,c)) : e ∈ occupied R A :=
    mem_union_left _ (mem_biUnion.mpr ⟨_,m,k⟩)
  have q := fixed hx hy (a:=a) (b:=b) (side (by simp [sides]))
  have r := fixed hx hy (a:=b) (b:=c) (side (by simp [sides]))
  simpa only [seen,rename,Equiv.trans_apply,q.1,q.2,r.2] using ok _ m

theorem extend (surf : Surface g) (boundary : g.b=R.toFinset)
    (job : (i,j) ∈ pending (occupied R A))
    (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) (ok : ∀ f ∈ A, seen g σ f) :
    ∃ k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ seen g σ (i,j,k) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp job
  have p : (j,i) ∈ occupied R A := by
    obtain ⟨⟨v,w⟩,h,e⟩ := mem_image.mp a
    simp at e
    exact e.1 ▸ e.2 ▸ h
  have target : (σ i,σ j) ∈ g.f.biUnion sides := by
    rcases mem_union.mp p with h|h
    · obtain ⟨f,m,k⟩ := mem_biUnion.mp h
      obtain ⟨y,t,l⟩ := ok _ m
      have back : (σ j,σ i) ∈ g.f.biUnion sides := by
        refine mem_biUnion.mpr ⟨y,t,?_⟩
        rw [l,sides_mem]
        rw [sides_mem] at k
        obtain ⟨d1,d2,d3⟩ := f
        simpa [sideOf,rename] using k
      apply (surf.2.2.1 _ back).mpr
      intro bad
      rw [boundary] at bad
      obtain ⟨x,y⟩ := rim _ (List.mem_toFinset.mp bad)
      have ej : σ j=j := σ.injective x
      have ei : σ i=i := σ.injective y
      rw [ej,ei] at bad
      exact b (mem_union_right _ (mem_image.mpr ⟨(j,i),bad,rfl⟩))
    obtain ⟨⟨v,w⟩,m,e⟩ := mem_image.mp h
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨x,y⟩ := rim _ (List.mem_toFinset.mp m)
    simp only at x y
    rw [x,y]
    exact surf.2.1 (boundary.symm ▸ m)
  obtain ⟨x,m,h⟩ := mem_biUnion.mp target
  obtain ⟨k,ij,jk,ki,q⟩ := rotate_set (sides_mem.mp h) (surf.2.2.2 _ m)
  obtain ⟨v,rfl⟩ := σ.surjective k
  exact ⟨v,fun e => ij (congrArg σ e),fun e => jk (congrArg σ e),
    fun e => ki (congrArg σ e),x,m,q⟩

-- A selected job can depend on the state. Only one previously unseen
-- label must be tried, regardless of how many slots are still available.
def choices (R : List (Pair n)) (A : Pack n) (i j : Fin n) (fresh : Option (Fin n))
    (keep : Pack n → Bool) (ys : List (Pack n)) :=
  decide ((i,j) ∈ pending (occupied R A) ∧
    (∀ k : Fin n, k ∉ used R A → ∃ v, fresh = some v ∧ v ∉ used R A) ∧
    ∀ k : Fin n, (k ∈ used R A ∨ fresh = some k) → j ≠ k → k ≠ i →
      keep (insert (i,j,k) A) = true → insert (i,j,k) A ∈ ys)

def rules (surf : Surface g) (boundary : g.b=R.toFinset)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true) :
    Rule (Pack n) (Pair n × Option (Fin n)) (embeds g R) where
  check := fun A c ys => choices R A c.1.1 c.1.2 c.2 keep ys
  sound := by
    rintro A ⟨⟨i,j⟩,opt⟩ ys ok ⟨σ,rim,h⟩
    change choices R A i j opt keep ys = true at ok
    rw [choices,decide_eq_true_eq] at ok
    obtain ⟨p,t,b⟩ := ok
    obtain ⟨k,_,jk,ki,x⟩ := extend surf boundary p rim h
    have e : (j,i) ∈ occupied R A := by
      obtain ⟨⟨a,c⟩,m,r⟩ := mem_image.mp (mem_sdiff.mp p).1
      simp at r
      exact r.1 ▸ r.2 ▸ m
    by_cases q : k ∈ used R A
    · have a : embeds g R (insert (i,j,k) A) := by
        refine ⟨σ,rim,?_⟩
        intro f m
        rcases mem_insert.mp m with rfl|m
        · exact x
        exact h _ m
      exact ⟨_,b k (.inl q) jk ki (valid _ a),a⟩
    obtain ⟨v,l,w⟩ := t _ q
    have a := fresh q w rim h e x
    have jv : j ≠ v := by
      rintro rfl
      exact w (mem_union_left _ (mem_image.mpr ⟨_,e,rfl⟩))
    have vi : v ≠ i := by
      rintro rfl
      exact w (mem_union_right _ (mem_image.mpr ⟨_,e,rfl⟩))
    exact ⟨_,b v (.inr l) jv vi (valid _ a),a⟩

theorem eliminate (surf : Surface g) (boundary : g.b=R.toFinset)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true)
    {ns : List (Node (Pack n) (Pair n × Option (Fin n)))} {xs}
    (h : run (rules surf boundary keep valid) [] ns = some (∅::xs)) : False := by
  apply root _ h
  exact ⟨Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne FaceProjection ProofDag Real
variable {n : ℕ} {g : Mesh n} {R : List (Pair n)} {A : Pack n}
variable {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}

structure Hit (n : ℕ) where
  id : ℕ
  shift : Fin 14
  rev : Bool
  inner : Fin 7 → Fin n

def Matches (A : Pack n) (v : ℕ → Fin n) (f : Pattern) :=
  decide (∀ face ∈ f, ∃ x ∈ A, ∀ i ∈ face, v i=x.1 ∨ v i=x.2.1 ∨ v i=x.2.2)

def checkHitEntries (entries : List Pattern) (A : Pack n) (h : Hit n) : Bool :=
  if k : 14 ≤ n then
    match entries[h.id]? with
    | none => false
    | some f => Matches A (naming k h.shift h.rev h.inner) f
  else false

abbrev checkHit (book : Book) (A : Pack n) (h : Hit n) : Bool :=
  checkHitEntries book.entries A h

theorem passes {σ : Equiv.Perm (Fin n)} {x : Face n} (a : seen g σ x) :
    ∃ y ∈ g.f, ∀ v, (v=x.1 ∨ v=x.2.1 ∨ v=x.2.2) →
      σ v=y.1 ∨ σ v=y.2.1 ∨ σ v=y.2.2 := by
  obtain ⟨y,m,l⟩ := a
  refine ⟨y,m,?_⟩
  intro v h
  have b : ∃ w, (σ v,w) ∈ sides y := by
    rw [l]
    rcases h with rfl|rfl|rfl
    · exact ⟨_,mem_insert_self _ _⟩
    · exact ⟨_,mem_insert_of_mem (mem_insert_self _ _)⟩
    · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  obtain ⟨w,k⟩ := b
  obtain ⟨i,j,t⟩ := y
  simp only [sides,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at k
  exact k.imp And.left (fun h => h.imp And.left And.left)

def Aligned (R : List (Pair n)) (u : ℕ → Fin n) :=
  ∀ i < 14, (u i).val=i ∧ ∃ e ∈ R, e.1=u i

theorem checkHit_ok (book : Book) (h : Hit n) (w : Witness g z s) (lt : s < limit)
    (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) (seq : Aligned R u)
    (hit : checkHit book A h) : ¬ embeds g R A := by
  unfold checkHit checkHitEntries at hit
  split at hit
  · rename_i k
    cases e : book.entries[h.id]? with
    | none => simp [e] at hit
    | some f =>
      rw [e] at hit
      let v := naming k h.shift h.rev h.inner
      change Matches A v f = true at hit
      rw [Matches,decide_eq_true_eq] at hit
      rintro ⟨σ,rim,ok⟩
      apply orbit (book.sound _ (List.mem_of_getElem? e)) lt w a lap h.shift h.rev (σ ∘ v)
      · intro i hi
        obtain ⟨val,r,m,l⟩ := seq (slot h.shift h.rev i) (Nat.mod_lt _ (by decide))
        have p : v i = u (slot h.shift h.rev i) := by
          apply Fin.ext
          simpa only [v,naming,ite_eq_left hi] using val.symm
        rw [Function.comp_apply,p,← l,(rim _ m).1]
      intro face m
      obtain ⟨x,t,b⟩ := hit _ m
      obtain ⟨y,my,c⟩ := passes (ok _ t)
      exact ⟨y,my,fun i hi => c _ (b i hi)⟩
  · contradiction

inductive Step (n : ℕ) where
  | branch (side : Pair n) (fresh : Option (Fin n))
  | cut (hit : Hit n)

def check (R : List (Pair n)) (book : Book) (keep : Pack n → Bool)
    (A : Pack n) (c : Step n) (ys : List (Pack n)) :=
  match c with
  | .branch (i,j) fresh => choices R A i j fresh keep ys
  | .cut h => checkHit book A h

theorem states (book : Book) (surf : Surface g) (boundary : g.b=R.toFinset)
    (w : Witness g z s) (lt : s < limit) (a : Arcs z s 14 u θ)
    (lap : θ 14=θ 0+2*π) (seq : Aligned R u)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true)
    {ns : List (Node (Pack n) (Step n))} {xs}
    (done : execute (check R book keep) [] ns = some xs) : ∀ A ∈ xs, ¬ embeds g R A := by
  have sound : ∀ A c ys, check R book keep A c ys = true →
      embeds g R A → ∃ y ∈ ys, embeds g R y := by
    intro A c ys k m
    cases c with
    | cut hit => exact (checkHit_ok book hit w lt a lap seq k m).elim
    | branch p opt => exact (rules surf boundary keep valid).sound _ (p,opt) ys k m
  exact run_ok (⟨check R book keep,sound⟩ : Rule _ _ (embeds g R)) (by simp) done

theorem replay (book : Book) (surf : Surface g) (boundary : g.b=R.toFinset)
    (w : Witness g z s) (lt : s < limit) (a : Arcs z s 14 u θ)
    (lap : θ 14=θ 0+2*π) (seq : Aligned R u)
    (keep : Pack n → Bool) (valid : ∀ A, embeds g R A → keep A = true)
    {ns : List (Node (Pack n) (Step n))} {xs}
    (done : execute (check R book keep) [] ns = some (∅::xs)) : False := by
  apply states book surf boundary w lt a lap seq keep valid done ∅ (by simp)
  exact ⟨Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real ProofDag
variable {n : ℕ} {g : Mesh n} {A : Pack n} {z : Layout n} {u : ℕ → Fin n}
variable {s : ℝ} {θ : ℕ → ℝ} {σ : Equiv.Perm (Fin n)}


theorem side_relabel {x : Face n} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (σ a,σ b) ∈ sides (rename σ x) ↔ (a,b) ∈ sides x := by
  obtain ⟨i,j,k⟩ := x
  simp [sides,rename]

def compatible (A : Pack n) :=
  decide (∀ x ∈ A, ∀ y ∈ A, ∀ e ∈ sides x, e ∈ sides y → sides x = sides y)

theorem compatible_ok {R} (surf : Surface g) (h : embeds g R A) : compatible A = true := by
  obtain ⟨σ,_,ok⟩ := h
  rw [compatible,decide_eq_true_eq]
  rintro x m y l ⟨i,j⟩ a b
  obtain ⟨p,hp,r⟩ := ok _ m
  obtain ⟨q,hq,t⟩ := ok _ l
  have e : p=q := surf.1 _ hp _ hq (σ i,σ j)
    (sides_mem.mp (r.symm ▸ (side_relabel σ i j).mpr a))
    (sides_mem.mp (t.symm ▸ (side_relabel σ i j).mpr b))
  subst q
  ext ⟨v,w⟩
  rw [← side_relabel σ,← side_relabel (x:=y) σ,← r,← t]

def simple (A : Pack n) :=
  compatible A && decide (∀ x ∈ A, ∀ e ∈ sides x, permitted n 14 9 e.1 e.2 = true)

theorem simple_ok (surf : Surface g) (poolOK : g.f ⊆ pool (permitted n 14 9))
    (seq : Aligned (cycle n 14) u) (A : Pack n) (h : embeds g (cycle n 14) A) :
    simple A = true := by
  rw [simple,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨compatible_ok surf h,?_⟩
  obtain ⟨σ,rim,ok⟩ := h
  have fix (i : Fin n) (b : i.val < 14) : σ i=i := by
    obtain ⟨v,e,m,l⟩ := seq _ b
    have q : e.1=i := l.trans (Fin.ext v)
    exact q ▸ (rim _ m).1
  rintro x a ⟨i,j⟩ b
  by_cases p : 14 ≤ i.val
  · exact decide_eq_true (.inl p)
  by_cases q : 14 ≤ j.val
  · exact decide_eq_true (.inr (.inl q))
  obtain ⟨y,k,r⟩ := ok _ a
  have e := (side_relabel σ _ _).mpr b
  rw [← r,fix i (by omega),fix j (by omega),sides_mem] at e
  obtain ⟨i',j',k'⟩ := y
  obtain ⟨_,_,_,_,e1,e2,e3⟩ := mem_filter.mp (poolOK k)
  rcases e with e|e|e <;> rw [e] <;> assumption

theorem align14 (seq : ∀ i < 14, (u i).val=i) :
    Aligned (cycle _ 14) u := by
  intro i hi
  have h := seq _ hi
  have hn := (u i).isLt
  refine ⟨h,?_⟩
  have b : i < n := by omega
  unfold cycle
  refine ⟨(⟨i,b⟩,if q : i+1 < 14 ∧ i+1 < n then ⟨i+1,q.2⟩ else ⟨0,by omega⟩),List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩,?_⟩
  · rw [dite_eq_left b]
  · exact Fin.ext h.symm

theorem facts {R : List (Pair n)} {allow : Fin n → Fin n → Bool}
    (m : g ∈ generate R allow) : g.b=R.toFinset ∧ g.f ⊆ pool allow := by
  unfold generate at m
  obtain ⟨T,p,rfl⟩ := mem_image.mp m
  exact ⟨rfl,(fill_fits (empty_subset _) p).2.1⟩

set_option maxHeartbeats 1200000 in
theorem no_rim14 {g : Mesh 21} (d : Disk g) (w : FeasibleBelow limit g)
    (size : g.b.card=14) (book : FaceProjection.Book)
    {ns : List (Node (Pack 21) (Step 21))} {xs}
    (done : execute (check (cycle 21 14) book simple) [] ns = some (∅::xs)) : False := by
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,_⟩ :=
    generate_best d w span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  have map := transfer iso f
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap
  have a : Arcs (y ∘ σ.symm) r 14 (σ ∘ u) θ := by
    simpa [Arcs] using arcs
  have aligned := align14 (u:=σ ∘ u) seq
  exact replay book surf bd map small a lap aligned _
    (simple_ok surf p aligned) done

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n : ℕ} {g : Mesh n} {A : Pack n} {R : List (Pair n)}
variable {σ : Equiv.Perm (Fin n)}

def relSide (σ : Equiv.Perm (Fin n)) (e : Pair n) := (σ e.1,σ e.2)

theorem sides_bound (ok : ∀ f ∈ A, seen g σ f) :
    (A.biUnion sides).image (relSide σ) ⊆ g.f.biUnion sides := by
  intro e h
  obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp h
  obtain ⟨x,m,t⟩ := mem_biUnion.mp he
  obtain ⟨y,k,q⟩ := ok _ m
  refine mem_biUnion.mpr ⟨y,k,?_⟩
  rw [q]
  exact (side_relabel σ _ _).mpr t

theorem outstanding (surf : Surface g) (boundary : g.b=R.toFinset)
    (h : embeds g R A) :
    (A.biUnion sides).card + (pending (occupied R A)).card ≤ 3*g.f.card := by
  obtain ⟨σ,rim,ok⟩ := h
  have inc : (A.biUnion sides ∪ pending (occupied R A)).image (relSide σ) ⊆
      g.f.biUnion sides := by
    rw [image_union]
    apply union_subset (sides_bound ok)
    intro e he
    obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp he
    obtain ⟨k,_,_,_,x,l,r⟩ := extend surf boundary p rim ok
    refine mem_biUnion.mpr ⟨x,l,?_⟩
    rw [r]
    exact mem_insert_self _ _
  have inj : Function.Injective (relSide σ) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [relSide] using h
  have dis : Disjoint (A.biUnion sides) (pending (occupied R A)) :=
    disjoint_left.mpr fun e a b => (mem_sdiff.mp b).2 (mem_union_left _ a)
  have k := card_le_card inc
  rw [card_image_of_injective _ inj,card_union_of_disjoint dis] at k
  apply k.trans
  rw [mul_comm]
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=g.f) (fun x _ => show (sides x).card ≤ 3 from by
    unfold sides
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (by simp))))

theorem over (surf : Surface g) (boundary : g.b=R.toFinset) (fuel : g.f.card ≤ 26)
    (full : 78 ≤ (A.biUnion sides).card) {e : Pair n} (job : e ∈ pending (occupied R A)) :
    ¬ embeds g R A := by
  intro h
  have k := outstanding surf boundary h
  have p := card_pos.mpr (show (pending (occupied R A)).Nonempty from ⟨_,job⟩)
  omega

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {i j k : Fin n} {L : List (Face n)}

-- Use lists in the kernel, exposing finite sets only to the semantics.
def hasSide (L : List (Face n)) (i j : Fin n) :=
  L.any fun x => decide (sideOf (i,j) x)

theorem has_iff : hasSide L i j = true ↔ (i,j) ∈ L.toFinset.biUnion sides := by
  simp [hasSide,sides_mem]

def occ (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) :=
  hasSide L i j || decide ((j,i) ∈ R)

theorem occ_iff : occ R L i j = true ↔ (i,j) ∈ occupied R L.toFinset := by
  simp only [occ,Bool.or_eq_true,has_iff,decide_eq_true_eq,occupied,mem_union]
  have eq : (i,j) ∈ R.toFinset.image Prod.swap ↔ (j,i) ∈ R := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,p,e⟩ := mem_image.mp h
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact List.mem_toFinset.mp p
    intro h
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr h,rfl⟩
  rw [eq]

def demand (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) :=
  occ R L j i && !occ R L i j

theorem demand_ok (p : demand R L i j) : (i,j) ∈ pending (occupied R L.toFinset) := by
  simp [demand] at p
  exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,occ_iff.mp p.1,rfl⟩,
    fun h => Bool.eq_false_iff.mp p.2 (occ_iff.mpr h)⟩

def below (R : List (Pair n)) (L : List (Face n)) (m : ℕ) :=
  (R.all fun e => decide (e.1.val < m ∧ e.2.val < m)) &&
  L.all fun x => decide (x.1.val < m ∧ x.2.1.val < m ∧ x.2.2.val < m)

theorem below_ok {m : ℕ} (h : below R L m) (p : i ∈ used R L.toFinset) :
    i.val < m := by
  simp only [below,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have q (e) (k : e ∈ occupied R L.toFinset) : e.1.val < m ∧ e.2.val < m := by
    rcases mem_union.mp k with side|side
    · obtain ⟨x,t,v⟩ := mem_biUnion.mp side
      obtain ⟨a,b,c⟩ := h.2 _ (List.mem_toFinset.mp t)
      rcases sides_mem.mp v with rfl|rfl|rfl
      · exact ⟨a,b⟩
      · exact ⟨b,c⟩
      exact ⟨c,a⟩
    obtain ⟨x,r,rfl⟩ := mem_image.mp side
    exact (h.1 x (List.mem_toFinset.mp r)).symm
  rcases mem_union.mp p with t|t <;> obtain ⟨e,r,rfl⟩ := mem_image.mp t
  · exact (q _ r).1
  exact (q _ r).2

-- Checking only the two new sides suffices. Existing sides cannot
-- already belong to this same triangle, since the job is pending.
theorem new_side {L : List (Face n)} (p : demand R L i j)
    (c : compatible (insert (i,j,k) L.toFinset)) {e : Pair n}
    (t : e ∈ sides (i,j,k)) : e ∉ L.toFinset.biUnion sides := by
  intro m
  obtain ⟨x,r,a⟩ := mem_biUnion.mp m
  rw [compatible,decide_eq_true_eq] at c
  have v := c _ (mem_insert_self _ _) _ (mem_insert_of_mem r) _ t a
  apply (mem_sdiff.mp (demand_ok p)).2
  exact mem_union_left _ (mem_biUnion.mpr ⟨x,r,v ▸ (show (i,j) ∈ sides (i,j,k) by simp [sides])⟩)

def legal (L : List (Face n)) (i j k : Fin n) :=
  decide (j ≠ k ∧ k ≠ i) && permitted n 14 9 j k && permitted n 14 9 k i &&
    !hasSide L j k && !hasSide L k i

theorem legal_ok (p : demand R L i j) (a : j ≠ k) (b : k ≠ i)
    (ok : simple (insert (i,j,k) L.toFinset)) : legal L i j k := by
  simp only [simple,Bool.and_eq_true,decide_eq_true_eq] at ok
  have w := ok.2 _ (mem_insert_self _ _)
  simp [legal]
  simp only [Bool.eq_false_iff]
  exact ⟨⟨⟨⟨⟨a,b⟩,w (j,k) (by simp [sides])⟩,w (k,i) (by simp [sides])⟩,
    fun h => new_side p ok.1 (e:=(j,k)) (by simp [sides]) (has_iff.mp h)⟩,fun h => new_side p ok.1 (e:=(k,i)) (by simp [sides]) (has_iff.mp h)⟩


def expand (R : List (Pair n)) (L : List (Face n)) (i j : Fin n) (m : ℕ)
    (ks : List (Fin n)) :=
  demand R L i j && below R L m &&
    (List.finRange n).all fun k => !(decide (k.val ≤ m) && legal L i j k) || ks.contains k

def children (L : List (Face n)) (i j : Fin n) (ks : List (Fin n)) :=
  ks.map fun k => insert (i,j,k) L.toFinset

theorem expand_ok {m} {ks : List (Fin n)} (h : expand R L i j m ks) (lt : m < n) :
    choices R L.toFinset i j (some ⟨m,lt⟩)
      simple (children L i j ks) = true := by
  simp only [expand,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨p,b⟩,c⟩ := h
  rw [choices,decide_eq_true_eq]
  refine ⟨demand_ok p,?_,?_⟩
  · intro k missing
    exact ⟨_,rfl,fun u => (Nat.lt_irrefl m) (below_ok b u)⟩
  intro k e jk ki test
  have l : k.val ≤ m := by
    rcases e with u|u
    · exact (below_ok b u).le
    obtain rfl := Option.some.inj u
    exact le_rfl
  have v := c k (by simp)
  rw [decide_eq_true l,legal_ok p jk ki test] at v
  have mem : k ∈ ks := by simpa using v
  exact List.mem_map.mpr ⟨k,mem,rfl⟩

theorem branch {m} {ks : List (Fin n)} (surf : Surface g) (boundary : g.b=R.toFinset)
    (valid : ∀ A, embeds g R A → simple A = true)
    (h : expand R L i j m ks) (emb : embeds g R L.toFinset) :
    ∃ k ∈ ks, embeds g R ((i,j,k)::L).toFinset := by
  simp only [List.toFinset_cons]
  by_cases lt : m<n
  · obtain ⟨y,p,q⟩ := (rules surf boundary simple valid).sound
      L.toFinset ((i,j),some ⟨m,lt⟩) (children L i j ks) (expand_ok h lt) emb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp p
    exact ⟨k,hk,q⟩
  simp only [expand,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨σ,rim,ok⟩ := emb
  obtain ⟨k,_,jk,ki,x⟩ := extend surf boundary (demand_ok h.1.1) rim ok
  have a : embeds g R (insert (i,j,k) L.toFinset) := by
    refine ⟨σ,rim,?_⟩
    intro f t
    rcases mem_insert.mp t with rfl|t
    · exact x
    exact ok _ t
  have v := h.2 k (by simp)
  rw [decide_eq_true (show k.val ≤ m by omega),legal_ok h.1.1 jk ki (valid _ a)] at v
  exact ⟨k,by simpa using v,a⟩

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {i j k : Fin n} {L : List (Face n)}

def Counted (L : List (Face n)) := (L.toFinset.biUnion sides).card = 3*L.length

theorem counted_nil : Counted ([] : List (Face n)) := by simp [Counted]

theorem counted_cons (p : demand R L i j) (a : j ≠ k) (b : k ≠ i)
    (ok : simple (insert (i,j,k) L.toFinset)) (old : Counted L) :
    Counted ((i,j,k)::L) := by
  have c := (Bool.and_eq_true _ _).mp ok |>.1
  have dis : Disjoint (sides (i,j,k)) (L.toFinset.biUnion sides) :=
    disjoint_left.mpr fun _ m => new_side p c m
  have count : (sides (i,j,k)).card = 3 := by
    simp [sides,a,b,Ne.symm b]
  unfold Counted at *
  rw [List.toFinset_cons,biUnion_insert,card_union_of_disjoint dis,count,old,List.length_cons]
  omega

def exhausted (R : List (Pair n)) (L : List (Face n)) (fuel : ℕ) (jobs : List (Pair n)) :=
  decide (3*fuel < 3*L.length + jobs.length) && decide jobs.Nodup &&
    jobs.all fun e => demand R L e.1 e.2

theorem exhausted_ok {fuel} {jobs : List (Pair n)} (surf : Surface g)
    (boundary : g.b=R.toFinset) (size : g.f.card ≤ fuel) (count : Counted L)
    (h : exhausted R L fuel jobs) : ¬ embeds g R L.toFinset := by
  intro emb
  have q := outstanding surf boundary emb
  simp only [exhausted,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have sub : jobs.toFinset ⊆ pending (occupied R L.toFinset) := by
    rintro ⟨i,j⟩ p
    exact demand_ok (h.2 _ (List.mem_toFinset.mp p))
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup h.1.2] at le
  rw [show _ = 3*L.length from count] at q
  have := h.1.1
  omega

def viable (g : Mesh n) (R : List (Pair n)) (L : List (Face n)) :=
  Counted L ∧ embeds g R L.toFinset

def splitCheck (R : List (Pair n)) (L : List (Face n)) (i j : Fin n)
    (m : ℕ) (ks : List (Fin n)) :=
  expand R L i j m ks && ks.all fun k => decide (j ≠ k ∧ k ≠ i)

theorem split_ok {m} {ks : List (Fin n)} (surf : Surface g) (boundary : g.b=R.toFinset)
    (valid : ∀ A, embeds g R A → simple A = true)
    (h : splitCheck R L i j m ks) (emb : viable g R L) :
    ∃ k ∈ ks, viable g R ((i,j,k)::L) := by
  simp only [splitCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨k,t,e⟩ := branch surf boundary valid h.1 emb.2
  refine ⟨k,t,?_,e⟩
  rw [List.toFinset_cons] at e
  have p := h.1
  simp only [expand,Bool.and_eq_true] at p
  exact counted_cons p.1.1 (h.2 k t).1 (h.2 k t).2 (valid _ e) emb.1

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {i j v : Fin n} {L : List (Face n)}
variable {σ : Equiv.Perm (Fin n)} {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

def touch (x : Face n) (i : Fin n) := i == x.1 || i == x.2.1 || i == x.2.2

def linkAt (L : List (Face n)) (t : ℕ) (i j : Fin n) :=
  match L[t]? with
  | some x => touch x i && touch x j
  | none => false

theorem edge_at {t : ℕ} (ok : ∀ f ∈ L.toFinset, seen g σ f)
    (h : linkAt L t i j) : edge g (σ i) (σ j) := by
  unfold linkAt at h
  cases e : L[t]? with
  | none => simp [e] at h
  | some x =>
    obtain ⟨y,m,c⟩ := passes (ok _ (List.mem_toFinset.mpr (List.mem_of_getElem? e)))
    simp [e,touch,or_assoc] at h
    exact ⟨y,m,by simpa using c _ h.1,by simpa using c _ h.2⟩

theorem fixed_owner (seq : Aligned R u) (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2)
    (hi : i.val < 14) : σ i = u i.val := by
  obtain ⟨a,e,m,h⟩ := seq i.val hi
  have q : e.1=i := h.trans (Fin.ext a)
  exact (congrArg σ q.symm).trans ((rim e m).1.trans h)

def far (L : List (Face n)) (i j v : Fin n) (a b : ℕ) :=
  decide (i.val < j.val ∧ j.val < 14 ∧ 4 < min (j.val-i.val) (14-(j.val-i.val))) &&
    linkAt L a i v && linkAt L b v j

theorem far_ok {a b} (seq : Aligned R u) (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) (h : far L i j v a b) :
    ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  simp only [far,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ij,jl,d⟩,x⟩,y⟩ := h
  have p := edge_at ok x
  have q := edge_at ok y
  rw [fixed_owner seq rim (ij.trans jl)] at p
  rw [fixed_owner seq rim jl] at q
  have := shared lt w arcs lap ij jl p q (by decide)
  omega

end DiskCover.Frontier
