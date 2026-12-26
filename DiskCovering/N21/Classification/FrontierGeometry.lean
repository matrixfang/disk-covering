import DiskCovering.N21.Classification.SearchCut
import DiskCovering.N21.Classification.Start21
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

#print axioms no_rim14
#print axioms compatible_ok
#print axioms simple_ok
#print axioms align14
end DiskCover.Frontier
