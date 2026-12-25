import DiskCovering.Reduction.BranchPrune

namespace DiskCover.Plantri.FixedRim
open Finset Reduction
variable {n : ℕ} {t : ℝ} {R : List (Pair n)} {U A T : Pack n}
    {r : Rule (Pack n)} {S : Finset (Pack n)}

def extend (U : Pack n) (e : Pair n) (A : Pack n) : Finset (Pack n) :=
  if ∃ x ∈ A, sideOf e x then {A}
  else (U.filter (sideOf e)).image (fun x => insert x A)

-- Merge across all parents at the same depth, before processing the next edge.
def stages (U : Pack n) (r : Rule (Pack n)) :
    List (Pair n) → Finset (Pack n) → Finset (Pack n)
  | [], S => S.biUnion (fill U [])
  | e :: es, S => stages U r es (trim r (S.biUnion (extend U e)))

def generatePruned (R : List (Pair n)) (allow : Fin n → Fin n → Bool)
    (r : Rule (Pack n)) (last : Rule (Mesh n)) : Finset (Mesh n) :=
  trim last ((stages (pool allow) r R {∅}).image (mesh R))

theorem fill_fits {es : List (Pair n)} (sub : A ⊆ U) (m : T ∈ fill U es A) :
    A ⊆ T ∧ Fits es U T := by
  induction es generalizing A with
  | nil =>
    obtain ⟨B,p,rfl⟩ := mem_image.mp m
    exact ⟨subset_union_left,union_subset sub ((mem_powerset.mp p).trans sdiff_subset),
      by simp⟩
  | cons e es ih =>
    rw [fill] at m
    have step (B : Pack n) (a : A ⊆ B) (b : B ⊆ U) (h : T ∈ fill U es B)
        (hit : ∃ x ∈ B, sideOf e x) : A ⊆ T ∧ Fits (e :: es) U T := by
      obtain ⟨l,u,v⟩ := ih b h
      refine ⟨a.trans l,u,?_⟩
      intro j mj
      rcases List.mem_cons.mp mj with rfl|p
      · obtain ⟨x,mx,s⟩ := hit
        exact ⟨x,l mx,s⟩
      exact v j p
    split at m
    · exact step _ (Subset.refl _) sub m (by assumption)
    obtain ⟨x,p,q⟩ := mem_biUnion.mp m
    obtain ⟨u,v⟩ := mem_filter.mp p
    exact step _ (subset_insert _ _) (insert_subset u sub) q ⟨x,mem_insert_self ..,v⟩

theorem stages_sub {es : List (Pair n)} (m : T ∈ stages U r es S) :
    ∃ A ∈ S, T ∈ fill U es A := by
  induction es generalizing S with
  | nil => exact mem_biUnion.mp m
  | cons e es ih =>
    obtain ⟨B,p,h⟩ := ih m
    obtain ⟨A,a,b⟩ := mem_biUnion.mp (Reduction.subset _ _ p)
    refine ⟨A,a,?_⟩
    unfold extend at b
    rw [fill]
    split
    · rename_i found
      rw [ite_eq_left found] at b
      exact (mem_singleton.mp b) ▸ h
    rename_i no
    rw [ite_eq_right no] at b
    obtain ⟨x,mx,rfl⟩ := mem_image.mp b
    exact mem_biUnion.mpr ⟨x,mx,h⟩

theorem stages_retain (safe : Sound r (Possible R U t))
    {es : List (Pair n)} (rest : ∀ e ∈ es, e ∈ R)
    (live : ∃ A ∈ S, Possible R U t A) :
    ∃ T ∈ stages U r es S, FeasibleBelow t (mesh R T) := by
  induction es generalizing S with
  | nil =>
    obtain ⟨A,m,T,a,p,w⟩ := live
    exact ⟨T,mem_biUnion.mpr ⟨A,m,fill_complete [] p.1 a (by simp)⟩,w⟩
  | cons e es ih =>
    rw [stages]
    apply ih (fun x h => rest x (List.mem_cons_of_mem _ h))
    apply retain safe
    obtain ⟨A,m,T,a,p,w⟩ := live
    have next (B : Pack n) (h : B ∈ extend U e A) (sub : B ⊆ T) :
        ∃ B ∈ S.biUnion (extend U e), Possible R U t B :=
      ⟨B,mem_biUnion.mpr ⟨A,m,h⟩,T,sub,p,w⟩
    by_cases q : ∃ x ∈ A, sideOf e x
    · exact next A (by simp [extend,q]) a
    obtain ⟨x,u,v⟩ := p.2 e (rest _ (by simp))
    apply next (insert x A) _ (insert_subset u a)
    rw [extend,ite_eq_right q]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨p.1 u,v⟩,rfl⟩

variable {allow : Fin n → Fin n → Bool} {last : Rule (Mesh n)}

theorem generated_subset :
    generatePruned R allow r last ⊆ generate R allow := by
  intro g m
  obtain ⟨T,h,rfl⟩ := mem_image.mp (Reduction.subset _ _ m)
  obtain ⟨A,a,p⟩ := stages_sub h
  rw [mem_singleton] at a
  subst A
  exact mem_image_of_mem (mesh R) p

-- Only existential preservation is required of the original generator.
theorem preserve_generation (start : ImprovementPreserved (generate R allow) t)
    (safe : Sound r (Possible R (pool allow) t))
    (finish : Sound last (FeasibleBelow t)) :
    ImprovementPreserved (generatePruned R allow r last) t := by
  intro better
  obtain ⟨g,m,w⟩ := start better
  obtain ⟨T,p,rfl⟩ := mem_image.mp m
  have fit := (fill_fits (empty_subset _) p).2
  have init : ∃ A ∈ ({∅} : Finset (Pack n)), Possible R (pool allow) t A :=
    ⟨∅,mem_singleton_self _,T,empty_subset _,fit,w⟩
  obtain ⟨B,b,q⟩ := stages_retain safe (es := R) (fun _ h => h) init
  exact retain finish ⟨_,mem_image_of_mem (mesh R) b,q⟩

#print axioms generated_subset
#print axioms stages_retain
#print axioms preserve_generation
end DiskCover.Plantri.FixedRim
