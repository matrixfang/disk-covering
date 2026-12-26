import DiskCovering.N21.Classification.PatternGuard
import DiskCovering.N21.Classification.OrbitBan
import DiskCovering.N21.Classification.AnchorBan
import DiskCovering.N21.Classification.NonCrossing
import DiskCovering.N21.Classification.FaceBudget
import DiskCovering.N21.Classification.Closed21
import DiskCovering.N21.Classification.Debt21
import DiskCovering.N21.Classification.Start21
import DiskCovering.N21.Classification.Radial21
import DiskCovering.N21.Classification.Six21
import DiskCovering.N21.Classification.Origin21
import DiskCovering.N21.Classification.Windows21
import DiskCovering.N11.Classification.Unique

namespace DiskCover.TwentyOne
open Finset Plantri Plantri.FixedRim
variable {n l : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}
def short (l : ℕ) (A : Pack n) : Bool :=
  decide (∀ i j v : Fin n, i.val < j.val → j.val < l →
    edge (mesh [] A) i v → edge (mesh [] A) v j →
    min (j.val-i.val) (l-(j.val-i.val)) + 10 ≤ l)

theorem short_ok {u : ℕ → Fin n} {θ : ℕ → ℝ}
    (w : Witness h z s) (lt : s < limit) (size : l ≤ 15)
    (arcs : Arcs z s l u θ) (lap : θ l = θ 0 + 2*Real.pi)
    (seq : ∀ i < l, (u i).val = i) (A : Pack n) (sub : A ⊆ h.f) :
    short l A = true := by
  rw [short,decide_eq_true_eq]
  intro i j v ij jl a b
  have lift {x y : Fin n} (m : edge (mesh [] A) x y) : edge h x y := by
    obtain ⟨f,m,p⟩ := m
    exact ⟨f,sub m,p⟩
  apply shared lt w arcs lap ij jl (v:=v) _ _ size
  · rw [show u i.val = i from Fin.ext (seq i.val (ij.trans jl))]
    exact lift a
  rw [show u j.val = j from Fin.ext (seq j.val jl)]
  exact lift b

def once (A : Pack n) : Bool :=
  decide (∀ x ∈ A, ∀ y ∈ A, ∀ e : Pair n, sideOf e x → sideOf e y → x=y)

def accept (l : ℕ) (A : Pack n) :=
  decide ((owed (cycle n l) A).card + 3*A.card ≤ 3*(2*n-l-2)) && first l A && short l A && reserve l A && once A && room l A &&
  enough (cycle n l) A && planar l A && twoWings l A && avoid14 l A

def guardFaces (l : ℕ) (A : Pack n) :=
  accept l A && look (cycle n l) (pool (permitted n l 9)) (accept l) (2*n-l-2) A

def screened (book : FaceProjection.Book) (l : ℕ) (A : Pack n) :=
  FaceProjection.allow book l A && guardFaces l A

def localLayerWith (book : FaceProjection.Book) (n l : ℕ) :=
  compact (cycle n l) (permitted n l 9) (screened book l) (2*n-l-2)

def catalogue (book : FaceProjection.Book) := (Icc 12 14).biUnion (localLayerWith book 21)
def localLayer := localLayerWith FaceProjection.empty
def localCat := catalogue FaceProjection.empty

private theorem memberLocal (book : FaceProjection.Book) (l : ℕ) (h : Mesh 21) (a : 12 ≤ l) (b : l ≤ 14)
    (m : h ∈ localLayerWith book 21 l) : h ∈ catalogue book := by
  unfold catalogue
  rw [mem_biUnion]
  exact ⟨l,mem_Icc.mpr ⟨a,b⟩,m⟩

attribute [local irreducible] catalogue FixedRim.layer FixedRim.compact

theorem screened_preserved (book : FaceProjection.Book) {t : ℝ} (le : t ≤ limit) : ImprovementPreserved (catalogue book) t := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [limit])))
  obtain ⟨hb,e⟩ := rimOwners w
  have b := rim_range (witness_covers d w) hb (lt.trans_le le)
  rw [e] at b
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,mark⟩ :=
    generate_best d ⟨z,s,lt.trans_le le,w⟩ span (by omega) (by omega)
  have a : Arcs (y ∘ σ.symm) r g.b.card (σ ∘ u) θ := by
    simpa [Arcs] using arcs
  have test := short_ok (transfer iso f) small (by omega : g.b.card ≤ 15) a lap seq
  obtain ⟨v,hv⟩ := witness_origin d f
  have o : ∃ j, DiskCover.d (0,0) ((y ∘ σ.symm) j) ≤ r :=
    ⟨σ v,by simpa using hv⟩
  have subpool : h.f ⊆ pool (permitted 21 g.b.card 9) := by
    unfold layer generate at m
    obtain ⟨T,p,rfl⟩ := mem_image.mp m
    exact (fill_fits (empty_subset _) p).2.1
  have boundary : h.b = (cycle 21 g.b.card).toFinset := by
    unfold layer generate at m
    obtain ⟨T,p,rfl⟩ := mem_image.mp m
    rfl
  have uniq := unique_map iso d subpool
  have check (A : Pack 21) (sub : A ⊆ h.f) :
      accept g.b.card A = true := by
    rw [accept,Bool.and_eq_true]
    refine ⟨?_,avoid_ok (transfer iso f) small a lap seq A sub⟩
    rw [Bool.and_eq_true]
    refine ⟨?_,wings_ok (transfer iso f) small a lap seq A sub⟩
    rw [Bool.and_eq_true]
    refine ⟨?_,planar_ok d iso boundary A sub⟩
    rw [Bool.and_eq_true]
    refine ⟨?_,enough_ok (transfer iso f) small boundary A sub⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,once,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨debt_ok (allow:=permitted 21 g.b.card 9) d iso (by simpa only [layer] using m) sub,mark A sub⟩,test A sub⟩,reserve_ok (transfer iso f) small o a lap seq A sub⟩,
      fun x mx y my => uniq x (sub mx) y (sub my)⟩,room_ok (transfer iso f) small o a lap seq A sub⟩
  unfold layer at m
  have surf := liftSurface d iso m
  have sz : h.f.card ≤ 2*21-g.b.card-2 := by
    have t := face_le iso subpool
    have r := face_budget d
    have k := card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  have full (A : Pack 21) (sub : A ⊆ h.f) : screened book g.b.card A = true := by
    rw [screened,Bool.and_eq_true]
    refine ⟨FaceProjection.allow_ok book (transfer iso f) small a lap seq A sub,?_⟩
    rw [guardFaces,Bool.and_eq_true]
    have p : Surface (mesh (cycle 21 g.b.card) h.f) := by
      simpa only [Surface,mesh,boundary] using surf
    exact ⟨check A sub,look_ok p subpool sz (enough_ok (transfer iso f) small boundary) check sub⟩
  obtain ⟨x,mx,dom⟩ := compact_hit (fuel:=2*21-g.b.card-2) (keep:=screened book g.b.card) d iso m (by omega) full
  have k : x ∈ catalogue book := by
    apply memberLocal book g.b.card x b.1 _ mx
    omega
  exact ⟨x,k,dom.below ⟨z,s,lt,w⟩⟩

theorem local_preserved {t : ℝ} (le : t ≤ limit) : ImprovementPreserved localCat t :=
  screened_preserved FaceProjection.empty le

#print axioms screened_preserved
#print axioms short_ok
#print axioms local_preserved
end DiskCover.TwentyOne
