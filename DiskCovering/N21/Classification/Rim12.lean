import DiskCovering.N21.Classification.RimBranch
import DiskCovering.N21.Classification.Origin21
import DiskCovering.N21.Classification.Forest
namespace DiskCover.Rim12
open Plantri Plantri.FixedRim TwentyOne Frontier Real ProofDag
variable {n B : ℕ} {g : Mesh n} {L : List (Face n)} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {i j v : Fin n}

def wide (B : ℕ) (L : List (Face n)) (i j v : Fin n) (a b : ℕ) :=
  decide (i.val < j.val ∧ j.val < B ∧ B < min (j.val-i.val) (B-(j.val-i.val))+10) &&
    linkAt L a i v && linkAt L b v j

theorem wide_ok {a b} (size : B ≤ 15) (seq : ∀ i<B, (u i).val=i)
    (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s B u θ) (lap : θ B=θ 0+2*π) (h : wide B L i j v a b) :
    ¬ embeds g (cycle n B) L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  simp only [wide,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ij,jl,d⟩,x⟩,y⟩ := h
  have p := edge_at ok x
  have q := edge_at ok y
  have fix (i : Fin n) (hi : i.val<B) : σ i=u i.val :=
    (fixesCycle σ rim i hi).trans (Fin.ext (seq _ hi).symm)
  rw [fix _ (ij.trans jl)] at p
  rw [fix _ jl] at q
  exact d.not_ge (shared lt w arcs lap ij jl p q size)

def allNear (L : List (Face n)) (xs : List (Fin n × ℕ)) :=
  (List.finRange n).all fun v => if v.val<12 then true else
    match xs[v.val-12]? with
    | none => false
    | some (i,a) => decide (i.val<12) && linkAt L a i v

theorem near_ok {xs} (seq : ∀ i<12, (u i).val=i)
    (w : Witness g z s) (lt : s < limit) (arcs : Arcs z s 12 u θ) (lap : θ 12=θ 0+2*π)
    (origin : ∃ x, d (0,0) (z x) ≤ s) (test : allNear L xs) :
    ¬ embeds g (cycle n 12) L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  obtain ⟨x,c⟩ := origin
  obtain ⟨v,rfl⟩ := σ.surjective x
  have fix (i : Fin n) (hi : i.val<12) : σ i=u i.val :=
    (fixesCycle σ rim i hi).trans (Fin.ext (seq _ hi).symm)
  by_cases low : v.val<12
  · obtain ⟨ord,p⟩ := arcs v.val low
    have m := p _ ⟨le_rfl,ord⟩
    rw [← fix _ low] at m
    have q := diameter_sq m c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at t
    unfold limit at lt
    linarith
  have t := List.all_eq_true.mp test v (by simp)
  simp only [low,ite_false] at t
  split at t
  · contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  have p := edge_at ok t.2
  rw [fix _ t.1] at p
  exact origin_far w lt arcs lap c t.1 p

inductive Act (n : ℕ) where
  | split (i j : Fin n) (m : ℕ) (ks : List (Fin n))
  | span (i j v : Fin n) (a b : ℕ)
  | order (ts : List (Claim n)) (a : ℕ)
  | center (xs : List (Fin n × ℕ))
  | motif (hit : RimProjection.Match 12 n)

def test (book : RimProjection.Book 12) (L : List (Face n)) (c : Act n)
    (ys : List (List (Face n))) :=
  match c with
  | .split i j m ks => domain 12 L i j m ks && (ys == ks.map fun k => (i,j,k)::L)
  | .span i j v a b => wide 12 L i j v a b
  | .order ts a => orderCut 12 L ts a
  | .center xs => allNear L xs
  | .motif hit => RimProjection.hit book L.toFinset hit

def rules12 (book : RimProjection.Book 12) (rim : g.b=(cycle n 12).toFinset)
    (seq : ∀ i<12, (u i).val=i) (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 12 u θ) (lap : θ 12=θ 0+2*π)
    (origin : ∃ v, d (0,0) (z v) ≤ s) (mark : first 12 g.f)
    (surf : Surface g) (poolOK : g.f ⊆ pool (permitted n 12 9)) :
    Rule (List (Face n)) (Act n) (fun L => embeds g (cycle n 12) L.toFinset) where
  check := test book
  sound := by
    intro L c ys p emb
    cases c with
    | split i j m ks =>
      simp only [test,Bool.and_eq_true,beq_iff_eq] at p
      obtain ⟨k,t,a⟩ := domain_ok surf rim poolOK p.1 emb
      rw [p.2]
      exact ⟨_,List.mem_map.mpr ⟨k,t,rfl⟩,a⟩
    | span i j v a b =>
      exact (wide_ok (i:=i) (j:=j) (v:=v) (a:=a) (b:=b) (by decide) seq w lt arcs lap p emb).elim
    | order ts a =>
      exact (order_ok (ts:=ts) (a:=a) surf mark fixesCycle p emb).elim
    | center xs => exact (near_ok (xs:=xs) seq w lt arcs lap origin p emb).elim
    | motif hit => exact (RimProjection.hit_ok book hit w lt arcs lap seq fixesCycle p emb).elim

theorem noRim {g : Mesh 21} (disk : Disk g) (better : FeasibleBelow limit g)
    (size : g.b.card=12) (book : RimProjection.Book 12)
    (done : Refuted (test (n:=21) book) []) : False := by
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,mark⟩ :=
    generate_best disk better span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface disk iso m
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap mark
  have a : Arcs (y ∘ σ.symm) r 12 (σ ∘ u) θ := by simpa [Arcs] using arcs
  obtain ⟨v,hv⟩ := witness_origin disk f
  apply done _ (rules12 book bd seq (transfer iso f) small a lap
    ⟨σ v,by simpa using hv⟩ (mark _ (Finset.Subset.refl _)) surf p) rfl
  exact ⟨Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

#print axioms noRim
#print axioms wide_ok
#print axioms near_ok
end DiskCover.Rim12
