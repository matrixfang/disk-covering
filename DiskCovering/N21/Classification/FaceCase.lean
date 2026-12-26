import DiskCovering.N21.Classification.Survivor13
import DiskCovering.N21.Lower.ZoneBase
namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne
open DiskCover.FaceProjection Real

def triples {n} (L : List (Face n)) : Pattern :=
  L.reverse.map fun x => [x.1.val,x.2.1.val,x.2.2.val]

theorem cases_meet {n B : ℕ} [NeZero n] {L : List (Face n)} {t : ℝ}
    (p : ContinuousCase B L t) :
    ∃ (z : Layout n) (s : ℝ) (u : ℕ → Fin n) (θ : ℕ → ℝ),
      s < t ∧ (∀ i<n, (u i).val=i) ∧ Arcs z s B u θ ∧ θ B=θ 0+2*π ∧
      Meets z u s (triples L) := by
  obtain ⟨z,s,v,θ,lt,seq,a,lap,m⟩ := p
  let u := fun i => (⟨i%n,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin n)
  have id (i : Fin n) : u i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨z,s,u,θ,lt,fun _ h => Nat.mod_eq_of_lt h,?_,lap,?_⟩
  · intro i hi
    have e := id (v i)
    rw [seq i hi] at e
    rw [e]
    exact a i hi
  intro f hf
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨q,h,j,k⟩ := m _ (List.mem_reverse.mp mx)
  refine ⟨q,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> rw [id] <;> assumption

theorem sameFaces : triples (B13Forest.finals.headD []) = Tight13.faces := by rfl

#print axioms cases_meet
#print axioms sameFaces
end Cover21
