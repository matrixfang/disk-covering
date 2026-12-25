import DiskCovering.Reduction.PrunedOrigin

namespace DiskCover.Plantri
open Real
variable {n : ℕ} {g : Mesh n} {z : Layout n} {s : ℝ} {p q : P}
namespace Winding

theorem shifted_hit (miss : s < d p q) {x : P} (hit : d x q ≤ s) :
    0 < cos (angle (q-p) - angle (x-p)) := by
  apply acute
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  unfold d at *
  nlinarith [sq_nonneg (x.1-p.1),sq_nonneg (x.2-p.2)]

theorem radial {a : ℝ} (hp : p ∈ D) (miss : s < d p q) (hit : d (pt a) q ≤ s) :
    0 < cos (a - angle (pt a-p)) := by
  have ne : pt a ≠ p := by rintro rfl; exact miss.not_ge hit
  have v : 0 < sq (pt a-p) := by
    by_contra! h
    simp only [sq,Prod.fst_sub,Prod.snd_sub] at h
    apply ne
    apply Prod.ext <;> nlinarith [sq_nonneg ((pt a).1-p.1),sq_nonneg ((pt a).2-p.2)]
  have pos : 0 < dot (pt a-p) (pt a) := by
    change sq p ≤ 1 at hp
    have eq := onCircle a
    simp only [dot,sq,Prod.fst_sub,Prod.snd_sub] at *
    linarith
  let b : ℂ := ⟨(pt a-p).1,(pt a-p).2⟩
  change 0 < b.re*cos a + b.im*sin a at pos
  have hb : b ≠ 0 := by intro e; rw [e] at pos; simp at pos
  rw [← cos_neg,neg_sub]
  change 0 < cos (b.arg - a)
  rw [cos_sub,Complex.cos_arg hb,Complex.sin_arg,div_mul_eq_mul_div,
    div_mul_eq_mul_div,← add_div]
  exact div_pos pos (norm_pos_iff.mpr hb)

theorem offset {a : ℝ} (hp : p ∈ D) (miss : s < d p q) (hit : d (pt a) q ≤ s) :
    -π < turn (angle (q-p)-a) ∧ turn (angle (q-p)-a) < π := by
  have x := radial hp miss hit
  have y := shifted_hit miss hit
  rw [diff x y]
  constructor <;> linarith [small x,small y]

theorem arc_offset {a b c : ℝ} (ord : a ≤ b)
    (avoid : ∀ x ∈ Set.Icc a b, -π < turn (c-x)) :
    turn (c-a) - turn (c-b) = b-a := by
  obtain ⟨k,e,_,hi⟩ := spec (c-a)
  have lo : -π < turn (c-a)-(b-a) := by
    by_contra! no
    let x := a+turn (c-a)+π
    have hx : x ∈ Set.Icc a b := by
      unfold x
      constructor <;> linarith [avoid a ⟨le_rfl,ord⟩]
    obtain ⟨j,f,u,v⟩ := spec (c-x)
    have h := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) (c-x) (-π)
    have eq : c-x-k • (2*π) = -π := by unfold x; rw [e]; ring
    have jk := h.unique (y₁ := j) (y₂ := k)
      (by rw [← f]; exact ⟨u,by linarith⟩)
      (by rw [eq]; exact ⟨le_rfl,by linarith [pi_pos]⟩)
    rw [jk,eq] at f
    exact (avoid x hx).ne f.symm
  have eq : turn (c-b) = turn (c-a)-(b-a) :=
    unique lo (by linarith) k (by rw [e]; ring)
  linarith

end Winding
open Winding

theorem witness_covers (ok : Disk g) (w : Witness g z s) : Covers z s := by
  intro p hp
  by_contra! miss
  let A := fun i => angle (z i-p)
  have tri : ∀ x ∈ g.f, delta (A x.1) (A x.2.1) + delta (A x.2.1) (A x.2.2) =
      delta (A x.1) (A x.2.2) := by
    rintro ⟨i,j,k⟩ h
    obtain ⟨x,_,u,v,r⟩ := w.2 _ h
    have a := shifted_hit (miss i) u
    have b := shifted_hit (miss j) v
    have c := shifted_hit (miss k) r
    dsimp only [A]
    rw [local_delta a b,local_delta b c,local_delta a c]
    ring
  obtain ⟨F,pot⟩ := potential (fun i j => delta (A i) (A j))
    (by intros; unfold delta; ring) ok tri
  obtain ⟨l,hl,u,θ,close,wrap,_,edges,arcs⟩ := w.1
  have start (i) (hi : i ≤ l) : d (pt (θ i)) (z (u i)) ≤ s := by
    rcases hi.eq_or_lt with rfl|hi
    · rw [close,wrap,DiskCover.Plantri.wrap]
      exact (arcs 0 (by omega)).2 _ ⟨le_rfl,(arcs 0 (by omega)).1⟩
    exact (arcs i hi).2 _ ⟨le_rfl,(arcs i hi).1⟩
  have walk (i) (hi : i ≤ l) :
      F (u i) - F (u 0) = θ i - θ 0 + Winding.turn (A (u i) - θ i) - Winding.turn (A (u 0) - θ 0) := by
    induction i with
    | zero => ring
    | succ i ih =>
      obtain ⟨ord,h⟩ := arcs i hi
      have along := arc_offset (c := A (u i)) ord
        (fun x m => (offset hp (miss _) (h x m)).1)
      have e := pot _ _ ((edges _).mpr ⟨i,hi,rfl⟩)
      have a := shifted_hit (miss _) (show d (pt (θ (i+1))) _ ≤ s from h _ ⟨ord,le_rfl⟩)
      have b := shifted_hit (miss _) (start _ hi)
      have c := radial hp (miss _) (start _ hi)
      unfold A at *
      rw [local_delta a b] at e
      linarith only [e,along,ih (by omega),diff c a,diff c b]
  have eq := walk l le_rfl
  have endpos := offset hp (miss _) (start l le_rfl)
  have first := offset hp (miss _) (start 0 (by omega))
  unfold A at eq
  rw [close] at eq endpos
  linarith

#print axioms witness_covers
end DiskCover.Plantri
