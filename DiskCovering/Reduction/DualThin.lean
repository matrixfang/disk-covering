import DiskCovering.Reduction.DualTangent

-- Count possible third labels per edge after resolving the ties. Only one is possible on a rim edge.
noncomputable section
namespace DiskCover.Plantri
variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)} {w : Cycle c v}
    {i j k l m : Fin n} {p q : P}

theorem Ray.back (a : Ray c v p i j) (hi : i ∈ v) (ip : Near c v i p) : Ray c v p j i := by
  obtain ⟨_,ij,_,x,hx,ne,u,z⟩ := a
  exact ⟨hi,ij.symm,ip,x,hx,ne,z,u⟩

def Leg (w : Cycle c v) (i j k : Fin n) (p : P) :=
  pivot w p = k ∧ Ray c v p i j

structure Corner (w : Cycle c v) (i j k : Fin n) (p : P) : Prop where
  mi : i ∈ v
  mj : j ∈ v
  memk : k ∈ v
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i
  inside : p ∈ D
  ni : Near c v i p
  nj : Near c v j p
  nk : Near c v k p
  legs : Leg w i j k p ∨ Leg w j k i p ∨ Leg w k i j p

theorem Corner.turn (h : Corner w i j k p) : Corner w j k i p :=
  ⟨h.mj,h.memk,h.mi,h.jk,h.ki,h.ij,h.inside,h.nj,h.nk,h.ni,
   h.legs.elim (fun a => .inr (.inr a)) (fun b => b.imp_right Or.inl)⟩

theorem Corner.swap (h : Corner w i j k p) : Corner w j i k p := by
  refine ⟨h.mj,h.mi,h.memk,h.ij.symm,h.ki.symm,h.jk.symm,h.inside,h.nj,h.ni,h.nk,?_⟩
  rcases h.legs with ⟨a,r⟩|⟨a,r⟩|⟨a,r⟩
  · exact .inl ⟨a,r.back h.mi h.ni⟩
  · exact .inr (.inr ⟨a,r.back h.mj h.nj⟩)
  exact .inr (.inl ⟨a,r.back h.memk h.nk⟩)

theorem Corner.event (h : Corner w i j k p) : EventAt c v i j p :=
  ⟨h.inside,h.ni,h.nj,.inr ⟨_,h.memk,h.ki,h.jk.symm,h.nk⟩⟩

theorem Corner.spoke (h : Corner w i j k p) (e : pivot w p = i) : Ray c v p j k := by
  rcases h.legs with ⟨a,_⟩|⟨_,r⟩|⟨a,_⟩
  · exact (h.ki (a.symm.trans e)).elim
  · exact r
  exact (h.ij (e.symm.trans a)).elim

theorem Corner.pivot_cases (h : Corner w i j k p) : pivot w p = i ∨ pivot w p = j ∨ pivot w p = k :=
  h.legs.elim (fun a => .inr (.inr a.1)) (fun r => r.imp (fun x => x.1) (fun x => .inl x.1))

theorem fan_corner (good : FanFace w (i,j,k)) : ∃ p, Corner w i j k p := by
  obtain ⟨⟨hi,hj,hk,ij,jk,ki,_⟩,nc,p,hp,u,z,e⟩ := good
  change k = pivot w p at e
  have kp : Near c v k p := e.symm ▸ (pivot_mem w p).2
  refine ⟨p,hi,hj,hk,ij,jk,ki,hp,u,z,kp,.inl ⟨e.symm,hj,ij,z,?_⟩⟩
  by_contra no
  have unique (q : P) (hq : q ∈ D) (a : Near c v i q) (b : Near c v j q) : q = p := by
    by_contra ne; exact no ⟨q,hq,ne,a,b⟩
  apply nc
  refine ⟨?_,p,hp,u,z,unique⟩
  rintro ⟨t,ht,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · have h := unique _ (unitD _) (w.runs t ht).last (w.atEnd ht)
    rw [←h,pivot_end w ht] at e
    exact ki e
  have h := unique _ (unitD _) (w.atEnd ht) (w.runs t ht).last
  rw [←h,pivot_end w ht] at e
  exact jk e.symm

theorem same_end (strict : StrictCells c v) (a : Corner w i j k p)
    (b : Corner w i j l p) (port : Port c v p i j) : k = l := by
  rcases a.pivot_cases with pi|pj|pk
  · have r : Ray c v p j i := Ray.back ⟨a.mj,a.ij,a.nj,port⟩ a.mi a.ni
    rcases rays_two strict a.mj a.nj r (a.spoke pi) (b.spoke pi) a.ki.symm with e|e
    · exact (b.ki e).elim
    exact e.symm
  · have r : Ray c v p i j := ⟨a.mj,a.ij,a.nj,port⟩
    rcases rays_two strict a.mi a.ni r (a.swap.spoke pj) (b.swap.spoke pj) a.jk with e|e
    · exact (b.jk e.symm).elim
    exact e.symm
  rcases b.pivot_cases with e|e|e
  · exact (a.ki (pk.symm.trans e)).elim
  · exact (a.jk (e.symm.trans pk)).elim
  exact pk.symm.trans e

theorem fan_thin (strict : StrictCells c v)
    (a : ∃ p, Corner w i j k p) (b : ∃ p, Corner w i j l p)
    (z : ∃ p, Corner w i j m p) (kl : k ≠ l) : m = k ∨ m = l := by
  obtain ⟨p,a⟩ := a
  obtain ⟨q,b⟩ := b
  obtain ⟨r,z⟩ := z
  by_cases pq : p = q
  · subst q
    have no : ¬ Port c v p i j := fun h => kl (same_end strict a b h)
    have rp : r = p := by
      by_contra h; exact no ⟨r,z.inside,h,z.ni,z.nj⟩
    subst r
    rcases a.legs with ⟨_,port⟩|⟨e,_⟩|⟨e,_⟩
    · exact (no port.2.2.2).elim
    · exact rays_two strict a.mj a.nj (a.spoke e) (b.spoke e) (z.spoke e) kl
    exact rays_two strict a.mi a.ni (a.swap.spoke e) (b.swap.spoke e) (z.swap.spoke e) kl
  rcases events_two strict a.mi a.mj a.ij a.event b.event z.event pq with e|e
  · subst r
    exact .inl (same_end strict z a ⟨q,b.inside,Ne.symm pq,b.ni,b.nj⟩)
  subst r
  exact .inr (same_end strict z b ⟨p,a.inside,pq,a.ni,a.nj⟩)

theorem rim_fan_thin (strict : StrictCells c v) (one : Single c v)
    {t : ℕ} (ht : t < w.l)
    (a : ∃ p, Corner w (w.u t) (w.u (t+1)) k p)
    (b : ∃ p, Corner w (w.u t) (w.u (t+1)) l p) : k = l := by
  let z := pt (w.θ (t+1))
  let i := w.u t
  let j := w.u (t+1)
  have iz : Near c v i z := (w.runs t ht).last
  have jz : Near c v j z := w.atEnd ht
  have ez : EventAt c v i j z := ⟨unitD _,iz,jz,.inl (onCircle _)⟩
  have pi : pivot w z = i := pivot_end w ht
  have alt : ∃ y, sq y = 1 ∧ z ≠ y ∧ Near c v j y := by
    rcases (show t+1 ≤ w.l from ht).eq_or_lt with end'|lt
    · have run := w.runs 0 (by have := w.big; omega)
      refine ⟨pt (w.θ (0+1)),onCircle _,?_,?_⟩
      · unfold z
        rw [end',w.turn,wrap]
        exact pt_ne run.inc (by linarith [run.small,Real.pi_pos])
      unfold j; rw [end',w.close]; exact run.last
    have run := w.runs _ lt
    exact ⟨_,onCircle _,pt_ne run.inc (by linarith [run.small,Real.pi_pos]),run.last⟩
  obtain ⟨y,hy,zy,jy⟩ := alt
  have no (h : Corner w i j k z) (port : Port c v z i j) : False := by
    have ray : Ray c v z i j := ⟨h.mj,h.ij,jz,port⟩
    exact h.ki (rim_one_ray strict one h.mj (onCircle _) hy zy jz jy (h.spoke pi)
      (ray.back h.mi iz))
  obtain ⟨p,a⟩ := a
  obtain ⟨q,b⟩ := b
  by_cases pz : p = z
  · subst p
    by_cases qz : q = z
    · subst q
      exact rim_one_ray strict one a.mj (onCircle _) hy zy jz jy (a.spoke pi) (b.spoke pi)
    exact (no a ⟨q,b.inside,qz,b.ni,b.nj⟩).elim
  rcases events_two strict a.mi a.mj a.ij a.event ez b.event pz with e|e
  · subst q; exact same_end strict a b ⟨z,unitD _,Ne.symm pz,iz,jz⟩
  subst q
  have ray : Ray c v z i j := ⟨a.mj,a.ij,jz,p,a.inside,pz,a.ni,a.nj⟩
  exact (b.ki (rim_one_ray strict one b.mj (onCircle _) hy zy jz jy (b.spoke pi)
    (ray.back a.mi iz))).elim
#print axioms fan_thin
#print axioms rim_fan_thin
end DiskCover.Plantri
