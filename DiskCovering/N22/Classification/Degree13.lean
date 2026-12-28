import DiskCovering.N22.Classification.Reverse13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}
def vertices (x : Face 22) : Finset V := {x.1,x.2.1,x.2.2}
def star (g : Mesh 22) (i : V) := g.f.filter fun x => i ∈ vertices x
def occ (i : V) (x : Face 22) : ℝ := if i ∈ vertices x then 1 else 0
def rimN (g : Mesh 22) (x : Face 22) :=
  side g (x.1,x.2.1)+side g (x.2.1,x.2.2)+side g (x.2.2,x.1)
def pairWeight (g : Mesh 22) (i : V) (e : Pair 22) : ℝ := by
  classical
  exact if e.1 ∉ outer g ∧ e.2 ∉ outer g ∧ (i=e.1 ∨ i=e.2) ∧ middle g e.1 e.2 then 1 else 0
def skew (g : Mesh 22) (i : V) (e : Pair 22) := pairWeight g i e - pairWeight g i e.swap

theorem occSum (g : Mesh 22) (i : V) : ∑ x ∈ g.f, occ i x = (star g i).card := by
  unfold occ
  rw [← sum_filter]
  simp [star]
theorem markSum (g : Mesh 22) : ∑ x ∈ g.f, mark g x = (mixed g).card := by
  unfold mark
  rw [← sum_filter]
  simp [mixed]
theorem countSum (g : Mesh 22) (i : V) :
    ∑ x ∈ g.f, mark g x * occ i x = ((mixed g ∩ star g i).card : ℝ) := by
  have h : mixed g ∩ star g i =
      g.f.filter (fun x => (tags g x).card = 1 ∧ i ∈ vertices x) := by
    ext
    simp [mixed,star]
    tauto
  rw [h]
  simp [occ,mark,← ite_and,and_comm]

namespace Band
variable (A : Band g z s)

include A in
theorem rimNSum : ∑ x ∈ g.f, rimN g x = 13 := by
  refine (flux A.disk (side g) (by intro i j h k; simp [side,h,k])).trans ?_
  rw [sum_congr rfl (fun e m => show side g e = 1 from ite_eq_left m)]
  simp [A.card]

include A in
theorem distinct {a b c : V} (m : (a,b,c) ∈ g.f) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have p := (good A.disk).1
  exact ⟨by rintro rfl;exact p _ ⟨_,m,Or.inl rfl⟩,by rintro rfl;exact p _ ⟨_,m,Or.inr (Or.inl rfl)⟩,
    by rintro rfl;exact p _ ⟨_,m,Or.inr (Or.inr rfl)⟩⟩

include A in
theorem sizes (x : Face 22) (m : x ∈ g.f) : (tags g x).card ≤ 2 ∧
    rimN g x = (if (tags g x).card = 2 then 1 else 0) := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨p,q,r⟩ := A.distinct m
  have h := A.valid m
  have ab : (a,b) ∈ g.b ↔ a ∈ outer g ∧ b ∈ outer g :=
    ⟨A.outgoing,fun e => A.onlyRim e.1 e.2 h.one⟩
  have bc : (b,c) ∈ g.b ↔ b ∈ outer g ∧ c ∈ outer g :=
    ⟨A.outgoing,fun e => A.onlyRim e.1 e.2 h.two⟩
  have ca : (c,a) ∈ g.b ↔ c ∈ outer g ∧ a ∈ outer g :=
    ⟨A.outgoing,fun e => A.onlyRim e.1 e.2 h.three⟩
  by_cases u : a ∈ outer g <;> by_cases v : b ∈ outer g <;> by_cases w : c ∈ outer g
  · exact (A.noTwo (ab.mpr ⟨u,v⟩) (bc.mpr ⟨v,w⟩) (linked h.three).2).elim
  all_goals simp [tags,rimN,side,ab,bc,ca,u,v,w,insert_inter_of_mem,insert_inter_of_notMem,
    p,q,Ne.symm r]

include A in
theorem incidenceSum (f : Face 22) (m : f ∈ g.f) :
    ∑ i ∈ inner g, occ i f = 3 - mark g f - 2*rimN g f := by
  have t : (vertices f).card = 3 := by
    obtain ⟨a,b,c⟩ := f
    obtain ⟨p,q,r⟩ := A.distinct m
    simp [vertices,p,q,Ne.symm r]
  have h := card_inter_add_card_sdiff (vertices f) (outer g)
  change (tags g f).card + _ = _ at h
  have e : (inner g).filter (fun i => i ∈ vertices f) = vertices f \ outer g := by
    ext
    simp [inner,and_comm]
  obtain ⟨l,r⟩ := A.sizes f m
  unfold occ mark
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,r]
  split_ifs <;> norm_num <;> first | omega | exact_mod_cast (by omega)

include A in
theorem light : ∃ i ∈ inner g, (star g i).card ≤ 5 := by
  have h := sum_congr rfl (fun f m => A.incidenceSum f m)
  rw [sum_comm,sum_congr rfl (fun i _ => occSum g i),sum_sub_distrib,sum_sub_distrib,
    ← mul_sum,markSum,A.eight,A.rimNSum,sum_const,A.full.1] at h
  have c : (inner g).card = 9 := by
    rw [inner,card_compl,A.outerEq,card_image_of_injOn A.injOn,card_range]
    rfl
  by_contra! k
  have z (i) (m : i ∈ inner g) : (6:ℝ) ≤ (star g i).card := by
    exact_mod_cast (show 6 ≤ (star g i).card from k i m)
  have l := sum_le_sum z
  rw [sum_const,c,h] at l
  norm_num at l

end Band
end
end DiskCover.TwentyTwo.Area13
