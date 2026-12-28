import DiskCovering.N22.Classification.Mixed13
import DiskCovering.N22.Classification.Corner13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset Winding
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}
def incident (i : V) (x : Face 22) := i ∈ ({x.1,x.2.1,x.2.2} : Finset V)

theorem used (d : Disk g) (i : V) (m : i ∈ g.v) : ∃ x ∈ g.f, incident i x := by
  induction d with
  | tri => exact ⟨_,mem_singleton_self _,m⟩
  | @ear g a b c _ _ _ ih =>
    rcases mem_insert.mp m with rfl|h
    · exact ⟨(b,a,_),mem_insert_self ..,by simp [incident]⟩
    obtain ⟨x,u,v⟩ := ih h
    exact ⟨x,mem_insert_of_mem u,v⟩
  | join _ _ _ _ _ ih =>
    obtain ⟨x,u,v⟩ := ih m
    exact ⟨x,mem_insert_of_mem u,v⟩
  | @refineFace g a b c j _ _ _ ih =>
    rcases mem_insert.mp m with rfl|h
    · exact ⟨_,mem_insert_self ..,by simp [incident]⟩
    obtain ⟨x,u,v⟩ := ih h
    by_cases e : x=(a,b,c)
    · subst x
      simp [incident] at v
      rcases v with rfl|rfl|rfl
      · exact ⟨_,mem_insert_self ..,by simp [incident]⟩
      · exact ⟨_,mem_insert_self ..,by simp [incident]⟩
      exact ⟨_,mem_insert_of_mem (mem_insert_self ..),by simp [incident]⟩
    exact ⟨x,mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨e,u⟩))),v⟩

def vec (z : Layout 22) (a : V) := zoom (z a)
def ray (z : Layout 22) (a b : V) := arg (vec z a) (vec z b)
def ang (z : Layout 22) (a b c : V) := corner (vec z a) (vec z b) (vec z c)
def term (z : Layout 22) (i a b c : V) := if a=i then ang z a b c else 0
def atV (z : Layout 22) (i : V) (x : Face 22) :=
  term z i x.1 x.2.1 x.2.2 + term z i x.2.1 x.2.2 x.1 + term z i x.2.2 x.1 x.2.1
def raw (z : Layout 22) (i : V) (e : Pair 22) :=
  (if e.2=i then ray z e.2 e.1 else 0) - (if e.1=i then ray z e.1 e.2 else 0)

theorem indexTerm (z : Layout 22) (i a b c : V) :
    ∃ k : ℤ, term z i a b c =
      (if a=i then ray z a c else 0) - (if a=i then ray z a b else 0) + k*(2*π) := by
  by_cases h : a=i
  · obtain ⟨k,p,_⟩ := spec (ray z a c-ray z a b)
    refine ⟨-k,?_⟩
    simp only [term,ite_eq_left h,Int.cast_neg]
    unfold ang corner
    unfold ray at *
    rw [p,zsmul_eq_mul]
    ring
  exact ⟨0,by simp [term,h]⟩
theorem indexFace (z : Layout 22) (i : V) (x : Face 22) :
    ∃ k : ℤ, atV z i x = (raw z i (x.1,x.2.1)+raw z i (x.2.1,x.2.2)+raw z i (x.2.2,x.1))
      + k*(2*π) := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨k,u⟩ := indexTerm z i a b c
  obtain ⟨l,v⟩ := indexTerm z i b c a
  obtain ⟨m,w⟩ := indexTerm z i c a b
  refine ⟨k+l+m,?_⟩
  simp only [atV,raw,u,v,w,Int.cast_add]
  ring

namespace Band
variable (A : Band g z s)
include A in
theorem faceAngles (a b c : V) (m : (a,b,c) ∈ g.f) :
    0 < ang z a b c ∧ 0 < ang z b c a ∧ 0 < ang z c a b ∧
    ang z a b c + ang z b c a + ang z c a b = π := by
  have p : 0 < tri (vec z a) (vec z b) (vec z c) :=
    lt_trans (by norm_num : (0:ℝ)<0.7972) (A.positive (a,b,c) m)
  exact ⟨(posCorner p).1,(posCorner (p:=vec z b) (q:=vec z c) (r:=vec z a) (by rwa [← triRot])).1,
    (posCorner (p:=vec z c) (q:=vec z a) (r:=vec z b) (by rw [triRot];exact p)).1,sumCorner p⟩

include A in
theorem innerIndex (i : V) (hi : i ∉ outer g) :
    ∃ n : ℤ, 1 ≤ n ∧ ∑ x ∈ g.f, atV z i x = n*(2*π) := by
  have eq := flux A.disk (raw z i) (by intro a b _ _; simp [raw])
  have h : ∑ e ∈ g.b, raw z i e = 0 := by
    apply sum_eq_zero
    rintro ⟨a,b⟩ m
    have k := A.outgoing m
    have n : a ≠ i := fun t => hi (t ▸ k.1)
    have l : b ≠ i := fun t => hi (t ▸ k.2)
    simp [raw,n,l]
  choose f E using indexFace z i
  have q := sum_congr (s₁:=g.f) (s₂:=g.f) rfl (fun x _ => E x)
  rw [sum_add_distrib,eq,h,zero_add,← sum_mul,← Int.cast_sum] at q
  have t : 0 < ∑ x ∈ g.f, atV z i x := by
    obtain ⟨x,m,v⟩ := used A.disk i (by rw [A.full.2]; simp)
    apply sum_pos' _ ⟨x,m,?_⟩
    · rintro ⟨a,b,c⟩ w
      obtain ⟨u,r,t,_⟩ := A.faceAngles a b c w
      simp only [atV,term]
      split_ifs <;> linarith
    obtain ⟨a,b,c⟩ := x
    obtain ⟨u,r,t,_⟩ := A.faceAngles a b c m
    simp only [atV,term]
    simp [incident] at v
    split_ifs <;> first | linarith | grind
  refine ⟨∑ x ∈ g.f, f x,?_,q⟩
  rw [q] at t
  have hh : (0:ℝ) < ↑(∑ x ∈ g.f, f x) := pos_of_mul_pos_left t (by positivity)
  have : (0:ℤ) < ∑ x ∈ g.f, f x := by exact_mod_cast hh
  omega
end Band
end
end DiskCover.TwentyTwo.Area13
