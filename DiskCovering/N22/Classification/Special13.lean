import DiskCovering.N22.Classification.Bare13

namespace DiskCover.TwentyTwo.Area13.Band
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)

def test (i : V) (x : Face 22) :=
  A.rawArea x + 0.35*(angles g z x - π + π/3*mark g x + 2*π/3*rimN g x) +
    0.30*(atV z i x-π/3*occ i x) ≤
  1.2991 + 0.4356*rimN g x + 0.0231*mark g x +
    0.0178*occ i x + 0.0418*(mark g x * occ i x)

theorem spin (i a b c : V) : A.test i (a,b,c) ↔ A.test i (b,c,a) := by
  have e : tags g (a,b,c) = tags g (b,c,a) := by ext; simp [tags]; tauto
  have f : vertices (a,b,c) = vertices (b,c,a) := by ext; simp [vertices]; tauto
  simp only [test,rawArea,area,tri,angleSplit,atV,occ,f,mark,e,rimN]
  ring_nf

theorem testTwo (i : V) (hi : i ∉ outer g) {a b c : V}
    (h : Valid g z a b c) (u : a ∈ outer g) (v : b ∈ outer g) : A.test i (a,b,c) := by
  have t := A.onlyRim u v h.one
  have w : c ∉ outer g := fun m => A.noTwo t (A.onlyRim v m h.two) (linked h.three).2
  have j : (b,c) ∉ g.b := fun f => w (A.outgoing f).2
  have k : (c,a) ∉ g.b := fun f => w (A.outgoing f).1
  have e : tags g (a,b,c) = {a,b} := by ext; simp [tags]; grind
  have ne : a ≠ b := by rintro rfl; exact (good A.disk).1 _ h.one
  have ia : i ≠ a := by grind
  have ib : i ≠ b := by grind
  have m := A.rimLocal h u v
  have ac : a ≠ c := by grind
  have bc : b ≠ c := by grind
  by_cases ic : i=c <;> simp [test,angleSplit,mark,e,ne,rimN,side,t,j,k,u,v,w,
    atV,term,occ,vertices,ac,bc,ia,ib,Ne.symm ia,Ne.symm ib,eq_comm (a:=c) (b:=i),ic] at * <;>
    linarith only [m]

theorem testOne (i : V) (hi : i ∉ outer g) {a b c : V}
    (h : Valid g z a b c) (u : a ∈ outer g) (v : b ∉ outer g) (w : c ∉ outer g) :
    A.test i (a,b,c) := by
  have t : (a,b) ∉ g.b := fun f => v (A.outgoing f).2
  have j : (b,c) ∉ g.b := fun f => w (A.outgoing f).2
  have k : (c,a) ∉ g.b := fun f => w (A.outgoing f).1
  have e : tags g (a,b,c) = {a} := by ext; simp [tags]; grind
  have ne : b ≠ c := by rintro rfl; exact (good A.disk).1 _ h.two
  have ia : i ≠ a := by grind
  have M := h.plain (m:=-0.35) (B:=1.3222) (by linarith [pi_pos]) (by norm_num) mix35
  have B := h.plain (m:=-0.7) (B:=1.3904) (by linarith [pi_pos]) (by norm_num) mix70
  have C := h.rot.plain (m:=0.6) (B:=1.3731) (by linarith [pi_lt_d20]) (by norm_num) inner60
  have D := h.rot.rot.plain (m:=0.6) (B:=1.3731) (by linarith [pi_lt_d20]) (by norm_num) inner60
  have S := sumCorner (lt_trans (by norm_num : (0:ℝ)<0.7972) h.pos)
  rw [← triRot] at C
  rw [triRot] at D
  change ang z a b c+ang z b c a+ang z c a b=π at S
  have E : A.rawArea (a,b,c) = tri (vec z a) (vec z b) (vec z c) := by
    simp [rawArea,fee,t,j,k,area,vec]
  simp only [test,E,angleSplit,mark,e,card_singleton,ite_true,rimN,side,ite_eq_right t,ite_eq_right j,
    ite_eq_right k,ite_eq_left u,ite_eq_right v,ite_eq_right w,atV,term,occ,vertices,
    mem_insert,mem_singleton,ite_eq_right ia.symm]
  split_ifs <;> first | linarith only [M,S,B,C,D] | grind

theorem testZero (i : V) {a b c : V} (h : Valid g z a b c) (u : a ∉ outer g)
    (v : b ∉ outer g) (w : c ∉ outer g) : A.test i (a,b,c) := by
  have t : (a,b) ∉ g.b := fun f => v (A.outgoing f).2
  have j : (b,c) ∉ g.b := fun f => w (A.outgoing f).2
  have k : (c,a) ∉ g.b := fun f => w (A.outgoing f).1
  have e : tags g (a,b,c) = ∅ := by ext; simp [tags]; grind
  have ab : a ≠ b := by rintro rfl; exact (good A.disk).1 _ h.one
  have bc : b ≠ c := by rintro rfl; exact (good A.disk).1 _ h.two
  have ca : c ≠ a := by rintro rfl; exact (good A.disk).1 _ h.three
  obtain ⟨x,p,q,r⟩ := h.point
  have M := ordinary p q r
  have B := h.plain (m:=0.3) (B:=1.3169) (by linarith [pi_lt_d20]) (by norm_num) inner30
  have C := h.rot.plain (m:=0.3) (B:=1.3169) (by linarith [pi_lt_d20]) (by norm_num) inner30
  have D := h.rot.rot.plain (m:=0.3) (B:=1.3169) (by linarith [pi_lt_d20]) (by norm_num) inner30
  have S := sumCorner (lt_trans (by norm_num : (0:ℝ)<0.7972) h.pos)
  rw [← triRot] at C
  rw [triRot] at D
  change ang z a b c+ang z b c a+ang z c a b=π at S
  have E : A.rawArea (a,b,c) = tri (vec z a) (vec z b) (vec z c) := by
    simp [rawArea,fee,t,j,k,area,vec]
  simp only [test,E,angleSplit,mark,e,card_empty,Nat.zero_ne_one,ite_false,rimN,side,ite_eq_right t,
    ite_eq_right j,ite_eq_right k,ite_eq_right u,ite_eq_right v,ite_eq_right w,atV,term,occ,
    vertices,mem_insert,mem_singleton,S]
  split_ifs <;> first | linarith only [M,B,C,D] | grind

theorem eachTest (i : V) (hi : i ∉ outer g) (f) (m : f ∈ g.f) : A.test i f := by
  obtain ⟨a,b,c⟩ := f
  have h := A.valid m
  by_cases x : a ∈ outer g
  · by_cases y : b ∈ outer g
    · exact A.testTwo i hi h x y
    by_cases t : c ∈ outer g
    · exact (A.spin i c a b).mp (A.testTwo i hi h.rot.rot t x)
    exact A.testOne i hi h x y t
  by_cases y : b ∈ outer g
  · rw [A.spin]
    by_cases t : c ∈ outer g
    · exact A.testTwo i hi h.rot y t
    exact A.testOne i hi h.rot y t x
  by_cases t : c ∈ outer g
  · exact (A.spin i c a b).mp (A.testOne i hi h.rot.rot t x y)
  exact A.testZero i h x y t

end
end DiskCover.TwentyTwo.Area13.Band
