import DiskCovering.N22.Classification.Boundary13

namespace DiskCover.TwentyTwo.Area13.Band
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)

def charge (e : Pair 22) :=
  if e ∈ g.b then extra (zoom (z e.1)) (zoom (z e.2)) (A.turn e) - 0.8725 else 0

def area (x : Face 22) := tri (zoom (z x.1)) (zoom (z x.2.1)) (zoom (z x.2.2))
  -- z is made explicit below through the score
def score (x : Face 22) := area (z:=z) x +
  A.charge (x.1,x.2.1) + A.charge (x.2.1,x.2.2) + A.charge (x.2.2,x.1)
def value (i : ℕ) := factor * projection (zoom (z (A.u i))) (A.θ i) (A.θ (i+1))
def width (i : ℕ) := (A.θ (i+1)-A.θ i)/2

theorem total : (∑ x ∈ g.f, A.score x) = ∑ i ∈ range 13, A.value i - 13*0.8725 := by
  let F (e : Pair 22) := cross (zoom (z e.1)) (zoom (z e.2))/2 + A.charge e
  let G (i : ℕ) := factor * cross (Plantri.pt (A.θ i)) (zoom (z (A.u i)))/2
  have w : G 13 = G 0 := by simp [G,A.wrap,A.lap,Plantri.pt]
  have f := flux A.disk F (by
    intro i j h k
    simp only [F,charge,ite_eq_right h,ite_eq_right k,cross]
    ring)
  have e (i) (h : i ∈ range 13) :
      F (A.key i) = G (i+1)-G i + (A.value i-0.8725) := by
    have m : A.key i ∈ g.b := (A.edges _).mpr ⟨i,mem_range.mp h,rfl⟩
    simp only [F,charge,ite_eq_left m,turn,A.index i (mem_range.mp h)]
    simp only [key,G,value,extra,half,
      projection,cross,Plantri.pt]
    ring
  conv_rhs at f => rw [A.rimSum, sum_congr rfl e,sum_add_distrib,sum_range_sub,w,sum_sub_distrib]
  simp only [sub_self,zero_add,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at f
  refine Eq.trans (sum_congr rfl ?_) f
  intro x _
  simp only [F,score,area,tri]
  ring

theorem widths : ∑ i ∈ range 13, A.width i = π := by
  simp only [width,div_eq_mul_inv,← sum_mul,sum_range_sub,A.lap]
  ring

theorem lines (i) (hi : i ∈ range 13) :
    25.90973*A.width i - 2.5288 ≤ A.value i ∧
    19.43356*A.width i - 1.02868 ≤ A.value i ∧
    43.22809*A.width i - 6.85023 ≤ A.value i := by
  have m := mem_range.mp hi
  obtain ⟨l,r⟩ := A.ends i m
  obtain ⟨a,t,rfl',hit,eq⟩ := projected (z:=zoom (z (A.u i))) (l:=A.θ i) (r:=A.θ (i+1)) l r
  have u : 0 ≤ a := by linarith [(A.arcs i m).1]
  have v : a ≤ 0.26 := by
    have h := span_sum span22 A.lt A.arcs (Nat.le_succ i) m
    push_cast at h
    unfold arc22 Grid.unit at h
    linarith [pi_lt_d20]
  unfold value width
  rw [eq,← rfl']
  exact ⟨tangent13 u v hit,tangent4 u v hit,tangent9 u v hit⟩

theorem lowerTotal : 48.523 - 13*0.8725 < ∑ x ∈ g.f, A.score x := by
  have h := sum_le_sum (s:=range 13) (fun i hi => (A.lines i hi).1)
  rw [sum_sub_distrib,← mul_sum,A.widths] at h
  norm_num at h
  rw [A.total]
  linarith only [h,pi_gt_d20]

theorem crowded (S : Finset ℕ) (hS : S ⊆ range 13) (card : S.card = 4)
    (thin : ∑ i ∈ S, A.width i ≤ 0.864) :
    49.47 - 13*0.8725 < ∑ x ∈ g.f, A.score x := by
  have f := sum_le_sum (s:=S) (fun i hi => (A.lines i (hS hi)).2.1)
  have h := sum_le_sum (s:=range 13 \ S) (fun i hi => (A.lines i (mem_sdiff.mp hi).1).2.2)
  rw [sum_sub_distrib,← mul_sum] at f h
  norm_num [card,card_sdiff_of_subset hS] at f h
  have w := sum_sdiff hS (f:=A.width)
  rw [A.widths] at w
  rw [A.total]
  linarith only [h,w,f,thin,pi_gt_d20,sum_sdiff hS (f:=A.value)]
end
end DiskCover.TwentyTwo.Area13.Band
