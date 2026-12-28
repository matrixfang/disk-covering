import DiskCovering.N22.Classification.Charges14

namespace DiskCover.TwentyTwo.Annulus.Band.Ring
open Real Plantri Finset Polar Polar.Center
noncomputable section
set_option maxHeartbeats 2200000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {A : Band g z s} (T : A.Ring)

theorem hasIdx (i : I) : ∃ a < 14, A.u a=T.o i := by
  have h := (T.face i).out
  rw [A.eq] at h
  obtain ⟨e,m,rfl'⟩ := mem_image.mp h
  obtain ⟨a,p,rfl⟩ := (A.edges _).mp m
  exact ⟨a,p,rfl'⟩

def idx i := (T.hasIdx i).choose
theorem small (i) : T.idx i < 14 := (T.hasIdx i).choose_spec.1
theorem atIdx (i) : A.u (T.idx i)=T.o i := (T.hasIdx i).choose_spec.2
theorem ix : Function.Injective T.idx := fun i j h => T.io (by rw [← T.atIdx,← T.atIdx,h])
def start i := A.θ (T.idx i)
def stop i := A.θ (T.idx i+1)
def center i := T.start i + Winding.turn (A.D.φ (T.o i)-T.start i)
def W i := max |T.center i-T.start i| |T.center i-T.stop i|
def err i := T.W i - (T.stop i - T.start i)/2
def excess := 7*M+(∑ i, T.W i)-π

theorem lift (i) : ∃ k : ℤ, T.center i = A.D.φ (T.o i)-k*(2*π) := by
  obtain ⟨k,e,_⟩ := Winding.spec (A.D.φ (T.o i)-T.start i)
  refine ⟨k,?_⟩
  unfold center
  rw [e,zsmul_eq_mul]
  ring

theorem allow (i) : T.Allow i (T.W i) := by
  have h := T.small i
  have o : T.start i ≤ T.stop i := (A.arcs _ h).1
  have hit (x) (m : x ∈ Set.Icc (T.start i) (T.stop i)) :
      Polar.Hit R (A.D.r (T.o i)) (-(A.D.φ (T.o i)-x)) := by
    rw [neg_sub,← T.atIdx]
    exact A.boundaryHit _ h x m
  have e := Winding.along o (fun x m => fromHit (by norm_num [R] : 1 ≤ R) (A.D.pos _) (hit x m))
  have a (x) (m : x ∈ Set.Icc (T.start i) (T.stop i)) :
      T.Allow i |Winding.turn (A.D.φ (T.o i)-x)| := by
    obtain ⟨_,_,l,r⟩ := Winding.spec (A.D.φ (T.o i)-x)
    exact ⟨abs_nonneg _,abs_le.mpr ⟨l,r.le⟩,absTurn (hit x m)⟩
  unfold W
  rcases le_total |T.center i-T.start i| |T.center i-T.stop i| with k|k
  · rw [max_eq_right k,show T.center i-T.stop i = Winding.turn (A.D.φ (T.o i)-T.stop i)
      by unfold center; linarith only [e]]
    exact a _ ⟨o,le_rfl⟩
  rw [max_eq_left k,center,add_sub_cancel_left]
  exact a _ ⟨le_rfl,o⟩

theorem endpoints (i) : |T.center i-T.start i| ≤ T.W i ∧ |T.center i-T.stop i| ≤ T.W i :=
  ⟨le_max_left ..,le_max_right ..⟩
theorem outside (i) : 0 ≤ T.err i ∧ T.start i-T.err i ≤ T.center i ∧
    T.center i ≤ T.stop i+T.err i := by
  have k : T.start i ≤ T.stop i := (A.arcs _ (T.small i)).1
  unfold err
  refine ⟨?_,?_,?_⟩ <;> linarith only [k,abs_le.mp (T.endpoints i).1,abs_le.mp (T.endpoints i).2]

theorem arcBound (A : Band g z s) (i) (h : i < 14) :
    (A.θ (i+1)-A.θ i)/2 ≤ M := by
  have o := (A.arcs i h).1
  let p := A.D.φ (A.u i)
  have e := Winding.along o (fun x m => fromHit (by norm_num [R] : 1 ≤ R) (A.D.pos (A.u i))
    (show Polar.Hit R (A.D.r (A.u i)) (-(p-x)) by rw [neg_sub]; exact A.boundaryHit i h x m))
  have b (x) (m : x ∈ Set.Icc (A.θ i) (A.θ (i+1))) : |Winding.turn (p-x)| ≤ M := by
    obtain ⟨_,_,l,r⟩ := Winding.spec (p-x)
    exact width (A.D.pos (A.u i)) (absTurn (by rw [neg_sub];exact A.boundaryHit i h x m))
      (abs_le.mpr ⟨l,r.le⟩)
  linarith only [e,abs_le.mp (b _ ⟨le_rfl,o⟩),abs_le.mp (b _ ⟨o,le_rfl⟩)]

theorem span (A : Band g z s) {a b : ℕ} (ab : a ≤ b) (l : b ≤ 14) :
    A.θ a ≤ A.θ b ∧ A.θ b-A.θ a ≤ 2*((b:ℝ)-a)*M := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    push_cast
    constructor <;> linarith only [ih (by omega),arcBound A i (by omega),(A.arcs i (by omega)).1]

theorem errors : ∑ i, T.err i ≤ T.excess := by
  let f i := M-(A.θ (i+1)-A.θ i)/2
  have e := sum_le_sum_of_subset_of_nonneg (s:=univ.image T.idx) (t:=range 14) (f:=f)
    (by intro i m;obtain ⟨j,_,rfl⟩ := mem_image.mp m;exact mem_range.mpr (T.small j))
    (fun i m _ => sub_nonneg.mpr (arcBound A i (mem_range.mp m)))
  rw [sum_image (Set.injOn_of_injective T.ix)] at e
  unfold f at e
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_range,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at e
  simp only [div_eq_mul_inv,← sum_mul,sum_range_sub,A.lap] at e
  push_cast at e
  unfold err excess stop start
  simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul]
  rw [sum_sub_distrib] at e
  linarith only [e]

theorem pair {i j} (ne : i ≠ j) : T.err i+T.err j ≤ T.excess := by
  have e := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset I))
    (f:=T.err) (fun a _ _ => (T.outside a).1)
  simpa [ne] using e.trans T.errors

end
end DiskCover.TwentyTwo.Annulus.Band.Ring
