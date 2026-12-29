import Rival23
import Topology23
namespace Cover23
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim
open DiskCover.Independent23 DiskCover.Project23B15 DiskCover.AngleDag Real
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem sharpSquare : candidate^2 = solution 120 :=
  sq_sqrt (by linarith [(rangeSq root).1])

theorem candidateBound : solution 120 < (124977/500000:ℝ)^2 := by
  rw [← sharpSquare]
  have h : candidate < 124977/500000 := interval.2.trans (by norm_num)
  nlinarith [show 0 ≤ candidate from sqrt_nonneg _]

def Confines : Prop := ∀ {n} {z : Layout n} {u θ s}, s < (124977/500000:ℝ)^2 →
  Arcs z s 15 u θ → θ 15 = θ 0+2*π → Meets z u s Tight23.faces →
  ∀ i : Fin 15, |θ i - θ 0 - ref i| ≤ 74000*Grid.unit

theorem lower_of_zone (zone : Confines) {c : Layout 23} {s : ℝ} (cov : Covers c s) :
    candidate^2 ≤ s := by
  rw [sharpSquare]
  by_contra! lt
  have tiny := lt.trans candidateBound
  obtain ⟨z,θ,h⟩ := necessary cov (tiny.trans_le (by norm_num [cutoff]))
  let u : ℕ → Fin 23 := fun i => ⟨i%23,by omega⟩
  have a : Arcs z s 15 u θ := by
    intro i hi
    obtain ⟨ord,len,b,c⟩ := h.2.1 i hi
    have eq : u i = rimSite i := Fin.ext (by simp [u,rimSite,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show i<23 by omega)])
    rw [eq]
    have gap : arc23 < π := by norm_num [arc23,Grid.unit]; linarith [pi_pos]
    exact ⟨ord,Grid.arc_inside (len.trans_lt gap) (tiny.le.trans (by norm_num)) b c⟩
  have m : Meets z u s Tight23.faces := by
    have e : Tight23.faces = Independent23.faces.reverse.map (fun x => [x.1.val,x.2.1.val,x.2.2.val]) :=
      by decide +kernel
    rw [e]
    intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    obtain ⟨p,_,b,c,d⟩ := h.2.2 x (List.mem_reverse.mp hx)
    have eu : ∀ i : Fin 23, u i.val = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact ⟨p,by simp [eu,b,c,d]⟩
  obtain ⟨Y,y⟩ := competitor ⟨z,s,u,θ,lt,fun _ hi => Nat.mod_eq_of_lt hi,
    a,h.1,m,zone tiny a h.1 m⟩
  exact noNearer Y y.fixed y.unit y.near y.less

theorem optimal_of_zone (zone : Confines) : IsLeast radii candidate := by
  refine ⟨⟨sqrt_nonneg _,centers solution,realized⟩,?_⟩
  rintro r ⟨hr,c,cov⟩
  nlinarith [lower_of_zone zone cov]
#print axioms optimal_of_zone
end Cover23
