import Table15
import Closed21
import Arc21

namespace DiskCover.Independent23
open Plantri Plantri.FixedRim TwentyOne Real
noncomputable section

def faces : List (Face 23) := Tree15.terminal.getD []
def rimSite (i : ℕ) : Fin 23 := ⟨i%15,by omega⟩
def net : Mesh 23 := ⟨Finset.univ,(cycle 23 15).toFinset,faces.toFinset⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def triples (x : Face 23) : List (Pair 23) :=
  [(x.1,x.2.1),(x.2.1,x.2.2),(x.2.2,x.1)]

def edges := faces.flatMap triples

theorem memEdge (e : Pair 23) : e ∈ net.f.biUnion sides ↔ e ∈ edges := by
  simp [net,edges,Finset.mem_biUnion,sides_mem,triples,sideOf]

theorem surface23 : Surface net := by
  have unique : faces.all (fun x => faces.all fun y => (triples x).all fun e =>
      decide (sideOf e y → x = y)) = true := by decide +kernel
  have border : (cycle 23 15).all (fun e => decide (e ∈ edges)) = true := by decide +kernel
  have reverse : edges.all (fun e => decide (e.swap ∈ edges ↔ e ∉ cycle 23 15)) = true := by decide +kernel
  have proper : faces.all (fun x => decide (x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at unique border reverse proper
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy e ex ey
    exact unique x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) e
      (by simpa [triples,sideOf] using ex) ey
  · intro e he
    exact (memEdge _).mpr (border e (List.mem_toFinset.mp he))
  · intro e he
    rw [memEdge,reverse e ((memEdge e).mp he)]
    simp [net]
  · exact fun x hx => proper x (List.mem_toFinset.mp hx)

theorem rimEq (x : Fin 23 × Fin 23) :
    x ∈ net.b ↔ ∃ i < 15, x = (rimSite i,rimSite (i+1)) := by
  change x ∈ (cycle 23 15).toFinset ↔ _
  have e : cycle 23 15 = (List.range 15).map (fun i => (rimSite i,rimSite (i+1))) :=
    by decide +kernel
  rw [e,List.mem_toFinset,List.mem_map]
  simp only [List.mem_range]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm

-- 15 pairs of endpoint inequalities and 29 triples of disk inequalities.
def network (z : Layout 23) (s : ℝ) (θ : ℕ → ℝ) : Prop :=
  θ 15 = θ 0+2*π ∧
  (∀ i < 15, θ i ≤ θ (i+1) ∧ θ (i+1)-θ i ≤ arc23 ∧
    d (Plantri.pt (θ i)) (z (rimSite i)) ≤ s ∧
    d (Plantri.pt (θ (i+1))) (z (rimSite i)) ≤ s) ∧
  ∀ x ∈ faces, meet z s x

theorem sufficient {z s θ} (lt : s < cutoff) (h : network z s θ) : Covers z s := by
  apply closed_covers surface23
  refine ⟨⟨15,by decide,rimSite,θ,rfl,h.1,?_,rimEq,?_⟩,?_⟩
  · intro i hi j hj e
    simpa [rimSite,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val e
  · intro i hi
    obtain ⟨ord,len,a,b⟩ := h.2.1 i hi
    have gap : arc23 < π := by norm_num [arc23,Grid.unit]; linarith [pi_pos]
    exact ⟨ord,Grid.arc_inside (len.trans_lt gap) (lt.le.trans (by norm_num [cutoff])) a b⟩
  · intro x m
    exact h.2.2 x (List.mem_toFinset.mp m)

theorem asNetwork {z : Layout 23} {s : ℝ} {u : ℕ → Fin 23} {θ : ℕ → ℝ}
    {L : List (Face 23)} (lt : s < cutoff) (seq : ∀ i < 15, (u i).val = i)
    (ar : Arcs z s 15 u θ) (lap : θ 15 = θ 0+2*π) (eq : Tree15.terminal = some L)
    (m : ∀ x ∈ L, meet z s x) : network z s θ := by
  refine ⟨lap,?_,by simpa [faces,eq] using m⟩
  intro i hi
  obtain ⟨ord,c⟩ := ar i hi
  have len := span_sum span23 lt ar (Nat.le_succ i) hi
  have same : rimSite i = u i := Fin.ext (by simp [rimSite,Nat.mod_eq_of_lt hi,seq i hi])
  rw [same]
  exact ⟨ord,by push_cast at len; linarith,c _ ⟨le_rfl,ord⟩,c _ ⟨ord,le_rfl⟩⟩
#print axioms sufficient
#print axioms asNetwork
end
end DiskCover.Independent23
