import Closed21
import Arc21

namespace DiskCover.Independent24
open Plantri Plantri.FixedRim TwentyOne Real
noncomputable section

def faces : List (Face 24) := [(15, 16, 23), (16, 17, 23), (17, 18, 23), (18, 19, 23), (19, 20, 23), (20, 21, 23), (21, 22, 23), (22, 15, 23), (7, 8, 15), (8, 16, 15), (8, 9, 16), (9, 10, 16), (10, 17, 16), (10, 11, 17), (11, 12, 17), (12, 18, 17), (12, 13, 18), (13, 14, 18), (14, 19, 18), (14, 0, 19), (0, 20, 19), (0, 1, 20), (1, 2, 20), (2, 21, 20), (2, 3, 21), (3, 4, 21), (4, 22, 21), (4, 5, 22), (5, 6, 22), (6, 15, 22), (6, 7, 15)]
def rimSite (i : ℕ) : Fin 24 := ⟨i%15,by omega⟩
def net : Mesh 24 := ⟨Finset.univ,(cycle 24 15).toFinset,faces.toFinset⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def triples (x : Face 24) : List (Pair 24) :=
  [(x.1,x.2.1),(x.2.1,x.2.2),(x.2.2,x.1)]

def edges := faces.flatMap triples

theorem memEdge (e : Pair 24) : e ∈ net.f.biUnion sides ↔ e ∈ edges := by
  simp [net,edges,Finset.mem_biUnion,sides_mem,triples,sideOf]

theorem surface24 : Surface net := by
  have unique : faces.all (fun x => faces.all fun y => (triples x).all fun e =>
      decide (sideOf e y → x = y)) = true := by decide +kernel
  have border : (cycle 24 15).all (fun e => decide (e ∈ edges)) = true := by decide +kernel
  have reverse : edges.all (fun e => decide (e.swap ∈ edges ↔ e ∉ cycle 24 15)) = true := by decide +kernel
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

theorem rimEq (x : Fin 24 × Fin 24) :
    x ∈ net.b ↔ ∃ i < 15, x = (rimSite i,rimSite (i+1)) := by
  change x ∈ (cycle 24 15).toFinset ↔ _
  have e : cycle 24 15 = (List.range 15).map (fun i => (rimSite i,rimSite (i+1))) :=
    by decide +kernel
  rw [e,List.mem_toFinset,List.mem_map]
  simp only [List.mem_range]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm

#print axioms surface24
end
end DiskCover.Independent24
