import DiskCovering.N11.Classification.Tables.EB0
import DiskCovering.N11.Classification.Tables.EB5
import DiskCovering.N11.Classification.Tables.EB10
import DiskCovering.N11.Classification.Tables.EB15
import DiskCovering.N11.Classification.Tables.EB20
import DiskCovering.N11.Classification.Tables.EB25
import DiskCovering.N11.Classification.Tables.EB30
import DiskCovering.N11.Classification.Tables.EB35
import DiskCovering.N11.Classification.Tables.EB40
import DiskCovering.N11.Classification.Tables.EB45
import DiskCovering.N11.Classification.Tables.ET9D4G0
import DiskCovering.N11.Classification.Tables.ET10D5G0
namespace DiskCover.Plantri.FixedRim.Eleven
open Grid Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

open Finset
variable {t : ℝ}
def rows49 : List (Mesh 11) := [Grid.row23594, Grid.row23836, Grid.row23842, Grid.row24815, Grid.row24832, Grid.row24836, Grid.row24844, Grid.row24851, Grid.row24859, Grid.row24864, Grid.row24871, Grid.row24877, Grid.row24883, Grid.row24890, Grid.row24894, Grid.row24921, Grid.row24933, Grid.row25046, targetRow, Grid.row25111, Grid.row25163, Grid.row25170, Grid.row25197, Grid.row25298, Grid.row25344, Grid.row25390, Grid.row25400, Grid.row25427, Grid.row25439, Grid.row25451, Grid.row25464, Grid.row26042, Grid.row27314, Grid.row27338, Grid.row28306, Grid.row28350, Grid.row28496, Grid.row29026, Grid.row29143, Grid.row29210, Grid.row58615, Grid.row60265, Grid.row60275, Grid.row60289, Grid.row60301, Grid.row61360, Grid.row61510, Grid.row61673, Grid.row61753]
def rows7 : List (Mesh 11) := [Grid.row23594, Grid.row23836, Grid.row23842, Grid.row24836, Grid.row24894, targetRow, Grid.row58615]
theorem initial49 (le : t ≤ limit) : ImprovementPreserved rows49.toFinset t := by
  intro imp
  by_contra no
  have bad (g : Mesh 11) (m : g ∈ rows49) : ¬FeasibleBelow t g :=
    fun h => no ⟨g,List.mem_toFinset.mpr m,h⟩
  rcases normalized le imp with ne|ne
  · obtain ⟨s⟩ := ne; apply exhaust9 s
    constructor
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=2) (by decide)) (map23842.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=4) (by decide)) (map24832.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=9) (by decide)) (map24864.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=10) (by decide)) (map24871.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=11) (by decide)) (map24877.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=12) (by decide)) (map24883.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=13) (by decide)) (map24890.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=14) (by decide)) (map24894.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=17) (by decide)) (map25046.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=18) (by decide)) (map25059.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=22) (by decide)) (map25197.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=23) (by decide)) (map25298.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=24) (by decide)) (map25344.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=25) (by decide)) (map25390.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=26) (by decide)) (map25400.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=27) (by decide)) (map25427.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=28) (by decide)) (map25439.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=29) (by decide)) (map25451.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=30) (by decide)) (map25464.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=32) (by decide)) (map27314.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=33) (by decide)) (map27338.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=36) (by decide)) (map28496.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=37) (by decide)) (map29026.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=38) (by decide)) (map29143.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=39) (by decide)) (map29210.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=40) (by decide)) (map58615.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=41) (by decide)) (map60265.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=42) (by decide)) (map60275.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=43) (by decide)) (map60289.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=44) (by decide)) (map60301.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=45) (by decide)) (map61360.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=46) (by decide)) (map61510.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=47) (by decide)) (map61673.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=48) (by decide)) (map61753.below h)
  · obtain ⟨s⟩ := ne; apply exhaust10 s
    constructor
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=0) (by decide)) (map23594.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=1) (by decide)) (map23836.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=3) (by decide)) (map24815.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=5) (by decide)) (map24836.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=6) (by decide)) (map24844.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=7) (by decide)) (map24851.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=8) (by decide)) (map24859.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=15) (by decide)) (map24921.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=16) (by decide)) (map24933.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=19) (by decide)) (map25111.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=20) (by decide)) (map25163.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=21) (by decide)) (map25170.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=31) (by decide)) (map26042.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=34) (by decide)) (map28306.below h)
    · exact fun h => bad _ (List.getElem_mem (l:=rows49) (n:=35) (by decide)) (map28350.below h)
theorem smaller {g : Mesh 11} (le : t ≤ limit) (no : ¬ FeasibleBelow limit g) :
    ¬ FeasibleBelow t g := by
  rintro ⟨z,s,p,w⟩
  exact no ⟨z,s,p.trans_le le,w⟩
theorem seven (le : t ≤ limit) : ImprovementPreserved rows7.toFinset t := by
  intro imp
  obtain ⟨g,m,w⟩ := initial49 le imp
  rw [List.mem_toFinset] at m
  simp only [rows49,List.mem_cons,List.not_mem_nil] at m
  rcases m with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|h
  · exact ⟨_,List.mem_toFinset.mpr (List.getElem_mem (l:=rows7) (n:=0) (by decide)),e ▸ w⟩
  · exact ⟨_,List.mem_toFinset.mpr (List.getElem_mem (l:=rows7) (n:=1) (by decide)),e ▸ w⟩
  · exact ⟨_,List.mem_toFinset.mpr (List.getElem_mem (l:=rows7) (n:=2) (by decide)),e ▸ w⟩
  · exact (smaller le Grid.reject24815 (e ▸ w)).elim
  · exact (smaller le Grid.reject24832 (e ▸ w)).elim
  · exact ⟨_,List.mem_toFinset.mpr (List.getElem_mem (l:=rows7) (n:=3) (by decide)),e ▸ w⟩
  · exact (smaller le Grid.reject24844 (e ▸ w)).elim
  · exact (smaller le Grid.reject24851 (e ▸ w)).elim
  · exact (smaller le Grid.reject24859 (e ▸ w)).elim
  · exact (smaller le Grid.reject24864 (e ▸ w)).elim
  · exact (smaller le Grid.reject24871 (e ▸ w)).elim
  · exact (smaller le Grid.reject24877 (e ▸ w)).elim
  · exact (smaller le Grid.reject24883 (e ▸ w)).elim
  · exact (smaller le Grid.reject24890 (e ▸ w)).elim
  · exact ⟨_,List.mem_toFinset.mpr (List.getElem_mem (l:=rows7) (n:=4) (by decide)),e ▸ w⟩
  · exact (smaller le Grid.reject24921 (e ▸ w)).elim
  · exact (smaller le Grid.reject24933 (e ▸ w)).elim
  · exact (smaller le Grid.reject25046 (e ▸ w)).elim
  · exact ⟨_,List.mem_toFinset.mpr (List.getElem_mem (l:=rows7) (n:=5) (by decide)),e ▸ w⟩
  · exact (smaller le Grid.reject25111 (e ▸ w)).elim
  · exact (smaller le Grid.reject25163 (e ▸ w)).elim
  · exact (smaller le Grid.reject25170 (e ▸ w)).elim
  · exact (smaller le Grid.reject25197 (e ▸ w)).elim
  · exact (smaller le Grid.reject25298 (e ▸ w)).elim
  · exact (smaller le Grid.reject25344 (e ▸ w)).elim
  · exact (smaller le Grid.reject25390 (e ▸ w)).elim
  · exact (smaller le Grid.reject25400 (e ▸ w)).elim
  · exact (smaller le Grid.reject25427 (e ▸ w)).elim
  · exact (smaller le Grid.reject25439 (e ▸ w)).elim
  · exact (smaller le Grid.reject25451 (e ▸ w)).elim
  · exact (smaller le Grid.reject25464 (e ▸ w)).elim
  · exact (smaller le Grid.reject26042 (e ▸ w)).elim
  · exact (smaller le Grid.reject27314 (e ▸ w)).elim
  · exact (smaller le Grid.reject27338 (e ▸ w)).elim
  · exact (smaller le Grid.reject28306 (e ▸ w)).elim
  · exact (smaller le Grid.reject28350 (e ▸ w)).elim
  · exact (smaller le Grid.reject28496 (e ▸ w)).elim
  · exact (smaller le Grid.reject29026 (e ▸ w)).elim
  · exact (smaller le Grid.reject29143 (e ▸ w)).elim
  · exact (smaller le Grid.reject29210 (e ▸ w)).elim
  · exact ⟨_,List.mem_toFinset.mpr (List.getElem_mem (l:=rows7) (n:=6) (by decide)),e ▸ w⟩
  · exact (smaller le Grid.reject60265 (e ▸ w)).elim
  · exact (smaller le Grid.reject60275 (e ▸ w)).elim
  · exact (smaller le Grid.reject60289 (e ▸ w)).elim
  · exact (smaller le Grid.reject60301 (e ▸ w)).elim
  · exact (smaller le Grid.reject61360 (e ▸ w)).elim
  · exact (smaller le Grid.reject61510 (e ▸ w)).elim
  · exact (smaller le Grid.reject61673 (e ▸ w)).elim
  · exact (smaller le Grid.reject61753 (e ▸ w)).elim
  · contradiction
theorem single (le : t ≤ limit) : ImprovementPreserved {targetRow} t := by
  intro imp
  obtain ⟨g,m,w⟩ := seven le imp
  rw [List.mem_toFinset] at m
  simp only [rows7,List.mem_cons,List.not_mem_nil] at m
  rcases m with e|e|e|e|e|e|e|h
  · exact (smaller le Grid.reject23594 (e ▸ w)).elim
  · exact (smaller le Grid.reject23836 (e ▸ w)).elim
  · exact (smaller le Grid.reject23842 (e ▸ w)).elim
  · exact (smaller le Grid.reject24836 (e ▸ w)).elim
  · exact (smaller le Grid.reject24894 (e ▸ w)).elim
  · exact ⟨targetRow,mem_singleton_self _,e ▸ w⟩
  · exact (smaller le Grid.reject58615 (e ▸ w)).elim
  · contradiction
theorem any_better (le : t ≤ limit) (imp : Improvement 11 t) : FeasibleBelow t targetRow := by
  obtain ⟨g,m,w⟩ := single le imp
  rwa [mem_singleton.mp m] at w

theorem iff_target (le : t ≤ limit) : Improvement 11 t ↔ FeasibleBelow t targetRow := by
  refine ⟨any_better le,?_⟩
  rintro ⟨z,s,lt,w⟩
  exact ⟨z,s,lt,sound w⟩

open DiskCover.Eleven in
theorem preserved : ImprovementPreserved {targetRow} ((bound:ℝ)^2) :=
  single (by norm_num [bound,limit])

#print axioms initial49
#print axioms seven
#print axioms single
#print axioms iff_target
#print axioms preserved
end DiskCover.Plantri.FixedRim.Eleven
