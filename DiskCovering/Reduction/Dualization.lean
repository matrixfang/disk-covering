import DiskCovering.Reduction.DualBuild

-- Instantiate the finite gluing theorem for clipped Voronoi cells and discharge the original targets.

namespace DiskCover.Plantri
variable {n : ℕ} {c : Layout n} {v : Finset (Fin n)}

theorem surface_of_cells (w : Cycle c v) (strict : StrictCells c v) :
    Surface v (Kept w) (Tile w) where
  ends := fun e => ⟨e.1,e.2.1,e.2.2.1⟩
  sym := fun e => e.swap
  side := by
    rintro i j k ⟨p,h⟩
    exact h.kept
  turn := by
    rintro i j k ⟨p,h⟩
    exact ⟨p,h.turn⟩
  swap := by
    rintro i j k ⟨p,h⟩
    exact ⟨p,h.swap⟩
  thin := fun a b r => fan_thin strict a b r
  connected := by
    intro k hk A step i hi ai j hj
    obtain ⟨ik,iv⟩ := Finset.mem_erase.mp hi
    obtain ⟨jk,jv⟩ := Finset.mem_erase.mp hj
    exact connected_delete w strict iv jv hk ik jk A ai
      (fun a b ak bk e => step a b (Finset.mem_erase.mpr ⟨ak,e.1⟩)
        (Finset.mem_erase.mpr ⟨bk,e.2.1⟩) e)
  exactW := kept_exact w strict

theorem rim_of_cells (w : Cycle c v) (strict : StrictCells c v) (one : Single c v) :
    Rim (Kept w) (Tile w) w.l w.u where
  big := w.big
  close := w.close
  inj := w.inj
  edge := fun _ ht => w.kept ht
  free := by
    intro m hm k l a b
    exact rim_fan_thin strict one hm a b

theorem fill_cycle (w : Cycle c v) (strict : StrictCells c v) (one : Single c v) :
    ∃ g, Filling w g := by
  obtain ⟨g,disk,verts,border,faces⟩ :=
    build (surface_of_cells w strict) (rim_of_cells w strict one)
  refine ⟨g,verts,disk,border,?_⟩
  intro x hx
  obtain ⟨p,h⟩ := faces x hx
  exact ⟨p,h.inside,h.ni,h.nj,h.nk⟩

theorem dualization : Dualization := by
  intro n c v ne strict one
  obtain ⟨w⟩ := cycle_exists one strict ne
  obtain ⟨g,h⟩ := fill_cycle w strict one
  exact ⟨g,h.dual⟩

theorem target : Target := target_of_dualization dualization

theorem catalogue_target : CatalogueTarget := catalogue_of_target target

-- This also preserves the input squared radius, without a limiting argument.
theorem same_radius {s : ℝ} (cov : Covers c s) (lt : s < 1) :
    ∃ (g : Mesh n) (z : Layout n), Disk g ∧ g.v = Finset.univ ∧ Witness g z s := by
  obtain ⟨u,ne,strict,one,sub⟩ := prepare cov lt
  obtain ⟨g,du⟩ := dualization n c u ne strict one
  exact pad du.2.1 (extract sub du)

#print axioms dualization
#print axioms target
#print axioms catalogue_target
#print axioms same_radius

end DiskCover.Plantri
