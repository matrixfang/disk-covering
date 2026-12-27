import DiskCovering.Certificates.WitnessCover

namespace Cover21
open DiskCover DiskCover.Plantri Finset

private structure ListMesh (n : ℕ) where
  v : List (Fin n)
  b : List (Fin n × Fin n)
  f : List (Face n)

private def ListMesh.toMesh {n : ℕ} (m : ListMesh n) : Mesh n :=
  ⟨m.v.toFinset, m.b.toFinset, m.f.toFinset⟩

private inductive DiskStep (n : ℕ)
  | ear (i j a : Fin n)
  | join (i j k : Fin n)

private theorem toFinset_filter_bne {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (l.filter (· != x)).toFinset = l.toFinset.erase x := by
  ext y
  simp [bne_iff_ne, and_comm]

private def stepMesh {n : ℕ} (m : ListMesh n) : DiskStep n → Option (ListMesh n)
  | .ear i j a =>
    if decide ((i, j) ∈ m.b ∧ a ∉ m.v) then
      some ⟨a :: m.v, (i, a) :: (a, j) :: m.b.filter (· != (i, j)), (j, i, a) :: m.f⟩
    else none
  | .join i j k =>
    if decide ((i, j) ∈ m.b ∧ (j, k) ∈ m.b ∧ i ≠ k ∧
        ∀ x ∈ m.f, ¬ (i ∈ [x.1, x.2.1, x.2.2] ∧ k ∈ [x.1, x.2.1, x.2.2])) then
      some ⟨m.v, (i, k) :: (m.b.filter (· != (i, j))).filter (· != (j, k)), (k, j, i) :: m.f⟩
    else none

private theorem stepMesh_sound {n : ℕ} {m m' : ListMesh n} {s : DiskStep n}
    (hd : Disk m.toMesh) (hs : stepMesh m s = some m') : Disk m'.toMesh := by
  cases s with
  | ear i j a =>
    simp only [stepMesh, Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hb, hv⟩, rfl⟩
    have h1 : (i, j) ∈ m.toMesh.b := List.mem_toFinset.mpr hb
    have h2 : a ∉ m.toMesh.v := fun h => hv (List.mem_toFinset.mp h)
    simpa only [ListMesh.toMesh, List.toFinset_cons, toFinset_filter_bne] using Disk.ear hd h1 h2
  | join i j k =>
    simp only [stepMesh, Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hb1, hb2, hne, hfresh⟩, rfl⟩
    have h1 : (i, j) ∈ m.toMesh.b := List.mem_toFinset.mpr hb1
    have h2 : (j, k) ∈ m.toMesh.b := List.mem_toFinset.mpr hb2
    have h3 : ¬ edge m.toMesh i k := by
      rintro ⟨x, hx, hik⟩
      exact hfresh x (List.mem_toFinset.mp hx) hik
    simpa only [ListMesh.toMesh, List.toFinset_cons, toFinset_filter_bne] using
      Disk.join hd h1 h2 hne h3

private def runSteps {n : ℕ} : ListMesh n → List (DiskStep n) → Option (ListMesh n)
  | m, [] => some m
  | m, s :: ss => match stepMesh m s with
    | some m' => runSteps m' ss
    | none => none

private theorem runSteps_sound {n : ℕ} {m m' : ListMesh n} {ss : List (DiskStep n)}
    (hd : Disk m.toMesh) (hr : runSteps m ss = some m') : Disk m'.toMesh := by
  induction ss generalizing m with
  | nil =>
    simp only [runSteps, Option.some.injEq] at hr
    exact hr ▸ hd
  | cons s ss ih =>
    simp only [runSteps] at hr
    cases h : stepMesh m s with
    | none => simp [h] at hr
    | some m₁ =>
      simp only [h] at hr
      exact ih (stepMesh_sound hd h) hr

private def initMesh {n : ℕ} (i j k : Fin n) : ListMesh n :=
  ⟨[i, j, k], [(i, j), (j, k), (k, i)], [(i, j, k)]⟩

private theorem initMesh_sound {n : ℕ} {i j k : Fin n}
    (h : decide (i ≠ j ∧ j ≠ k ∧ k ≠ i) = true) : Disk (initMesh i j k).toMesh := by
  rw [decide_eq_true_eq] at h
  have d0 := Disk.tri i j k h.1 h.2.1 h.2.2
  convert d0 using 1
  simp only [initMesh, ListMesh.toMesh]
  congr 1 <;> (ext x; simp)

private def sameElems {α : Type*} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (· ∈ ys) && ys.all (· ∈ xs)

private theorem sameElems_toFinset {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : sameElems xs ys = true) : xs.toFinset = ys.toFinset := by
  simp only [sameElems, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨fun hx => h.1 x hx, fun hy => h.2 x hy⟩

private theorem allFin_toFinset {n : ℕ} {xs : List (Fin n)}
    (h : (List.finRange n).all (· ∈ xs) = true) : xs.toFinset = univ := by
  rw [List.all_eq_true] at h
  ext x
  simp only [List.mem_toFinset, mem_univ, iff_true]
  exact decide_eq_true_eq.mp (h x (List.mem_finRange x))

private def checkTarget {n : ℕ} (i j k : Fin n) (ss : List (DiskStep n))
    (b : List (Fin n × Fin n)) (f : List (Face n)) : Bool :=
  decide (i ≠ j ∧ j ≠ k ∧ k ≠ i) &&
  match runSteps (initMesh i j k) ss with
  | none => false
  | some m => (List.finRange n).all (· ∈ m.v) && sameElems m.b b && sameElems m.f f

private theorem disk_of_checkTarget {n : ℕ} {i j k : Fin n} {ss : List (DiskStep n)}
    {b : List (Fin n × Fin n)} {f : List (Face n)}
    (ok : checkTarget i j k ss b f = true) :
    Disk ⟨univ, b.toFinset, f.toFinset⟩ := by
  unfold checkTarget at ok
  rw [Bool.and_eq_true] at ok
  rcases ok with ⟨htri, hrun⟩
  cases hr : runSteps (initMesh i j k) ss with
  | none => simp [hr] at hrun
  | some m =>
    simp only [hr, Bool.and_eq_true] at hrun
    rcases hrun with ⟨⟨hv, hb⟩, hf⟩
    have hd := runSteps_sound (initMesh_sound htri) hr
    simpa only [ListMesh.toMesh, allFin_toFinset hv, sameElems_toFinset hb,
      sameElems_toFinset hf] using hd

def targetB : List (Fin 21 × Fin 21) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 20), (20, 19),
   (19, 7), (7, 8), (8, 9), (9, 10), (10, 0)]

def targetF : List (Face 21) :=
  [(0, 1, 15), (0, 15, 14), (0, 14, 10), (15, 1, 2), (15, 2, 16), (16, 2, 3),
   (16, 3, 4), (16, 4, 11), (11, 4, 5), (11, 5, 6), (11, 6, 18), (18, 6, 20),
   (10, 14, 13), (10, 13, 9), (9, 13, 8), (8, 13, 12), (8, 12, 7), (7, 12, 19),
   (16, 11, 17), (17, 11, 18), (15, 16, 17), (14, 15, 17), (13, 14, 17),
   (12, 13, 17), (12, 17, 18), (19, 12, 18), (19, 18, 20)]

private def steps21 : List (DiskStep 21) :=
  [.ear 15 0 14, .ear 14 0 10, .ear 1 15 2, .ear 2 15 16, .ear 2 16 3,
   .ear 3 16 4, .ear 4 16 11, .ear 4 11 5, .ear 5 11 6, .ear 6 11 18,
   .ear 6 18 20, .ear 14 10 13, .ear 13 10 9, .ear 13 9 8, .ear 13 8 12,
   .ear 12 8 7, .ear 12 7 19, .ear 11 16 17,
   .join 18 11 17, .join 17 16 15, .join 17 15 14, .join 17 14 13,
   .join 17 13 12, .join 18 17 12, .join 18 12 19, .join 20 18 19]

def target : Mesh 21 := ⟨univ, targetB.toFinset, targetF.toFinset⟩

theorem disk : Disk target :=
  disk_of_checkTarget (i := 0) (j := 1) (k := 15) (ss := steps21) (by decide +kernel)

end Cover21
