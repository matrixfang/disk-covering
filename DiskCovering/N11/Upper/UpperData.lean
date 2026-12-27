import DiskCovering.N11.Upper.Arc
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real Cover11 Finset

variable {z : Z}

theorem range11 (hz : z ∈ box) : 144/1000 ≤ z 56 ∧ z 56 ≤ cap11 := by
  unfold cap11
  constructor <;> linarith only [abs_le.mp (tight56 hz)]

private theorem aligned_pair {x y ax ay : ℝ} (n kx0 kx1 ky0 ky1 : ℤ)
    (hx : |x - ax| ≤ 1 / 10^14) (hy : |y - ay| ≤ 1 / 10^14)
    (he : (endOKBool n 100000000 0 kx0 && endOKBool n (-100000000) 0 kx1 &&
           endOKBool n 0 100000000 ky0 && endOKBool n 0 (-100000000) ky1) = true)
    (hbx : ax - (kx0 : ℝ) / 100000000 + 1 / 10^14 ≤ 1 / 2000 ∧
           -(kx1 : ℝ) / 100000000 - ax + 1 / 10^14 ≤ 1 / 2000)
    (hby : ay - (ky0 : ℝ) / 100000000 + 1 / 10^14 ≤ 1 / 2000 ∧
           -(ky1 : ℝ) / 100000000 - ay + 1 / 10^14 ≤ 1 / 2000) :
    d (x, y) (pt (n * unit)) ≤ 1 / 1000000 := by
  simp only [Bool.and_eq_true, endOKBool_iff] at he
  rcases he with ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩
  have lx := endPt e0
  have ux := endPt e1
  have ly := endPt e2
  have uy := endPt e3
  push_cast at lx ux ly uy
  have b0 : |x - cos (n * unit)| ≤ 1 / 2000 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hx]
  have b1 : |y - sin (n * unit)| ≤ 1 / 2000 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hy]
  change (x - cos (n * unit)) ^ 2 + (y - sin (n * unit)) ^ 2 ≤ 1 / 1000000
  nlinarith [sq_abs (x - cos (n * unit)), sq_abs (y - sin (n * unit)), abs_nonneg (x - cos (n * unit)), abs_nonneg (y - sin (n * unit))]

private theorem inDisk_pair {x y a b : ℝ}
    (hx : |x - a| ≤ 1 / 10^14) (hy : |y - b| ≤ 1 / 10^14)
    (hab : (|a| + 1 / 10^14) ^ 2 + (|b| + 1 / 10^14) ^ 2 ≤ 1) :
    ((x, y) : P) ∈ D := by
  have bx : |x| ≤ |a| + 1 / 10^14 := by
    have h1 := abs_add_le (x - a) a; rw [sub_add_cancel] at h1; linarith
  have byy : |y| ≤ |b| + 1 / 10^14 := by
    have h1 := abs_add_le (y - b) b; rw [sub_add_cancel] at h1; linarith
  change x ^ 2 + y ^ 2 ≤ 1
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]

private theorem slack_rod_pair {cx cy s px py ax ay : ℝ}
    (hs : 144 / 1000 ≤ s)
    (hx : |cx - ax| ≤ 1 / 10^14) (hy : |cy - ay| ≤ 1 / 10^14)
    (hab : (|px - ax| + 1 / 10^14) ^ 2 + (|py - ay| + 1 / 10^14) ^ 2 ≤ 144 / 1000) :
    sq (((px, py) : P) - (cx, cy)) ≤ s := by
  have bx : |px - cx| ≤ |px - ax| + 1 / 10^14 := by
    have h1 := abs_sub_le px ax cx; linarith [abs_sub_comm cx ax]
  have byy : |py - cy| ≤ |py - ay| + 1 / 10^14 := by
    have h1 := abs_sub_le py ay cy; linarith [abs_sub_comm cy ay]
  change (px - cx) ^ 2 + (py - cy) ^ 2 ≤ s
  nlinarith [sq_abs (px - cx), sq_abs (py - cy), abs_nonneg (px - cx), abs_nonneg (py - cy)]

theorem aligned11 (hz : z ∈ box) : Aligned (candidate z) := by
  constructor
  · change ((1,0) : P) = pt 0
    simp [pt]
  intro j
  fin_cases j
  · exact aligned_pair (-6837039) (-40460850) (40460849) (91449000) (-91449001) (tight0 hz) (tight1 hz) (by decide +kernel) (by norm_num) (by norm_num)
  · exact aligned_pair (-5617874) (-92558370) (92558369) (37854303) (-37854304) (tight2 hz) (tight3 hz) (by decide +kernel) (by norm_num) (by norm_num)
  · exact aligned_pair (-4382126) (-92558370) (92558369) (-37854304) (37854303) (tight4 hz) (tight5 hz) (by decide +kernel) (by norm_num) (by norm_num)
  · exact aligned_pair (-3162961) (-40460850) (40460849) (-91449001) (91449000) (tight6 hz) (tight7 hz) (by decide +kernel) (by norm_num) (by norm_num)
  · exact aligned_pair (-2269077) (14458465) (-14458466) (-98949244) (98949243) (tight8 hz) (tight9 hz) (by decide +kernel) (by norm_num) (by norm_num)
  · exact aligned_pair (-1184140) (73575392) (-73575393) (-67724897) (67724896) (tight10 hz) (tight11 hz) (by decide +kernel) (by norm_num) (by norm_num)
  · change d (1,0) (pt ((0:ℤ)*unit)) ≤ 1/1000000; norm_num [d,pt]
  · exact aligned_pair (1184140) (73575392) (-73575393) (67724896) (-67724897) (tight12 hz) (tight13 hz) (by decide +kernel) (by norm_num) (by norm_num)
  · exact aligned_pair (2269077) (14458465) (-14458466) (98949243) (-98949244) (tight14 hz) (tight15 hz) (by decide +kernel) (by norm_num) (by norm_num)

theorem inDisk (hz : z ∈ box) (i : Fin 11) : faces11 z i ∈ D := by
  fin_cases i
  · exact inDisk_pair (tight16 hz) (tight17 hz) (by norm_num)
  · exact inDisk_pair (tight18 hz) (tight19 hz) (by norm_num)
  · exact inDisk_pair (tight20 hz) (tight21 hz) (by norm_num)
  · exact inDisk_pair (tight22 hz) (tight23 hz) (by norm_num)
  · exact inDisk_pair (tight24 hz) (tight25 hz) (by norm_num)
  · exact inDisk_pair (tight26 hz) (tight27 hz) (by norm_num)
  · exact inDisk_pair (tight28 hz) (tight29 hz) (by norm_num)
  · exact inDisk_pair (tight30 hz) (tight31 hz) (by norm_num)
  · change ((385883/1000000:ℝ))^2+((295977/1000000:ℝ))^2 ≤ 1; norm_num
  · change ((385883/1000000:ℝ))^2+((-295977/1000000:ℝ))^2 ≤ 1; norm_num
  · exact inDisk_pair (tight32 hz) (tight33 hz) (by norm_num)

theorem allRods (h : Root z) (i : Fin 51) : sq ((candidate z).vec i) ≤ z 56 := by
  have hz := h.1
  fin_cases i
  · exact (contacts h 0 (pos_of_tight (tight57 hz) (by decide))).le
  · exact (contacts h 1 (pos_of_tight (tight58 hz) (by decide))).le
  · exact (contacts h 2 (pos_of_tight (tight59 hz) (by decide))).le
  · exact (contacts h 3 (pos_of_tight (tight60 hz) (by decide))).le
  · exact (contacts h 4 (pos_of_tight (tight61 hz) (by decide))).le
  · exact (contacts h 5 (pos_of_tight (tight62 hz) (by decide))).le
  · exact (contacts h 6 (pos_of_tight (tight63 hz) (by decide))).le
  · exact (contacts h 7 (pos_of_tight (tight64 hz) (by decide))).le
  · exact (contacts h 8 (pos_of_tight (tight65 hz) (by decide))).le
  · exact (contacts h 9 (pos_of_tight (tight66 hz) (by decide))).le
  · exact (contacts h 10 (pos_of_tight (tight67 hz) (by decide))).le
  · exact (contacts h 11 (pos_of_tight (tight68 hz) (by decide))).le
  · exact (contacts h 12 (pos_of_tight (tight69 hz) (by decide))).le
  · exact (contacts h 13 (pos_of_tight (tight70 hz) (by decide))).le
  · exact (contacts h 14 (pos_of_tight (tight71 hz) (by decide))).le
  · exact (contacts h 15 (pos_of_tight (tight72 hz) (by decide))).le
  · exact (contacts h 16 (pos_of_tight (tight73 hz) (by decide))).le
  · exact (contacts h 17 (pos_of_tight (tight74 hz) (by decide))).le
  · exact (contacts h 18 (pos_of_tight (tight75 hz) (by decide))).le
  · exact (contacts h 19 (pos_of_tight (tight76 hz) (by decide))).le
  · exact (contacts h 20 (pos_of_tight (tight77 hz) (by decide))).le
  · exact (contacts h 21 (pos_of_tight (tight78 hz) (by decide))).le
  · exact (contacts h 22 (pos_of_tight (tight79 hz) (by decide))).le
  · exact (contacts h 23 (pos_of_tight (tight80 hz) (by decide))).le
  · exact (contacts h 24 (pos_of_tight (tight81 hz) (by decide))).le
  · exact (contacts h 25 (pos_of_tight (tight82 hz) (by decide))).le
  · exact (contacts h 26 (pos_of_tight (tight83 hz) (by decide))).le
  · exact (contacts h 27 (pos_of_tight (tight84 hz) (by decide))).le
  · exact (contacts h 28 (pos_of_tight (tight85 hz) (by decide))).le
  · exact (contacts h 29 (pos_of_tight (tight86 hz) (by decide))).le
  · exact (contacts h 30 (pos_of_tight (tight87 hz) (by decide))).le
  · exact (contacts h 31 (pos_of_tight (tight88 hz) (by decide))).le
  · exact (contacts h 32 (pos_of_tight (tight89 hz) (by decide))).le
  · exact (contacts h 33 (pos_of_tight (tight90 hz) (by decide))).le
  · exact (contacts h 34 (pos_of_tight (tight91 hz) (by decide))).le
  · exact (contacts h 35 (pos_of_tight (tight92 hz) (by decide))).le
  · exact (contacts h 36 (pos_of_tight (tight93 hz) (by decide))).le
  · exact (contacts h 37 (pos_of_tight (tight94 hz) (by decide))).le
  · exact (contacts h 38 (pos_of_tight (tight95 hz) (by decide))).le
  · exact (contacts h 39 (pos_of_tight (tight96 hz) (by decide))).le
  · exact (contacts h 40 (pos_of_tight (tight97 hz) (by decide))).le
  · exact (contacts h 41 (pos_of_tight (tight98 hz) (by decide))).le
  · exact slack_rod_pair (px := 385883/1000000) (py := 295977/1000000) (range11 hz).1 (tight46 hz) (tight47 hz) (by norm_num)
  · exact slack_rod_pair (px := 385883/1000000) (py := 295977/1000000) (range11 hz).1 (tight54 hz) (tight55 hz) (by norm_num)
  · exact slack_rod_pair (px := 385883/1000000) (py := 295977/1000000) (range11 hz).1 (tight48 hz) (tight49 hz) (by norm_num)
  · exact slack_rod_pair (px := 385883/1000000) (py := -295977/1000000) (range11 hz).1 (tight46 hz) (tight47 hz) (by norm_num)
  · exact slack_rod_pair (px := 385883/1000000) (py := -295977/1000000) (range11 hz).1 (tight50 hz) (tight51 hz) (by norm_num)
  · exact slack_rod_pair (px := 385883/1000000) (py := -295977/1000000) (range11 hz).1 (tight52 hz) (tight53 hz) (by norm_num)
  · exact (contacts h 48 (pos_of_tight (tight99 hz) (by decide))).le
  · exact (contacts h 49 (pos_of_tight (tight100 hz) (by decide))).le
  · exact (contacts h 50 (pos_of_tight (tight101 hz) (by decide))).le

end DiskCover.Plantri.Grid
