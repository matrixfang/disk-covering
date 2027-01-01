import Pentagon
namespace DiskCover.Gap24
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def grid : I → ℤ × ℤ
  | 0 => (8314221,1781976)
  | 1 => (6943779,5227170)
  | 2 => (4035882,7265366)
  | 3 => (729218,8771797)
  | 4 => (-2606904,7729855)
  | 5 => (-6090482,6644288)
  | 6 => (-7476983,3267167)
  | 7 => (-8881396,0)
  | 8 => (-7476983,-3267167)
  | 9 => (-6090482,-6644288)
  | 10 => (-2606904,-7729855)
  | 11 => (729218,-8771797)
  | 12 => (4035882,-7265366)
  | 13 => (6943779,-5227170)
  | 14 => (8314221,-1781976)
  | 15 => (-4371991,0)
  | 16 => (-3013082,-3367111)
  | 17 => (497930,-4380013)
  | 18 => (3684846,-2825716)
  | 19 => (4474914,0)
  | 20 => (3684846,2825716)
  | 21 => (497930,4380013)
  | 22 => (-3013082,3367111)
  | _ => (46405,0)

def Box24 (c : Layout 24) := ∀ i, |(c i).1 - ((grid i).1:ℝ)/10000000| ≤ 2/10000000 ∧
  |(c i).2 - ((grid i).2:ℝ)/10000000| ≤ 2/10000000
def qd (i j : I) := ((grid i).1-(grid j).1)^2+((grid i).2-(grid j).2)^2

theorem err {x y : ℝ} {a b : ℤ} (ha : |x - (a:ℝ)/10000000| ≤ 2/10000000)
    (hb : |y - (b:ℝ)/10000000| ≤ 2/10000000) (h : |a-b| ≤ 20000000) :
    ((a:ℝ)-b)^2 ≤ 100000000000000*(x-y)^2+200000000 := by
  have t : |(a:ℝ)-b| ≤ 20000000 := by exact_mod_cast h
  have k : |((a:ℝ)-b)-10000000*(x-y)| ≤ 4 := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  have m := mul_le_mul t k (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at m
  linarith [sq_nonneg (((a:ℝ)-b)-10000000*(x-y))]

variable {c : Layout 24} {s : ℝ}
theorem distanceBound (b : Box24 c) (i j : I) :
    (qd i j : ℝ) ≤ 100000000000000*d (c i) (c j)+400000000 := by
  have h : ∀ i j, |(grid i).1-(grid j).1| ≤ 20000000 ∧
      |(grid i).2-(grid j).2| ≤ 20000000 := by decide +kernel
  unfold qd d
  push_cast
  linarith only [err (b i).1 (b j).1 (h i j).1,err (b i).2 (b j).2 (h i j).2]

theorem distinct (b : Box24 c) : Function.Injective c := by
  have h : ∀ i j, i ≠ j → 1000000000000 < qd i j := by decide +kernel
  intro i j e
  by_contra ne
  have k : (1000000000000:ℝ) < qd i j := by exact_mod_cast h i j ne
  have m := distanceBound b i j
  rw [e] at m
  simp [d] at m
  linarith

theorem edges24 (b : Box24 c) (hs : s ≤ 60173/1000000) (i j : I)
    (hi : i ≠ 19) (hj : j ≠ 19) (ne : i ≠ j) (u : d (c 19) (c i) ≤ 4*s)
    (v : d (c 19) (c j) ≤ 4*s) (w : d (c i) (c j) ≤ 4*s) : adjacent i j := by
  have h : ∀ i j, i ≠ 19 → j ≠ 19 → i ≠ j → qd 19 i ≤ 24100000000000 →
      qd 19 j ≤ 24100000000000 → qd i j ≤ 24100000000000 → adjacent i j := by decide +kernel
  have short (a l : I) (e : d (c a) (c l) ≤ 4*s) : qd a l ≤ 24100000000000 := by
    have p : (qd a l : ℝ) ≤ 24100000000000 := by linarith [distanceBound b a l]
    exact_mod_cast p
  exact h i j hi hj ne (short _ _ u) (short _ _ v) (short _ _ w)

theorem inside24 (b : Box24 c) (hs : s ≤ 60173/1000000) (x : P)
    (h : d x (c 19) ≤ s) : sq x < 1 := by
  have a := b 19
  norm_num [grid,abs_le] at a
  have u : (c 19).1^2 ≤ 1/4 := by nlinarith
  have v : (c 19).2^2 ≤ 1/100 := by nlinarith
  unfold d at h
  unfold sq
  linarith [sq_nonneg (x.1-2*(c 19).1),sq_nonneg (x.2-2*(c 19).2)]
#print axioms distinct
#print axioms edges24
end DiskCover.Gap24

