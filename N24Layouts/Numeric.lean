import Boxes
import Mathlib.Tactic.FinCases
namespace DiskCover.Gap24
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem scaleBounds {r s l u : ℝ} (hr : 0 < r) (_hl : 0 ≤ l) (hu : 0 ≤ u)
    (low : (l^2+1/4)*r ≤ s) (high : s ≤ (u^2+1/4)*r) :
    l ≤ Real.sqrt (s/r-1/4) ∧ Real.sqrt (s/r-1/4) ≤ u := by
  have a : l^2 ≤ s/r-1/4 := le_sub_iff_add_le.mpr ((le_div_iff₀ hr).mpr low)
  have b : s/r-1/4 ≤ u^2 := sub_le_iff_le_add.mpr ((div_le_iff₀ hr).mpr high)
  have e := Real.sq_sqrt ((sq_nonneg _).trans a)
  have n := Real.sqrt_nonneg (s/r-1/4)
  constructor <;> nlinarith
theorem linBox {t l u x a b : ℝ} (ht : l ≤ t ∧ t ≤ u) (hl : 0 ≤ l)
    (hx : a ≤ x ∧ x ≤ b) : min (l*a) (u*a) ≤ t*x ∧ t*x ≤ max (l*b) (u*b) := by
  have h := hl.trans ht.1
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hx.1 h)
    rcases le_total 0 a with ha|ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ht.1 ha)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right ht.2 ha)
  apply le_trans (mul_le_mul_of_nonneg_left hx.2 h)
  rcases le_total 0 b with hb|hb
  · exact (mul_le_mul_of_nonneg_right ht.2 hb).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_right ht.1 hb).trans (le_max_left _ _)
theorem boundSq {x a b : ℝ} (h : a ≤ x ∧ x ≤ b) : x^2 ≤ max (a^2) (b^2) := by
  rcases le_total x 0 with k|k
  · exact le_trans (by nlinarith : x^2 ≤ a^2) (le_max_left _ _)
  exact le_trans (by nlinarith : x^2 ≤ b^2) (le_max_right _ _)
def test (a b o : P) (s : ℝ) :=
  0 < d a b ∧ d a b < 4*s ∧ s < d (midP a b) o ∧ d (meetP a b s) o ≤ s

theorem test0 {a b o : P} {s : ℝ} (hs : 60172/1000000 ≤ s ∧ s ≤ 60173/1000000)
    (ha : |a.1-(46405)/10000000| ≤ 2/10000000 ∧ |a.2-(0)/10000000| ≤ 2/10000000)
    (hb : |b.1-(3684846)/10000000| ≤ 2/10000000 ∧ |b.2-(-2825716)/10000000| ≤ 2/10000000)
    (ho : |o.1-4474914/10000000| ≤ 2/10000000 ∧ |o.2-0/10000000| ≤ 2/10000000) :
    test a b o s := by
  simp only [abs_le] at ha hb ho
  have hx : (3638437:ℝ)/10000000 ≤ b.1-a.1 ∧ b.1-a.1 ≤ (3638445:ℝ)/10000000 := by constructor <;> linarith
  have hy : (-2825720:ℝ)/10000000 ≤ b.2-a.2 ∧ b.2-a.2 ≤ (-2825712:ℝ)/10000000 := by constructor <;> linarith
  have bx := boundSq hx
  have by' := boundSq hy
  norm_num [max_def] at bx by'
  have dd : (212226:ℝ)/1000000 ≤ d a b ∧ d a b ≤ (212232:ℝ)/1000000 := by
    unfold d
    constructor
    · linarith only [hx.1,hx.2,hy.1,hy.2,sq_nonneg (b.1-a.1-(3638441:ℝ)/10000000),sq_nonneg (b.2-a.2-(-2825716:ℝ)/10000000)]
    linarith only [bx,by']
  have pos : 0 < d a b := by linarith only [dd]
  refine ⟨pos,by linarith only [dd,hs],?_,?_⟩
  · simp only [d,midP]
    linarith only [ha,hb,ho,hs,sq_nonneg ((a.1+b.1)/2-o.1-(-5218577:ℝ)/20000000),
      sq_nonneg ((a.2+b.2)/2-o.2-(-2825716:ℝ)/20000000)]
  have t := scaleBounds (s := s) (l := 182/1000) (u := 185/1000) pos
    (by norm_num) (by norm_num) (by linarith only [dd,hs]) (by linarith only [dd,hs])
  have tx := linBox t (by norm_num) hx
  have ty := linBox t (by norm_num) hy
  norm_num [min_def,max_def] at tx ty
  have w1 : (-2105769:ℝ)/10000000 ≤ (meetP a b s).1-o.1 ∧ (meetP a b s).1-o.1 ≤ (-2075769:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z1 := boundSq w1
  norm_num [max_def] at z1
  have w2 : (-760204:ℝ)/10000000 ≤ (meetP a b s).2-o.2 ∧ (meetP a b s).2-o.2 ≤ (-730204:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z2 := boundSq w2
  norm_num [max_def] at z2
  unfold d at *
  linarith only [z1,z2,hs]

theorem test1 {a b o : P} {s : ℝ} (hs : 60172/1000000 ≤ s ∧ s ≤ 60173/1000000)
    (ha : |a.1-(3684846)/10000000| ≤ 2/10000000 ∧ |a.2-(-2825716)/10000000| ≤ 2/10000000)
    (hb : |b.1-(8314221)/10000000| ≤ 2/10000000 ∧ |b.2-(-1781976)/10000000| ≤ 2/10000000)
    (ho : |o.1-4474914/10000000| ≤ 2/10000000 ∧ |o.2-0/10000000| ≤ 2/10000000) :
    test a b o s := by
  simp only [abs_le] at ha hb ho
  have hx : (4629371:ℝ)/10000000 ≤ b.1-a.1 ∧ b.1-a.1 ≤ (4629379:ℝ)/10000000 := by constructor <;> linarith
  have hy : (1043736:ℝ)/10000000 ≤ b.2-a.2 ∧ b.2-a.2 ≤ (1043744:ℝ)/10000000 := by constructor <;> linarith
  have bx := boundSq hx
  have by' := boundSq hy
  norm_num [max_def] at bx by'
  have dd : (225202:ℝ)/1000000 ≤ d a b ∧ d a b ≤ (225208:ℝ)/1000000 := by
    unfold d
    constructor
    · linarith only [hx.1,hx.2,hy.1,hy.2,sq_nonneg (b.1-a.1-(4629375:ℝ)/10000000),sq_nonneg (b.2-a.2-(1043740:ℝ)/10000000)]
    linarith only [bx,by']
  have pos : 0 < d a b := by linarith only [dd]
  refine ⟨pos,by linarith only [dd,hs],?_,?_⟩
  · simp only [d,midP]
    linarith only [ha,hb,ho,hs,sq_nonneg ((a.1+b.1)/2-o.1-(3049239:ℝ)/20000000),
      sq_nonneg ((a.2+b.2)/2-o.2-(-4607692:ℝ)/20000000)]
  have t := scaleBounds (s := s) (l := 130/1000) (u := 133/1000) pos
    (by norm_num) (by norm_num) (by linarith only [dd,hs]) (by linarith only [dd,hs])
  have tx := linBox t (by norm_num) hx
  have ty := linBox t (by norm_num) hy
  norm_num [min_def,max_def] at tx ty
  have w1 : (1372367:ℝ)/10000000 ≤ (meetP a b s).1-o.1 ∧ (meetP a b s).1-o.1 ≤ (1402367:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z1 := boundSq w1
  norm_num [max_def] at z1
  have w2 : (-1710083:ℝ)/10000000 ≤ (meetP a b s).2-o.2 ∧ (meetP a b s).2-o.2 ≤ (-1680083:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z2 := boundSq w2
  norm_num [max_def] at z2
  unfold d at *
  linarith only [z1,z2,hs]

theorem test2 {a b o : P} {s : ℝ} (hs : 60172/1000000 ≤ s ∧ s ≤ 60173/1000000)
    (ha : |a.1-(8314221)/10000000| ≤ 2/10000000 ∧ |a.2-(-1781976)/10000000| ≤ 2/10000000)
    (hb : |b.1-(8314221)/10000000| ≤ 2/10000000 ∧ |b.2-(1781976)/10000000| ≤ 2/10000000)
    (ho : |o.1-4474914/10000000| ≤ 2/10000000 ∧ |o.2-0/10000000| ≤ 2/10000000) :
    test a b o s := by
  simp only [abs_le] at ha hb ho
  have hx : (-4:ℝ)/10000000 ≤ b.1-a.1 ∧ b.1-a.1 ≤ (4:ℝ)/10000000 := by constructor <;> linarith
  have hy : (3563948:ℝ)/10000000 ≤ b.2-a.2 ∧ b.2-a.2 ≤ (3563956:ℝ)/10000000 := by constructor <;> linarith
  have bx := boundSq hx
  have by' := boundSq hy
  norm_num [max_def] at bx by'
  have dd : (127014:ℝ)/1000000 ≤ d a b ∧ d a b ≤ (127020:ℝ)/1000000 := by
    unfold d
    constructor
    · linarith only [hx.1,hx.2,hy.1,hy.2,sq_nonneg (b.1-a.1-(0:ℝ)/10000000),sq_nonneg (b.2-a.2-(3563952:ℝ)/10000000)]
    linarith only [bx,by']
  have pos : 0 < d a b := by linarith only [dd]
  refine ⟨pos,by linarith only [dd,hs],?_,?_⟩
  · simp only [d,midP]
    linarith only [ha,hb,ho,hs,sq_nonneg ((a.1+b.1)/2-o.1-(7678614:ℝ)/20000000),
      sq_nonneg ((a.2+b.2)/2-o.2-(0:ℝ)/20000000)]
  have t := scaleBounds (s := s) (l := 472/1000) (u := 475/1000) pos
    (by norm_num) (by norm_num) (by linarith only [dd,hs]) (by linarith only [dd,hs])
  have tx := linBox t (by norm_num) hx
  have ty := linBox t (by norm_num) hy
  norm_num [min_def,max_def] at tx ty
  have w1 : (2136775:ℝ)/10000000 ≤ (meetP a b s).1-o.1 ∧ (meetP a b s).1-o.1 ≤ (2166775:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z1 := boundSq w1
  norm_num [max_def] at z1
  have w2 : (-15000:ℝ)/10000000 ≤ (meetP a b s).2-o.2 ∧ (meetP a b s).2-o.2 ≤ (15000:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z2 := boundSq w2
  norm_num [max_def] at z2
  unfold d at *
  linarith only [z1,z2,hs]

theorem test3 {a b o : P} {s : ℝ} (hs : 60172/1000000 ≤ s ∧ s ≤ 60173/1000000)
    (ha : |a.1-(8314221)/10000000| ≤ 2/10000000 ∧ |a.2-(1781976)/10000000| ≤ 2/10000000)
    (hb : |b.1-(3684846)/10000000| ≤ 2/10000000 ∧ |b.2-(2825716)/10000000| ≤ 2/10000000)
    (ho : |o.1-4474914/10000000| ≤ 2/10000000 ∧ |o.2-0/10000000| ≤ 2/10000000) :
    test a b o s := by
  simp only [abs_le] at ha hb ho
  have hx : (-4629379:ℝ)/10000000 ≤ b.1-a.1 ∧ b.1-a.1 ≤ (-4629371:ℝ)/10000000 := by constructor <;> linarith
  have hy : (1043736:ℝ)/10000000 ≤ b.2-a.2 ∧ b.2-a.2 ≤ (1043744:ℝ)/10000000 := by constructor <;> linarith
  have bx := boundSq hx
  have by' := boundSq hy
  norm_num [max_def] at bx by'
  have dd : (225202:ℝ)/1000000 ≤ d a b ∧ d a b ≤ (225208:ℝ)/1000000 := by
    unfold d
    constructor
    · linarith only [hx.1,hx.2,hy.1,hy.2,sq_nonneg (b.1-a.1-(-4629375:ℝ)/10000000),sq_nonneg (b.2-a.2-(1043740:ℝ)/10000000)]
    linarith only [bx,by']
  have pos : 0 < d a b := by linarith only [dd]
  refine ⟨pos,by linarith only [dd,hs],?_,?_⟩
  · simp only [d,midP]
    linarith only [ha,hb,ho,hs,sq_nonneg ((a.1+b.1)/2-o.1-(3049239:ℝ)/20000000),
      sq_nonneg ((a.2+b.2)/2-o.2-(4607692:ℝ)/20000000)]
  have t := scaleBounds (s := s) (l := 130/1000) (u := 133/1000) pos
    (by norm_num) (by norm_num) (by linarith only [dd,hs]) (by linarith only [dd,hs])
  have tx := linBox t (by norm_num) hx
  have ty := linBox t (by norm_num) hy
  norm_num [min_def,max_def] at tx ty
  have w1 : (1372367:ℝ)/10000000 ≤ (meetP a b s).1-o.1 ∧ (meetP a b s).1-o.1 ≤ (1402367:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z1 := boundSq w1
  norm_num [max_def] at z1
  have w2 : (1680083:ℝ)/10000000 ≤ (meetP a b s).2-o.2 ∧ (meetP a b s).2-o.2 ≤ (1710083:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z2 := boundSq w2
  norm_num [max_def] at z2
  unfold d at *
  linarith only [z1,z2,hs]

theorem test4 {a b o : P} {s : ℝ} (hs : 60172/1000000 ≤ s ∧ s ≤ 60173/1000000)
    (ha : |a.1-(3684846)/10000000| ≤ 2/10000000 ∧ |a.2-(2825716)/10000000| ≤ 2/10000000)
    (hb : |b.1-(46405)/10000000| ≤ 2/10000000 ∧ |b.2-(0)/10000000| ≤ 2/10000000)
    (ho : |o.1-4474914/10000000| ≤ 2/10000000 ∧ |o.2-0/10000000| ≤ 2/10000000) :
    test a b o s := by
  simp only [abs_le] at ha hb ho
  have hx : (-3638445:ℝ)/10000000 ≤ b.1-a.1 ∧ b.1-a.1 ≤ (-3638437:ℝ)/10000000 := by constructor <;> linarith
  have hy : (-2825720:ℝ)/10000000 ≤ b.2-a.2 ∧ b.2-a.2 ≤ (-2825712:ℝ)/10000000 := by constructor <;> linarith
  have bx := boundSq hx
  have by' := boundSq hy
  norm_num [max_def] at bx by'
  have dd : (212226:ℝ)/1000000 ≤ d a b ∧ d a b ≤ (212232:ℝ)/1000000 := by
    unfold d
    constructor
    · linarith only [hx.1,hx.2,hy.1,hy.2,sq_nonneg (b.1-a.1-(-3638441:ℝ)/10000000),sq_nonneg (b.2-a.2-(-2825716:ℝ)/10000000)]
    linarith only [bx,by']
  have pos : 0 < d a b := by linarith only [dd]
  refine ⟨pos,by linarith only [dd,hs],?_,?_⟩
  · simp only [d,midP]
    linarith only [ha,hb,ho,hs,sq_nonneg ((a.1+b.1)/2-o.1-(-5218577:ℝ)/20000000),
      sq_nonneg ((a.2+b.2)/2-o.2-(2825716:ℝ)/20000000)]
  have t := scaleBounds (s := s) (l := 182/1000) (u := 185/1000) pos
    (by norm_num) (by norm_num) (by linarith only [dd,hs]) (by linarith only [dd,hs])
  have tx := linBox t (by norm_num) hx
  have ty := linBox t (by norm_num) hy
  norm_num [min_def,max_def] at tx ty
  have w1 : (-2105769:ℝ)/10000000 ≤ (meetP a b s).1-o.1 ∧ (meetP a b s).1-o.1 ≤ (-2075769:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z1 := boundSq w1
  norm_num [max_def] at z1
  have w2 : (730204:ℝ)/10000000 ≤ (meetP a b s).2-o.2 ∧ (meetP a b s).2-o.2 ≤ (760204:ℝ)/10000000 := by
    simp only [meetP]
    constructor <;> linarith only [ha,hb,ho,tx,ty]
  have z2 := boundSq w2
  norm_num [max_def] at z2
  unfold d at *
  linarith only [z1,z2,hs]

theorem fiveBoxes {c : Layout 24} {s : ℝ} (b : Box24 c) (hs : 60172/1000000 ≤ s ∧ s ≤ 60173/1000000)
    (cov : Covers c s) (z : P) :
    Covers (replace c z) s ↔ ∀ k, d (points c s k) z ≤ s := by
  apply concrete c (by linarith) cov (inside24 b hs.2) (edges24 b hs.2)
  intro k
  fin_cases k
  · apply test0 hs
    · simpa [grid,left,right] using b 23
    · simpa [grid,left,right] using b 18
    · simpa [grid,left,right] using b 19
  · apply test1 hs
    · simpa [grid,left,right] using b 18
    · simpa [grid,left,right] using b 14
    · simpa [grid,left,right] using b 19
  · apply test2 hs
    · simpa [grid,left,right] using b 14
    · simpa [grid,left,right] using b 0
    · simpa [grid,left,right] using b 19
  · apply test3 hs
    · simpa [grid,left,right] using b 0
    · simpa [grid,left,right] using b 20
    · simpa [grid,left,right] using b 19
  · apply test4 hs
    · simpa [grid,left,right] using b 20
    · simpa [grid,left,right] using b 23
    · simpa [grid,left,right] using b 19
#print axioms fiveBoxes
end DiskCover.Gap24

