import Extrema

namespace Cover23.Sparse
noncomputable section
abbrev Key := ℕ × ℕ × ℕ
abbrev Terms := List (Key × ℤ)

def val (f : Key → ℝ) : Terms → ℝ
  | [] => 0
  | (k,c)::ts => c*f k + val f ts

@[simp] theorem val_app (f : Key → ℝ) (xs ys : Terms) :
    val f (xs ++ ys) = val f xs + val f ys := by
  induction xs with
  | nil => simp [val]
  | cons a l ih => rcases a with ⟨k,c⟩; simp [val,ih,add_assoc]

def cancel (k : Key) : ℤ → Terms → Bool
  | c,[] => c == 0
  | c,(j,a)::ts => k == j && cancel k (c+a) ts

theorem cancel_ok (f : Key → ℝ) (k : Key) (xs : Terms) (c : ℤ)
    (h : cancel k c xs) : c*f k + val f xs = 0 := by
  induction xs generalizing c with
  | nil => simp [cancel] at h; simp [h,val]
  | cons a l ih =>
    obtain ⟨j,b⟩ := a
    simp only [cancel,Bool.and_eq_true,beq_iff_eq] at h
    rw [val,← h.1,← add_assoc,← add_mul,← Int.cast_add]
    exact ih _ h.2

-- The hash is only a partitioning heuristic. Leaves check actual keys.
def split (p : Key → Bool) : Terms → Terms → Terms → Terms × Terms
  | s,t,[] => (s,t)
  | s,t,(k,c)::xs => if p k then split p ((k,c)::s) t xs else split p s ((k,c)::t) xs

theorem split_ok (f : Key → ℝ) (p : Key → Bool) (xs s t : Terms) :
    val f (split p s t xs).1 + val f (split p s t xs).2 = val f xs + val f s + val f t := by
  induction xs generalizing s t with
  | nil => simp [split,val]
  | cons a l ih =>
    obtain ⟨k,c⟩ := a
    rw [split]
    split <;> rw [ih] <;> simp only [val] <;> ring

def check (part : ℕ → Key → Bool) : ℕ → Terms → Bool
  | _,[] => true
  | 0,(k,c)::xs => cancel k c xs
  | d+1,x::xs =>
    let v := split (part d) [] [] (x::xs)
    check part d v.1 && check part d v.2

theorem sound (f : Key → ℝ) (part : ℕ → Key → Bool) (d : ℕ) (xs : Terms)
    (h : check part d xs) : val f xs = 0 := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a l => obtain ⟨k,c⟩ := a; exact cancel_ok f k l c h
  | succ d ih =>
    cases xs with
    | nil => rfl
    | cons a l =>
      rw [check] at h
      have e := split_ok f (part d) (a::l) [] []
      rw [ih _ (Bool.and_eq_true _ _ |>.mp h).1,ih _ (Bool.and_eq_true _ _ |>.mp h).2] at e
      simpa [val] using e.symm

def collect {α : Type} (g : α → Terms) : List α → Terms
  | [] => []
  | a::as => g a ++ collect g as

theorem collect_nn {α : Type} (f : Key → ℝ) (g : α → Terms) (p : α → Bool)
    (elem : ∀ a, p a → 0 ≤ val f (g a)) (xs : List α) (h : xs.all p) :
    0 ≤ val f (collect g xs) := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [collect,val_app]
    exact add_nonneg (elem a h.1) (ih h.2)

end
end Cover23.Sparse
