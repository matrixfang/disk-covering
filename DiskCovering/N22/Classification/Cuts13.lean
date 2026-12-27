import DiskCovering.N22.Classification.Split13
import DiskCovering.N22.Classification.Screen22

namespace DiskCover.TwentyTwo.Tree13
open Plantri Plantri.FixedRim TwentyOne Real Frontier
abbrev Site := Fin 22
abbrev Faces := List (Face 22)
abbrev rim := cycle 22 13
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} {u : ℕ → Site} {θ : ℕ → ℝ}
variable {L : Faces} {σ : Equiv.Perm Site}

structure Good (g : Mesh 22) (z : Layout 22) (s : ℝ) (u : ℕ → Site) (θ : ℕ → ℝ) : Prop where
  surface : Surface g
  boundary : g.b = rim.toFinset
  poolOK : g.f ⊆ pool (permitted 22 13 10)
  seq : Aligned13 rim u
  arcs : Arcs z s 13 u θ
  lap : θ 13 = θ 0 + 2*π
  hit : Witness g z s
  small : s < cutoff
  origin : ∃ v, d (0,0) (z v) ≤ s
  mark : first 13 g.f
  safe : avoids 13 g u

def fixes (σ : Equiv.Perm Site) := ∀ e ∈ rim, σ e.1=e.1 ∧ σ e.2=e.2
theorem owner (a : Good g z s u θ) (r : fixes σ) {i : Site} (h : i.val < 13) :
    σ i = u i.val := by
  obtain ⟨b,e,m,l⟩ := a.seq _ h
  have q : e.1=i := l.trans (Fin.ext b)
  exact (congrArg σ q.symm).trans ((r _ m).1.trans l)

theorem fixed13 (a : Good g z s u θ) (τ : Equiv.Perm Site) (r : fixes τ)
    (i : Site) (h : i.val < 13) : τ i=i :=
  (owner a r h).trans (Fin.ext (a.seq _ h).1)

structure Bridge where
  i : Site
  j : Site
  v : Site
  x : ℕ
  y : ℕ

def links (L : Faces) (b : Bridge) :=
  decide (b.i.val < 13 ∧ b.j.val < 13) && linkAt L b.x b.i b.v && linkAt L b.y b.j b.v

theorem linked (a : Good g z s u θ) (r : fixes σ) (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {b : Bridge} (h : links L b) :
    b.i.val < 13 ∧ b.j.val < 13 ∧ edge g (u b.i.val) (σ b.v) ∧ edge g (u b.j.val) (σ b.v) := by
  simp only [links,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨i,j⟩,x⟩,y⟩ := h
  exact ⟨i,j,owner a r i ▸ edge_at ok x,owner a r j ▸ edge_at ok y⟩

def wide (L : Faces) (b : Bridge) :=
  links L b && decide (b.i.val < b.j.val ∧ 3 < min (b.j.val-b.i.val) (13-(b.j.val-b.i.val)))

theorem wide_ok (a : Good g z s u θ) {b : Bridge} (h : wide L b) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  simp only [wide,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,j,e,f⟩ := linked a r ok h.1
  have q : edge g (σ b.v) (u b.j.val) := by
    obtain ⟨x,m,t,v⟩ := f
    exact ⟨x,m,v,t⟩
  have lt := a.small.trans_le (show cutoff ≤ limit by norm_num [cutoff,limit])
  have := shared lt a.hit a.arcs a.lap h.2.1 j e q (by decide)
  omega

def win (L : Faces) (b : Bridge) := links L b && decide (b.j.val = (b.i.val+3)%13)
theorem win_ok (a : Good g z s u θ) (r : fixes σ) (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {b : Bridge} (h : win L b) : b.i.val < 13 ∧ Window g u b.i.val := by
  simp only [win,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,_,x,y⟩ := linked a r ok h.1
  exact ⟨i,_,x,by rw [← h.2]; exact y⟩

def separate (L : Faces) (b c : Bridge) (k : ℕ) :=
  win L b && win L c && decide (4 ≤ k ∧ k ≤ 9 ∧ c.i.val = (b.i.val+k)%13)
theorem separate_ok (a : Good g z s u θ) {b c : Bridge} {k : ℕ} (h : separate L b c k) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  simp only [separate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨x,y⟩,lo,up,e⟩ := h
  obtain ⟨i,t⟩ := win_ok a r ok x
  have m := (win_ok a r ok y).2
  rw [e] at m
  exact twoWindows a.hit a.small a.arcs a.lap i lo up t m

inductive RejectOrigin
  | pair (b : Bridge)
  | apart (b : Bridge) (i : Site) (x k : ℕ)

def veto (L : Faces) (v : Site) : RejectOrigin → Bool
  | .pair b => links L b && decide (b.v = v ∧ b.i.val < b.j.val)
  | .apart b i x k => win L b && linkAt L x i v &&
      decide (4 ≤ k ∧ k < 13 ∧ i.val = (b.i.val+k)%13)

theorem veto_ok (a : Good g z s u θ) (r : fixes σ) (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {v : Site} (o : d (0,0) (z (σ v)) ≤ s) {t : RejectOrigin} (h : veto L v t) : False := by
  cases t with
  | pair b =>
    simp only [veto,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨_,j,e,f⟩ := linked a r ok h.1
    rw [h.2.1] at e f
    exact originUnique13 a.hit a.small a.arcs a.lap o h.2.2 j e f
  | apart b i x k =>
    simp only [veto,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨t,m⟩,lo,up,e⟩ := h
    obtain ⟨i',q⟩ := win_ok a r ok t
    have v' := edge_at ok m
    rw [owner a r (show i.val < 13 by omega),e] at v'
    exact originWindow a.hit a.small a.arcs a.lap i' lo up q o v'

def allVeto (L : Faces) (ts : List RejectOrigin) :=
  (List.finRange 22).all fun v => decide (v.val < 13) ||
    ((ts[v.val-13]?).any (veto L v))
theorem allVeto_ok (a : Good g z s u θ) {ts : List RejectOrigin} (h : allVeto L ts) :
    ¬ embeds g rim L.toFinset := by
  rintro ⟨σ,r,ok⟩
  obtain ⟨x,c⟩ := a.origin
  obtain ⟨v,rfl⟩ := σ.surjective x
  have q := List.all_eq_true.mp h v (by simp)
  by_cases p : v.val < 13
  · rw [owner a r p] at c
    obtain ⟨ord,hit⟩ := a.arcs v.val p
    have k := diameter_sq (hit _ ⟨le_rfl,ord⟩) c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at k
    unfold sq at t
    have l := a.small
    unfold cutoff at l
    linarith
  simp only [decide_eq_false p,Bool.false_or] at q
  cases e : ts[v.val-13]? with
  | none => simp [e] at q
  | some t => exact veto_ok a r ok c (t:=t) (by simpa [e] using q)

end DiskCover.TwentyTwo.Tree13
