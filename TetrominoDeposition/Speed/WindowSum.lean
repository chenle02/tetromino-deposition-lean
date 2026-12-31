/-
Le Chen. Window sums of absolute bond differences of two profiles, and the effect of one
launch inside the window: no increase from the interior, at most one outside bond at either
end. Book, Chapter 14. (M4b).
-/
module

public import TetrominoDeposition.Speed.RingContraction

@[expose] public section
noncomputable section

open Function

namespace TetrominoDeposition.Speed

open Graphical Cell

/-- Absolute difference of the two gradients at bond i. -/
def bondDiff (f g : Profile ℝ) (i : ℤ) : ℝ :=
  |(f (i+1) - g (i+1)) - (f i - g i)|

/-- The bonds i with -L ≤ i < L, i.e. inside the sites [-L, L]. -/
def windowSum (L : ℕ) (f g : Profile ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico (-(L:ℤ)) L, bondDiff f g i

lemma bondDiff_nonneg (f g : Profile ℝ) (i : ℤ) : 0 ≤ bondDiff f g i := abs_nonneg _

lemma bondDiff_launch_away (f g : Profile ℝ) (p : Tag) {i : ℤ} (h1 : i ≠ p.1 - 1)
    (h2 : i ≠ p.1) : bondDiff (siteLaunch 0 p f) (siteLaunch 0 p g) i = bondDiff f g i := by
  obtain ⟨hs, -, -⟩ := launch_diff f g p
  unfold bondDiff
  rw [hs i h2, hs (i+1) (by omega)]

/-- One launch at a site of the window. -/
lemma window_launch (f g : Profile ℝ) (p : Tag) (L : ℕ) :
    windowSum L (siteLaunch 0 p f) (siteLaunch 0 p g) ≤ windowSum L f g +
      (if p.1 = -(L:ℤ) then bondDiff f g (-(L:ℤ)-1) else 0) +
      (if p.1 = (L:ℤ) then bondDiff f g L else 0) := by
  set I := Finset.Ico (-(L:ℤ)) L
  let φ := fun i => bondDiff (siteLaunch 0 p f) (siteLaunch 0 p g) i - bondDiff f g i
  let ψ := fun i => if i ∈ I then φ i else 0
  have hsum : windowSum L (siteLaunch 0 p f) (siteLaunch 0 p g) - windowSum L f g =
      ψ (p.1-1) + ψ p.1 := by
    unfold windowSum
    rw [← Finset.sum_sub_distrib]
    have hc : ∑ i ∈ I, φ i = ∑ i ∈ I, ψ i :=
      Finset.sum_congr rfl fun i hi => by simp [ψ, hi]
    change ∑ i ∈ I, φ i = _
    rw [hc]
    refine Finset.sum_eq_add (p.1-1) p.1 (by omega) ?_ ?_ ?_
    · intro c hc ⟨h1, h2⟩
      simp only [ψ, hc, ite_true, φ]
      rw [bondDiff_launch_away f g p h1 h2, sub_self]
    · intro h; simp [ψ, h]
    · intro h; simp [ψ, h]
  have two := launch_two_bonds f g p
  have lft := launch_left_bond f g p
  have rgt := launch_right_bond f g p
  have hb0 := bondDiff_nonneg f g (-(L:ℤ)-1)
  have hb1 := bondDiff_nonneg f g L
  simp only [ψ, φ, I, Finset.mem_Ico, bondDiff, sub_add_cancel] at two lft rgt hb0 hb1 hsum ⊢
  rcases p with ⟨a, e⟩
  simp only at two lft rgt hsum ⊢
  split_ifs at hsum ⊢ <;> first | omega | (subst_vars; linarith)

end TetrominoDeposition.Speed
