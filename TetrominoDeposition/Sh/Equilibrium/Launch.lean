/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). One ring moves the difference of two anchor
profiles between the old differences at the three sites it reads. Port of
Speed/RingContraction and Speed/WindowSum at move reward one. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Speed.WindowSum

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed

/-- A ring at a: the anchor becomes one more than the largest of the three heights it reads. -/
def rise (a : ℤ) (f : Profile ℝ) : Profile ℝ :=
  update f a (max (f a + 1) (max (f (a-1) + 1) (f (a+1) + 1)))

/-- Away from the site the difference is unchanged; at the site it lies between the three old
differences. -/
lemma launch_diff (f g : Profile ℝ) (p : ℤ) :
    (∀ j, j ≠ p → rise p f j - rise p g j = f j - g j) ∧
    min (f (p-1) - g (p-1)) (min (f p - g p) (f (p+1) - g (p+1))) ≤ rise p f p - rise p g p ∧
    rise p f p - rise p g p ≤ max (f (p-1) - g (p-1)) (max (f p - g p) (f (p+1) - g (p+1))) := by
  refine ⟨fun j hj => by simp [rise, update_of_ne hj], ?_⟩
  simp only [rise, update_self]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- The two bonds next to the site of a launch: their absolute differences
cannot increase in total. -/
lemma launch_two_bonds (f g : Profile ℝ) (p : ℤ) :
    let D := fun j => f j - g j
    let D' := fun j => rise p f j - rise p g j
    |D' p - D' (p-1)| + |D' (p+1) - D' p| ≤
      |D p - D (p-1)| + |D (p+1) - D p| := by
  intro D D'
  obtain ⟨hs, hl, hu⟩ := launch_diff f g p
  have hm : D' (p-1) = D (p-1) := hs _ (by omega)
  have hp : D' (p+1) = D (p+1) := hs _ (by omega)
  rw [hm, hp]
  exact between_two_bonds hl hu

/-- One bond next to the site of a launch, on either side. -/
lemma launch_left_bond (f g : Profile ℝ) (p : ℤ) :
    let D := fun j => f j - g j
    let D' := fun j => rise p f j - rise p g j
    |D' p - D' (p-1)| ≤ |D p - D (p-1)| + |D (p+1) - D p| := by
  intro D D'
  have h := launch_two_bonds f g p
  have := abs_nonneg (D' (p+1) - D' p)
  simp only at h ⊢
  linarith

lemma launch_right_bond (f g : Profile ℝ) (p : ℤ) :
    let D := fun j => f j - g j
    let D' := fun j => rise p f j - rise p g j
    |D' (p+1) - D' p| ≤ |D p - D (p-1)| + |D (p+1) - D p| := by
  intro D D'
  have h := launch_two_bonds f g p
  have := abs_nonneg (D' p - D' (p-1))
  simp only at h ⊢
  linarith

lemma bondDiff_launch_away (f g : Profile ℝ) (p : ℤ) {i : ℤ} (h1 : i ≠ p - 1)
    (h2 : i ≠ p) : bondDiff (rise p f) (rise p g) i = bondDiff f g i := by
  obtain ⟨hs, -, -⟩ := launch_diff f g p
  unfold bondDiff
  rw [hs i h2, hs (i+1) (by omega)]

/-- One launch at a site of the window. -/
lemma window_launch (f g : Profile ℝ) (p : ℤ) (L : ℕ) :
    windowSum L (rise p f) (rise p g) ≤ windowSum L f g +
      (if p = -(L:ℤ) then bondDiff f g (-(L:ℤ)-1) else 0) +
      (if p = (L:ℤ) then bondDiff f g L else 0) := by
  set I := Finset.Ico (-(L:ℤ)) L
  let φ := fun i => bondDiff (rise p f) (rise p g) i - bondDiff f g i
  let ψ := fun i => if i ∈ I then φ i else 0
  have hsum : windowSum L (rise p f) (rise p g) - windowSum L f g =
      ψ (p-1) + ψ p := by
    unfold windowSum
    rw [← Finset.sum_sub_distrib]
    have hc : ∑ i ∈ I, φ i = ∑ i ∈ I, ψ i :=
      Finset.sum_congr rfl fun i hi => by simp [ψ, hi]
    change ∑ i ∈ I, φ i = _
    rw [hc]
    refine Finset.sum_eq_add (p-1) p (by omega) ?_ ?_ ?_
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
  split_ifs at hsum ⊢ <;> first | omega | (subst_vars; linarith)

end TetrominoDeposition.Sh.Equilibrium
