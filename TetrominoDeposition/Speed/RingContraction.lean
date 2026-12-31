/-
Le Chen. One launch on the line moves the difference of two profiles at its site between the
old differences there and at the two neighbours, so the two adjacent absolute bond differences
cannot increase. Book, Chapter 14. (M3).
-/
module

public import TetrominoDeposition.Cell.GeneratorTarget

@[expose] public section
noncomputable section

open Function

namespace TetrominoDeposition.Speed

open Graphical Cell

/-- A point between the extremes of a, x₀, b is no farther, in total, from
a and b than x₀ is. -/
lemma between_two_bonds {a x₀ b x : ℝ} (hl : min a (min x₀ b) ≤ x)
    (hu : x ≤ max a (max x₀ b)) : |x - a| + |b - x| ≤ |x₀ - a| + |b - x₀| := by
  rcases le_total a b with hab | hab <;>
  rcases le_total x a with hxa | hxa <;> rcases le_total x b with hxb | hxb <;>
  rcases le_total x₀ a with h0a | h0a <;> rcases le_total x₀ b with h0b | h0b <;>
  rcases le_total x x₀ with hx0 | hx0 <;>
  simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] at * <;>
  first
  | linarith
  | (simp only [min_le_iff, le_max_iff] at hl hu; rcases hl with hl | hl | hl <;>
      rcases hu with hu | hu | hu <;> linarith)

/-- The same between-ness gives a one-sided bound on either bond. -/
lemma between_one_bond {a x₀ b x : ℝ} (hl : min a (min x₀ b) ≤ x)
    (hu : x ≤ max a (max x₀ b)) : |x - a| ≤ |x₀ - a| + |b - x₀| := by
  have h := between_two_bonds hl hu
  have := abs_nonneg (b - x)
  linarith

/-- The difference after one launch at the zero slope. Away from the site it
is unchanged; at the site it lies between the three old differences. -/
lemma launch_diff (f g : Profile ℝ) (p : Tag) :
    (∀ j, j ≠ p.1 → siteLaunch 0 p f j - siteLaunch 0 p g j = f j - g j) ∧
    min (f (p.1-1) - g (p.1-1)) (min (f p.1 - g p.1) (f (p.1+1) - g (p.1+1))) ≤
      siteLaunch 0 p f p.1 - siteLaunch 0 p g p.1 ∧
    siteLaunch 0 p f p.1 - siteLaunch 0 p g p.1 ≤
      max (f (p.1-1) - g (p.1-1)) (max (f p.1 - g p.1) (f (p.1+1) - g (p.1+1))) := by
  rcases p with ⟨i, e⟩
  refine ⟨fun j hj => by simp [siteLaunch, Function.update_of_ne hj], ?_⟩
  simp only [siteLaunch, Function.update_self, add_zero, sub_zero]
  cases e
  · simp only [Bool.false_eq_true, ite_false]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  · simp only [ite_true]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- The two bonds next to the site of a launch: their absolute differences
cannot increase in total. -/
lemma launch_two_bonds (f g : Profile ℝ) (p : Tag) :
    let D := fun j => f j - g j
    let D' := fun j => siteLaunch 0 p f j - siteLaunch 0 p g j
    |D' p.1 - D' (p.1-1)| + |D' (p.1+1) - D' p.1| ≤
      |D p.1 - D (p.1-1)| + |D (p.1+1) - D p.1| := by
  intro D D'
  obtain ⟨hs, hl, hu⟩ := launch_diff f g p
  have hm : D' (p.1-1) = D (p.1-1) := hs _ (by omega)
  have hp : D' (p.1+1) = D (p.1+1) := hs _ (by omega)
  rw [hm, hp]
  exact between_two_bonds hl hu

/-- One bond next to the site of a launch, on either side. -/
lemma launch_left_bond (f g : Profile ℝ) (p : Tag) :
    let D := fun j => f j - g j
    let D' := fun j => siteLaunch 0 p f j - siteLaunch 0 p g j
    |D' p.1 - D' (p.1-1)| ≤ |D p.1 - D (p.1-1)| + |D (p.1+1) - D p.1| := by
  intro D D'
  have h := launch_two_bonds f g p
  have := abs_nonneg (D' (p.1+1) - D' p.1)
  simp only at h ⊢
  linarith

lemma launch_right_bond (f g : Profile ℝ) (p : Tag) :
    let D := fun j => f j - g j
    let D' := fun j => siteLaunch 0 p f j - siteLaunch 0 p g j
    |D' (p.1+1) - D' p.1| ≤ |D p.1 - D (p.1-1)| + |D (p.1+1) - D p.1| := by
  intro D D'
  have h := launch_two_bonds f g p
  have := abs_nonneg (D' p.1 - D' (p.1-1))
  simp only at h ⊢
  linarith

end TetrominoDeposition.Speed
