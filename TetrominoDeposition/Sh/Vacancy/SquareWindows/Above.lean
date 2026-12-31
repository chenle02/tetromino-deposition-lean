/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyWindowsTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

/-- All the level sets down to the two corresponding floors agree.
Bottom remains separate from a genuine value, even at a negative floor. -/
def Above (l l' : ℝ) (x x' : WithBot ℝ) : Prop :=
  ∀ w : ℝ, 0 ≤ w → ((↑(l+w) : WithBot ℝ) ≤ x ↔ (↑(l'+w) : WithBot ℝ) ≤ x')

variable {l l' r : ℝ} {x y x' y' : WithBot ℝ}

lemma Above.symm (h : Above l l' x x') : Above l' l x' x :=
  fun w hw => (h w hw).symm

lemma Above.max (h : Above l l' x x') (g : Above l l' y y') :
    Above l l' (max x y) (max x' y') := by
  intro w hw
  rw [le_max_iff,le_max_iff,h w hw,g w hw]

lemma Above.exact_value (h : Above l l' x x') (e : x = ↑r) (hr : l ≤ r) :
    x' = ↑(r - l + l') := by
  subst x
  have h₀ := (h (r-l) (sub_nonneg.mpr hr)).mp (WithBot.coe_le_coe.mpr (by linarith))
  apply le_antisymm _ (by rw [add_comm] at h₀; exact h₀)
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (WithBot.bot_lt_coe _ |>.trans_le h₀))
  rw [← hu,WithBot.coe_le_coe] at h₀ ⊢
  have e' := (h (u-l') (by linarith)).mpr (by rw [← hu,WithBot.coe_le_coe]; linarith)
  rw [WithBot.coe_le_coe] at e'
  linarith

/-- A strict winner above the floor cannot acquire a tie. -/
lemma Above.lt (h : Above l l' x x') (e : x < ↑r) (hr : l ≤ r) :
    x' < ↑(r-l+l') := by
  by_contra! le
  rw [add_comm] at le
  have z := (h (r-l) (sub_nonneg.mpr hr)).mpr le
  rw [show l + (r-l) = r by ring] at z
  exact e.not_ge z

lemma Above.le (h : Above l l' x x') (e : x ≤ ↑r) (hr : l ≤ r) :
    x' ≤ ↑(r-l+l') := by
  rcases e.eq_or_lt with he|he
  · exact (h.exact_value he hr).le
  exact (h.lt he hr).le

/-- An inequality against a rival is tested at the winning level. -/
lemma Above.rival (h : Above l l' x x') (g : Above l l' y y')
    (hx : (↑l : WithBot ℝ) ≤ x) :
    (y < x ↔ y' < x') ∧ (y ≤ x ↔ y' ≤ x') := by
  obtain ⟨r,er⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hx))
  rw [← er,WithBot.coe_le_coe] at hx
  have ex := h.exact_value er.symm hx
  rw [← er,ex]
  have hr : l' ≤ r-l+l' := by linarith
  have eq : r-l+l' - l' + l = r := by ring
  exact ⟨⟨fun z => g.lt z hx,fun z => by simpa only [eq] using g.symm.lt z hr⟩,
    ⟨fun z => g.le z hx,fun z => by simpa only [eq] using g.symm.le z hr⟩⟩

end TetrominoDeposition.Sh.Vacancy.SquareWindows
