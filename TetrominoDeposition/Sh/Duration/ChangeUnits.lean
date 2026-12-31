/-
Le Chen. T:sh-order. Change of units for V3 of P:sh-variance. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorDurationsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Duration

open Graphical MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
  {g : ℝ → ℝ}

def physical (g : ℝ → ℝ) (x : ℝ) : ℝ := 2 * g (x / 2)

lemma speed_units (h : anchorSpeed P N = g) :
    Cell.velocity P N (fun _ _ => (10, false)) = physical g := by
  subst g
  funext x
  rw [physical, anchorSpeed, mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma increment (g : ℝ → ℝ) (x : ℝ) :
    physical g x - physical g 0 = 2 * (g (x / 2) - g 0) := by
  rw [physical, physical, zero_div, mul_sub]

lemma increment_twice (g : ℝ → ℝ) (x : ℝ) :
    physical g (2 * x) - physical g 0 = 2 * (g x - g 0) := by
  rw [increment, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma upper_units : QuadraticUpper g ↔ QuadraticUpper (physical g) := by
  constructor
  · rintro ⟨C,δ,hC,hδ,h⟩
    refine ⟨C/2, 2*δ, by positivity, by positivity, fun x hx => ?_⟩
    have hy : |x/2| ≤ δ := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    rw [increment]
    linarith only [h _ hy]
  · rintro ⟨C,δ,hC,hδ,h⟩
    refine ⟨2*C, δ/2, by positivity, by positivity, fun x hx => ?_⟩
    have hy : |2*x| ≤ δ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    have he := h _ hy
    rw [increment_twice] at he
    linarith only [he]

lemma lower_units : QuadraticLower g ↔ QuadraticLower (physical g) := by
  constructor
  · rintro ⟨c,δ,hc,hδ,h⟩
    refine ⟨c/2, 2*δ, by positivity, by positivity, fun x hx => ?_⟩
    have hy : |x/2| ≤ δ := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    rw [increment]
    linarith only [h _ hy]
  · rintro ⟨c,δ,hc,hδ,h⟩
    refine ⟨2*c, δ/2, by positivity, by positivity, fun x hx => ?_⟩
    have hy : |2*x| ≤ δ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    have he := h _ hy
    rw [increment_twice] at he
    linarith only [he]

end TetrominoDeposition.Sh.Duration
