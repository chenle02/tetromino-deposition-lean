/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.CentreDuration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

/-- A single parameter for both tails, including the cases r=0 and t=0. -/
lemma tail_parameter (hd : 1 ≤ D) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1/(2*D) ∧
      -β*r + D^2*β^2*t ≤ -(min (r^2/(1+t)) r)/(4*D^2) := by
  have hp : 0 < D := by linarith
  let x := min (r/(1+t)) 1
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x*(1+t) ≤ r :=
    (le_div_iff₀ (by positivity : 0 < 1+t)).mp (min_le_left _ _)
  have hx' : x ≤ 1 := min_le_right _ _
  let β := x/(2*D^2)
  have hb : 0 ≤ β := by unfold β; positivity
  have hi : β ≤ 1/(2*D) := by
    unfold β
    gcongr
    nlinarith
  refine ⟨β,hb,hi,?_⟩
  have h₁ : -β*r/2 = -(min (r^2/(1+t)) r)/(4*D^2) := by
    have h₂ : x*r = min (r^2/(1+t)) r := by
      unfold x
      rw [min_mul_of_nonneg _ _ hr,one_mul,div_mul_eq_mul_div,sq]
    rw [← h₂]
    unfold β
    ring
  have h₃ : 2*D^2*β*t ≤ r := by
    rw [show 2*D^2*β = x from mul_div_cancel₀ x (by positivity)]
    linarith
  rw [← h₁]
  linarith [mul_le_mul_of_nonneg_left h₃ hb]

end TetrominoDeposition.Cell
