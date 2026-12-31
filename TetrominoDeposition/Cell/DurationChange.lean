/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.CompareWindows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma gainBound_ge (α : unitInterval) (hU : 0 ≤ U) : 1 ≤ gainBound α U := by
  have ha := α.property.1
  unfold gainBound bondCost
  exact le_add_of_nonneg_right (by positivity)

lemma rescale_pos (hD : 1 ≤ D) (hθ : |θ| ≤ 1/(2*D)) :
    |θ| * D ≤ 1/2 ∧ 0 < 1 + D*θ := by
  have hp : 0 < D := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hθ
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left (neg_le_abs θ) hp.le]

lemma launch_exp_gain {g x : ℝ} (hg : 0 ≤ g) (hd : g ≤ D)
    (hθ : |θ| * D ≤ 1/2) :
    Real.exp (θ * (x+g)) - Real.exp (θ * x) ≤
      Real.exp (θ * x) * (θ * (g * (1 + D*θ))) := by
  have hb : |θ*g| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans (by linarith)
  have hr := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hb)
  rw [mul_add,Real.exp_add,← mul_sub_one]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ θ^2*g by positivity)]

def readError (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (u θ a : ℝ)
    (F : Profile ℝ → ℝ) (t : ℝ) :=
  readMean P N B u (expRead θ F) t - Real.exp (θ * readMean P N B u F (a*t))

def readLevel (θ : ℝ) (F : Profile ℝ → ℝ) := |θ| * |F 0|

end TetrominoDeposition.Cell
