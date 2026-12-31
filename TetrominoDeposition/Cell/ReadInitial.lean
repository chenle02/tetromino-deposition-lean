/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.DurationChange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma read_initial (h : MarkedClocks α P N B) (u : ℝ) (F : Profile ℝ → ℝ) :
    readMean P N B u F 0 = F 0 := by
  have h₀ : ∀ᵐ ω ∂P, scoreProfile N B u 0 ω = 0 := by
    filter_upwards [search_event h.1] with ω hw
    funext z
    simp only [scoreProfile,Real.toNNReal_zero,scoreFromZero,← affine_height hw.1,
      flow_init reads_real hw.1.1 _ _ le_rfl,sub_self,Pi.zero_apply]
  unfold readMean
  calc
    _ = ∫ _ω, F 0 ∂P := integral_congr_ae (h₀.mono fun _ he => congrArg F he)
    _ = _ := by simp

lemma error_initial (h : MarkedClocks α P N B) (u θ a : ℝ) (F : Profile ℝ → ℝ) :
    readError P N B u θ a F 0 ≤ 0 := by
  rw [readError,mul_zero,read_initial h,read_initial h,expRead,sub_self]

lemma read_level_step (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hf : LocalRead A F) (hu : |u| ≤ U)
    (hθ : |θ| * gainBound α U ≤ 1/2) (p : Tag) :
    readLevel θ (F ∘ siteLaunch u p) ≤ readLevel θ F + 1 := by
  obtain ⟨h₀,h₁⟩ := mean_gain hf h ha u p 0
  rw [read_initial h,read_initial h] at h₀ h₁
  have h₂ : |(F ∘ siteLaunch u p) 0| ≤ |F 0| + gainBound α U := by
    rw [abs_le]
    unfold gainBound
    constructor <;> linarith [neg_le_abs (F 0),le_abs_self (F 0)]
  unfold readLevel
  refine (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans ?_
  linarith

end TetrominoDeposition.Cell
