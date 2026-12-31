/-
Le Chen. A centred input on events read after the cut. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PinnedInputRead
public import TetrominoDeposition.Ages.PinnedInputMean

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a H u z : ℝ}

lemma pin_input (h : LineInput.{v}) (hk : X.KernelInput) (hg : X.GradientInput a H)
    (hu : |u| ≤ a) (hz : 0 ≤ z) (x : ℤ) {E : Set Ω} (he : X.Reads (X.future z) E) :
    Integrable (X.pinScore u z x) X.law ∧
    (∫ ω in E, X.pinScore u z x ω ∂X.law) = 0 ∧
    (∫ ω in E, |X.pinScore u z x ω| ∂X.law) ≤ H * |(x:ℝ)| * X.law.real E := by
  have hi := X.score_integrable h 0 z u
  have hr := pin_reader h hk hz u x
  refine ⟨(hi x).sub (hi 0),?_,?_⟩
  · rw [past_setIntegral h he hr]
    unfold pinScore
    rw [integral_sub (hi x) (hi 0), (X.score_law h 0 z u x).integral_eq, sub_self, mul_zero]
  · obtain ⟨f,hf,hf'⟩ := hr
    have ha := past_setIntegral (F := fun ω => |X.pinScore u z x ω|) h he
      ⟨fun i => |f i|,continuous_abs.measurable.comp hf,hf'.fun_comp abs⟩
    rw [ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (pin_abs h hg hu hz x) measureReal_nonneg

end TetrominoDeposition.Ages.Diagram
