/-
Le Chen. Clause (c) of `StationaryGradients`: `AverageTight`. The level K is chosen from (α,
u, J, ε) alone by the Markov bound (`exceed_le`); the integrand is measurable in the age
(`tight_measurable`) and at most ε, so its average over [0, T] is at most ε. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.AverageMeasurable
public import TetrominoDeposition.Speed.AverageMarkov

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

theorem averageTight.{v} : AverageTight.{v} := by
  intro α hα u J ε hε
  have hB := gradBound_nonneg hα u
  set K := J.card * gradBound α u / ε + 1 with hKdef
  have hK : 0 < K := by positivity
  refine ⟨K, fun Ω _ X hX T hT => ?_⟩
  set f := fun t : ℝ => (X.law {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|}).toReal with hf
  have hbd : ∀ t ∈ Icc (0:ℝ) T, ‖f t‖ ≤ ε := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    refine (exceed_le X u J hK ht.1).trans ?_
    rw [hX, div_le_iff₀ hK, hKdef, mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    linarith
  have hfin : volume (Icc (0:ℝ) T) < ⊤ := measure_Icc_lt_top
  have hint : IntegrableOn f (Icc 0 T) :=
    Measure.integrableOn_of_bounded hfin.ne
      (tight_measurable X u K J).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hbd))
  refine ⟨hint, ?_⟩
  have h := norm_setIntegral_le_of_norm_le_const hfin hbd
  rw [Real.volume_real_Icc_of_le hT.le, sub_zero] at h
  rw [div_le_iff₀ hT]
  exact (le_abs_self _).trans h

end TetrominoDeposition.Speed
