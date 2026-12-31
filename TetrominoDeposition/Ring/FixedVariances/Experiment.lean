/-
Le Chen. A test experiment carrying a measurable independent Poisson count. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedVariances.Target
public import TetrominoDeposition.Ring.ModelClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.FixedVariances

open Graphical Crossover

variable {L : ℕ} [NeZero L]

lemma parameter (n : ℕ) : L * ((n:ℝ) / L).toNNReal = (n : ℝ≥0) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast,
    Real.coe_toNNReal _ (by positivity),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]

lemma experiment.{u} (hL : 6 ≤ L) (α : unitInterval) (n : ℕ) :
    ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
      (Z : S → Stream L) (J : S → ℕ), IID P (letterLaw L (Cell.cellLaw α)) Z ∧
        Measurable J ∧ IndepFun J Z P ∧ HasLaw J (poissonMeasure n) P := by
  obtain ⟨_, ha, A, _, hc⟩ := modelAndClocks.{u} L (by omega)
  obtain ⟨⟨S, mS, P, pP, N, M, h⟩, use⟩ := hc (Cell.cellLaw α) (ha α)
  obtain ⟨_, _, mk, _, _, hz, hi, law⟩ := (use S P).2 N M h
  let t := ((n:ℝ) / L).toNNReal
  have hj := (law t).1
  rw [show L * t = (n : ℝ≥0) from parameter n] at hj
  exact ⟨S, mS, P, pP, _, _, hz, (measurable_pi_apply t).comp mk,
    hi.comp (measurable_pi_apply t) measurable_id, hj⟩

end TetrominoDeposition.Ring.FixedVariances
