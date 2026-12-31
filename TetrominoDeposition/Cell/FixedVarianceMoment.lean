/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceDecay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma second {X : Ω → ℝ} (hm : AEMeasurable X P)
    {A a B : ℝ} (hA : 0 < A) (ha : 0 < a) (hB : 0 < B)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*B < |X ω|} ≤ A * Real.exp (-(a*z))) :
    Integrable (fun ω => X ω ^ 2) P ∧
    (∫ ω, X ω ^ 2 ∂P) ≤ 2 * weight A a * B^2 := by
  refine Chord.layer_moment (hm.pow_const (2:ℕ)) (fun _ => sq_nonneg _)
    (by simpa using weight_one A a) (by positivity) ?_
  intro t ht'
  have hp : 0 < t := (sq_nonneg _).trans_lt ht'
  have hz : 1 ≤ Real.sqrt t / B := by
    rw [le_div_iff₀ hB, one_mul]
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg t]
  refine le_trans (measureReal_mono ?_) ((ht _ hz).trans (decay hA ha hB ht'))
  intro ω hw
  change t < X ω ^ 2 at hw
  change Real.sqrt t / B * B < |X ω|
  rw [div_mul_cancel₀ _ hB.ne']
  nlinarith [Real.sq_sqrt hp.le, sq_abs (X ω), abs_nonneg (X ω)]

lemma lift_second {X : Ω → ℝ} {m : ℝ} (hm : AEMeasurable X P)
    (hi : Integrable (fun ω => (X ω - m)^2) P) : MemLp X 2 P := by
  have h : MemLp (fun ω => X ω - m) 2 P :=
    (memLp_two_iff_integrable_sq (hm.sub aemeasurable_const).aestronglyMeasurable).mpr hi
  simpa only [Pi.add_def, sub_add_cancel] using h.add (memLp_const m)

end FixedVariance

end TetrominoDeposition.Cell
