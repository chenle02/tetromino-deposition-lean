/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.VelocityTarget
public import TetrominoDeposition.Cell.WeightedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

variable [IsProbabilityMeasure μ]

lemma multiple_mean (h : Inputs μ P N B) (side : EndFixed) (u : ℝ)
    (t : Time) (m : ℕ) (z : ℤ) :
    (m:ℝ) * (∫ ω, scoreFromZero N B side u 0 t ω ∂P) ≤
      ∫ ω, scoreFromZero N B side u z (m*t) ω ∂P := by
  let F := batch side u t m z ∘ sampleScores N B
  have hi := fromZero_int h side u 0 t
  have he (i : Fin m) : IdentDistrib (samples F i) (scoreFromZero N B side u 0 t) P P :=
    sample_law hi.aemeasurable (block_law h side u t m z) i
  have hg i := (he i).integrable_iff.mpr hi
  have hl : ∀ᵐ ω ∂P, ∑ i, samples F i ω ≤ scoreFromZero N B side u z (m*t) ω :=
    (search_event h.1).mono fun ω hw => gain_sum hw.1 hw.2 (B ω) t side u m z
  have hx := integral_mono_ae (integrable_finsetSum _ (fun i _ => hg i))
    (fromZero_int h side u z (m*t)) hl
  rw [integral_finsetSum _ (fun i _ => hg i)] at hx
  simpa only [fun i => (he i).integral_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] using hx

end TetrominoDeposition.Cell
