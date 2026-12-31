/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.AnchorScore
public import TetrominoDeposition.Cell.ClockMean
public import TetrominoDeposition.Cell.ScoreClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T : Time}

lemma fromZero_int (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) (t : Time) :
    Integrable (scoreFromZero N B side u z t) P :=
  (lineScore_mean h z (initialWindow t) side u).1

lemma mean_ge_time (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) (t : Time) :
    (t : ℝ) ≤ ∫ ω, scoreFromZero N B side u z t ω ∂P := by
  have e : ∀ᵐ ω ∂P, (N ω z t : ℝ) ≤ scoreFromZero N B side u z t ω :=
    (search_event h.1).mono fun ω hw => anchor_score hw.1 hw.2 (B ω) side z t u
  have hi := fromZero_int h side u z t
  have m : Measurable (fun ω => N ω z t) := h.1.1.eval.eval
  have hi' : Integrable (fun ω => (N ω z t : ℝ)) P := by
    refine hi.mono' ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp m).aestronglyMeasurable ?_
    exact e.mono fun _ he => by rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [← total_mean h.1 z t]
  exact integral_mono_ae hi' hi e

lemma mean_le_time (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) (t : Time) :
    (∫ ω, scoreFromZero N B side u z t ω ∂P) ≤ 96 * Real.exp 1 * (1 + |u|) * (t : ℝ) := by
  have e := (lineScore_mean h z (initialWindow t) side u).2.2
  simp only [initialWindow,NNReal.coe_zero,sub_zero] at e
  exact e

def expectedRatio (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u : ℝ) (m : ℕ) : ℝ :=
  (∫ ω, scoreFromZero N B side u 0 ((m+1 : ℕ) : Time) ω ∂P) / ((m+1 : ℕ) : ℝ)

lemma expected_bound (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (m : ℕ) :
    1 ≤ expectedRatio P N B side u m ∧
      expectedRatio P N B side u m ≤ 96 * Real.exp 1 * (1 + |u|) := by
  have hm : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  rw [expectedRatio,le_div_iff₀ hm,div_le_iff₀ hm,one_mul]
  simpa only [NNReal.coe_natCast] using And.intro (mean_ge_time h side u 0 (m+1 : ℕ))
    (mean_le_time h side u 0 (m+1 : ℕ))

end TetrominoDeposition.Cell
