/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.GreedyLaw
public import TetrominoDeposition.Cell.ProductTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T : Time}

lemma multiple_tail (h : Inputs μ P N B) {a : ℝ}
    (ha : a < lineSpeed P N B side u) :
    ∃ T : Time, 0 < T ∧ ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) (z : ℤ),
      P.real {ω | scoreFromZero N B side u z (m*T) ω ≤ (m : ℝ)*(a*T)} ≤
        Real.exp (-d*m) := by
  obtain ⟨T,hT,hw⟩ := speed_witness ha
  obtain ⟨d,hd,he⟩ := product_lower (fromZero_int h side u 0 T).aemeasurable
    (score_exp_int h side u 0 T) hw
  refine ⟨T,hT,d,hd,?_⟩
  intro m z
  refine le_trans (real_event_le ?_) (he m _ (block_law h side u T m z))
  filter_upwards [search_event h.1] with ω hω
  exact fun hv => (gain_sum hω.1 hω.2 (B ω) T side u m z).trans hv

omit [IsProbabilityMeasure μ] in
lemma fromZero_mono (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) :
    ∀ᵐ ω ∂P, Monotone (fun t => scoreFromZero N B side u z t ω) :=
  (search_event h.1).mono fun ω hw => score_time_mono hw.1 hw.2 (B ω) side z u

end TetrominoDeposition.Cell
