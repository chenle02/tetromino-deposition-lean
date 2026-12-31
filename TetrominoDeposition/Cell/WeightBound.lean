/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.PriceParts
public import TetrominoDeposition.Cell.PeakScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

def aboveBlock (N : Ω → Counts) (B : Ω → Marks) (side : EndFixed)
    (u v : ℝ) (b T : ℕ) : Set Ω :=
  {ω | v*T < blockScore N B side u b T ω}

omit [MeasurableSpace Ω] in
lemma above_subset (hb : 0 < ⌊δ*T⌋₊) :
    aboveBlock N B side u v ⌊δ*T⌋₊ T ⊆ highWindow N B side u v δ T := by
  intro ω hw
  obtain ⟨j,hj,he⟩ := sitePeak_eq hb fun j => scoreFromZero N B side u j T ω
  exact ⟨j,hj,he ▸ (show v*T < sitePeak _ _ from hw)⟩

lemma block_majorant (h : Inputs μ P N B) (side : EndFixed) (v : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (ht : 8*(1+θ*(1+|u|)) ≤ (T : ℝ))
    (hb : 0 < b) (hw : δ*T/2 ≤ (b : ℝ)) :
    ∀ᵐ ω ∂P, 0 ≤ blockWeight N B side u θ b T ω ∧
      blockWeight N B side u θ b T ω ≤ baseCost δ θ v +
        (aboveBlock N B side u v b T).indicator (fun _ => highCost δ θ u) ω +
        deepCost δ T (peakDepth (N ω) side b T) := by
  have ht' : 0 < T := by exact_mod_cast (show (0 : ℝ) < T from lt_of_lt_of_le (by positivity) ht)
  filter_upwards [search_event h.1] with ω hw'
  constructor
  · unfold blockWeight
    dsimp only
    positivity
  · unfold blockWeight
    dsimp only
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (radius_price hδ ht' hw _ _) (Real.exp_pos _).le).trans
      (price_parts hδ hθ ht (blockScore N B side u b T) ω
        (peak_score_bound hw'.1 hw'.2 B side u hb T))

end TetrominoDeposition.Cell
