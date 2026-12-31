/-
Le Chen. Logarithmic lower bound at counts of at least the square of the width. Book, Chapters
6 and 7.
-/
module

public import TetrominoDeposition.Ring.EquilibriumTarget
public import TetrominoDeposition.Ring.FinalAnchor
public import TetrominoDeposition.Ring.NearGain
public import TetrominoDeposition.Ring.LowerSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

lemma large_count_lower (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    {n : ℕ} (hn : L^2 ≤ n) (hL : 2048 ≤ L) :
    Real.log (1+(L:ℝ)) / 32768 ≤ ∫ ω, widthSq (height (Z ω) n) ∂P := by
  let m := (L^2+4095)/4096
  have hm : m ≤ n := by
    have hp : 0 < L^2 := pow_pos (NeZero.pos L) _
    dsimp [m]
    omega
  let φ := fun i => scaledTest (1/(2 * radiusBound L i)) (probe (neighborhood L i))
  have hc (i : ℕ) (_ : i < m) : CenteredTest (φ i) :=
    (show CenteredTest (probe (neighborhood L i)) from ⟨sum_probe_x _,sum_probe_a _⟩).scale _
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos L))
  refine (lower_sum hL).trans (le_trans ?_ (sum_contributions ha h hm φ hc))
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact near_contribution ha h n i (lt_of_lt_of_le hi' hm) hL hi'

theorem longCountLower.{u} : LongCountLower.{u} := by
  intro L _ μ _ ha S _ P _ Z h n hn
  rcases lt_or_ge L 2048 with hl|hl
  · have hp : 0 < L^2 := pow_pos (NeZero.pos L) _
    exact (lower_log_small ha.1 hl).trans (small_count_lower ha h n (hp.trans_le hn))
  · exact large_count_lower ha h hn hl

end TetrominoDeposition.Ring
