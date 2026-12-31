/-
Le Chen. Average the common suffix inequality over the two independent words. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.SuffixCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {α : unitInterval} {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Stream L}

lemma increment_next (h : IID P (letterLaw L (Cell.cellLaw α)) Z) (j : ℕ) :
    increment L (Cell.cellLaw α) j =
      avg L (Cell.cellLaw α) j (fun w => nextGain α (run w 0)) := by
  rw [increment,avg_add h j 1]
  simp_rw [avg_one h,run_snoc]
  unfold avg
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  unfold nextGain gainAt
  dsimp only
  rw [integral_sub Integrable.of_finite (integrable_const _),
    integral_const,probReal_univ,one_smul]

lemma mean_ages (hL : 3 ≤ L) (h : IID P (letterLaw L (Cell.cellLaw α)) Z) (j k : ℕ) :
    increment L (Cell.cellLaw α) j ≤
      1 + 4 * increment L (Cell.cellLaw α) (k+j) + 4 * increment L (Cell.cellLaw α) k := by
  let F := fun w : List (Letter L) => nextGain α (run w 0)
  let Q := Cell.cellLaw α
  have inner (u : List (Letter L)) :
      avg L Q j F ≤ 1 + 4 * avg L Q j (fun v => F (u++v)) + 4 * F u := by
    have hc : (∫ _x, (1:ℝ) ∂wordLaw L Q j) = 1 := by rw [integral_const,probReal_univ,one_smul]
    have he : (∫ _x, 4 * F u ∂wordLaw L Q j) = 4 * F u := by
      rw [integral_const,probReal_univ,one_smul]
    unfold avg
    rw [← hc,← integral_const_mul,← he,← integral_add Integrable.of_finite Integrable.of_finite,
      ← integral_add Integrable.of_finite Integrable.of_finite]
    apply integral_mono_ae Integrable.of_finite Integrable.of_finite
    filter_upwards [cell_words h j] with v hv using suffix_gain hL α u (List.ofFn v) hv
  simp_rw [increment_next h]
  rw [avg_add h k j]
  change avg L Q j F ≤ 1 + 4 * avg L Q k (fun u => avg L Q j (fun v => F (u++v))) +
    4 * avg L Q k F
  have z := integral_mono (μ := wordLaw L Q k)
    (integrable_const (avg L Q j F)) Integrable.of_finite
    (fun u => inner (List.ofFn u))
  rw [integral_const,probReal_univ,one_smul,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul] at z
  exact z

end TetrominoDeposition.Ring
