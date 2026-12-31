/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ScoreCentered
public import TetrominoDeposition.Cell.ReflectInputs
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

lemma reversed_scores (h : MarkedClocks α P N B) (T : Time) (u : ℝ) (y : ℤ) :
    let F := fun ω => reflectCounts (shift y (N ω))
    let D := fun ω => reflectBits (B ω ∘ bitShift y)
    ∀ᵐ ω ∂P, ∀ z : ℤ,
      scoreFromZero F (marks ∘ D) .output (-u) z T ω =
        scoreFromZero N (marks ∘ B) .output u (-z+y) T ω := by
  intro F D
  filter_upwards [search_event h.1,search_event (shifted_inputs h y).1] with ω hx hy
  intro z
  have he := scores_shift hx.1 hx.2 (marks (B ω)) y
  rw [scores_eq hy.1 hy.2] at he
  change lineScore (reflectCounts (shift y (N ω)))
      (marks (reflectBits (B ω ∘ bitShift y))) z (initialWindow T) .output (-u) = _
  rw [(cell_reflection _ _ _).2,neg_neg]
  exact congrArg (fun f : ScoreField => (f (-z) (initialWindow T) .output u).1) he

lemma reverse_spread (h : MarkedClocks α P N B) (T : Time) (u : ℝ) (n : ℕ) :
    let F := fun ω => reflectCounts (shift n (N ω))
    let D := fun ω => reflectBits (B ω ∘ bitShift n)
    scoreMAD P F D T (-u) = scoreMAD P N B T u ∧
      siteSpread P F D T (-u) n = siteSpread P N B T u n := by
  intro F D
  have he := reversed_scores h T u n
  dsimp only at he
  have hz : scoreFromZero F (marks ∘ D) .output (-u) 0 T =ᵐ[P]
      scoreFromZero N (marks ∘ B) .output u n T := by
    filter_upwards [he] with ω hw using by simpa only [neg_zero,zero_add] using hw 0
  constructor
  · unfold scoreMAD
    dsimp only
    rw [integral_congr_ae hz,(same_score (cell_inputs h) .output u T n).integral_eq]
    refine Eq.trans ?_ (centered_site h T u n)
    exact integral_congr_ae (hz.mono fun _ e => by simp only [e])
  · refine integral_congr_ae ?_
    filter_upwards [he,hz] with ω hw h0
    have hn : scoreFromZero F (marks ∘ D) .output (-u) n T ω =
        scoreFromZero N (marks ∘ B) .output u 0 T ω := by
      simpa only [neg_add_cancel] using hw n
    simp only [diffScore,h0,hn,abs_sub_comm]

end Competition

end TetrominoDeposition.Cell
