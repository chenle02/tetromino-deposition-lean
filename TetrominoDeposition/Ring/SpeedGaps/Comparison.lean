/-
Le Chen. The gain for each cut and the two speed losses. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpeedGaps.Advance
public import TetrominoDeposition.Ring.SpeedGaps.Reduction
public import TetrominoDeposition.Ring.BlockGain.Target
public import TetrominoDeposition.Ring.SplitMean.Prices
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift Returns

namespace SpeedGaps

/-- For a fixed match choose one duration before taking any number of
blocks. The arbitrary end prices in 4J include the realized price of
the suffix and the entire profile made by the prefix. -/
lemma finite_comparison.{u} (blocks : BlockGain.{u}) :
    FiniteComparison.{u} := by
  intro α hα B t₀ a b R F c hr hab hb hu hF hc δ t₁ p hδ hp C₁ p₁ C₃ p₃ h₁ hp₁ h₃ hp₃
  obtain ⟨g, L₀, hg, h₆, step⟩ := (blocks α hα).2 B t₀ a b R hr hab hb hu F c hF hc
    δ t₁ p hδ hp C₁ p₁ C₃ p₃ h₁ hp₁ h₃ hp₃
  refine ⟨L₀, g, hg, ?_⟩
  intro Ω _ P _ N M hm v hpen hlow hj₁ hj₃ L _ hL T ht he
  obtain ⟨r, hr', h⟩ := step L hL T ht he
  have hT : 0 < T := zero_lt_one.trans_le (hr.1.trans ht)
  have hr₀ : 0 ≤ (r : ℝ) := r.coe_nonneg
  let d : Time := ⟨2 * T + r, by linarith⟩
  have hw : 3 ≤ L := by omega
  have fit := SplitMean.fits hw
  refine ⟨d, show 0 < 2 * T + (r : ℝ) by linarith,
    show 2 * T + (r : ℝ) ≤ 3 * T by linarith, ?_⟩
  intro k _
  refine all_cuts hm hw fit d _ ?_ k
  intro s t htime a' b'
  have hj := (h Ω P N M hm hpen hlow hj₁ hj₃ s t htime (price b') (run a' 0)).2.2
  simpa only [score_prices a' b' _ (fit b'), SplitMean.top_peak (fit _), sliceWord] using hj

end SpeedGaps

theorem speedGaps_of.{u} (h : BlockGain.{u}) : SpeedGaps.{u} :=
  SpeedGaps.of_finite_comparison (SpeedGaps.finite_comparison h)

end TetrominoDeposition.Ring
