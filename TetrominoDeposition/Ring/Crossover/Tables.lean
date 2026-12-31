/-
Le Chen. From estimates on one marked line to both ring experiments. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CommonLimits.Closure
public import TetrominoDeposition.Ring.ConditionalMatch.Closure
public import TetrominoDeposition.Ring.CountError.Proof
public import TetrominoDeposition.Ring.CountRange.Target
public import TetrominoDeposition.Ring.FixedTable.Target
public import TetrominoDeposition.Ring.LawTransfer.Proof
public import TetrominoDeposition.Ring.LinePowers.Closure
public import TetrominoDeposition.Ring.MatchingRates.Closure
public import TetrominoDeposition.Ring.PoissonEstimates.Closure
public import TetrominoDeposition.Ring.ScaleAssembly.Closure
public import TetrominoDeposition.Ring.SpeedGaps.Comparison
public import TetrominoDeposition.Ring.TableProjection.Proof
public import TetrominoDeposition.Ring.VelocityTransfer.Proof

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring.Crossover

open Graphical

universe u

/-- The prefix and the table come from the same marked word. Transfer
the full table before forgetting its two fourth-moment estimates. -/
theorem scale_tables (blocks : BlockGain.{u}) (table : FixedTable.{u})
    {α : unitInterval} (ha : 0 < (α : ℝ)) {B : ℝ → ℝ}
    {t₀ a b R F c : ℝ} (hr : Box.firstRatios B t₀ a R) (hab : a < b) (hb : b < 1/2)
    (hu : ∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b)
    (hF : 0 < F) (hc : 0 < c) {δ t₁ : ℝ} {q : ℝ → ℝ}
    (hδ : 0 < δ) (hq : ∀ D, 1 ≤ D → 0 < q D)
    {C₁ p₁ C₃ p₃ : ℝ} (h₁ : 0 < C₁) (hp₁ : 0 < p₁) (h₃ : 0 < C₃) (hp₃ : 0 < p₃)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks α P N M)
    (line : LineVarianceInput.{u} α B LinePower) :
    let v := Cell.velocity P N (Cell.marks ∘ M)
    Box.fullPenalty P N M (v 0) B t₀ F c → Box.lineShortfall P N M (v 0) B δ t₁ q →
    Box.fullJoin P N M (v 0) B 1 C₁ p₁ → Box.fullJoin P N M (v 0) B 3 C₃ p₃ →
    (∀ t : ℝ, t₀ ≤ t → t * (v (1 / B t) - v 0) = B t) →
    ScaleEstimates.{u} α B := by
  intro v pen short join₁ join₃ hinv
  have noise := (countError.{u} α B (linePowers.{u} α B line).1).1
  have fixed : ScaleAssembly.fixed.{u} α B :=
    table α ha B t₀ a b R F c hr hab hb hu hF hc C₃ p₃ h₃ hp₃ δ t₁ q hδ hq
      (fun _ hη => eventually_atTop.mp (noise.eventually (Iic_mem_nhds hη)))
      Ω P N M hm pen join₃ short
  have gaps : ScaleAssembly.gaps α v := by
    obtain ⟨L₀, k, K, _, hk, hK, use⟩ := (speedGaps_of blocks α ha).2 B t₀ a b R F c hr hab hb
      hu hF hc δ t₁ q hδ hq C₁ p₁ C₃ p₃ h₁ hp₁ h₃ hp₃
    have g := use Ω P N M hm pen short join₁ join₃
    exact ⟨L₀, k, K, hk, hK, fun L _ hL => (g L hL).2.2 hinv⟩
  have poisson : ScaleAssembly.poisson.{u} α B := by
    obtain ⟨s, L₀, k, K, hs, _, hk, hK, use⟩ := (poissonEstimates.{u} α ha).2 B t₀ a b R F c
      hr hab hb hu hF hc C₃ p₃ h₃ hp₃ δ t₁ q hδ hq
    refine ⟨L₀, s, k, K, hk, hK, ?_⟩
    intro L _ hL T ht hmatch
    obtain ⟨_, stat, tab⟩ := use Ω P N M hm pen join₃ short L hL T (hs.trans ht) hmatch
    refine ⟨stat, ?_⟩
    intro W _ Q _ Z hz t J mj hi hj htime
    exact tableProjection.{u} ((lawTransfer.{u} L α).2.2.2 Ω P _ t B T k K
      (tab t).1 ((tab t).2 htime) W Q Z hz J mj hi hj)
  exact scaleAssembly.{u} conditionalMatch commonLimits matchingRates velocityTransfer
    α ha B t₀ a R hr noise Ω P N M hm hinv gaps poisson fixed

end TetrominoDeposition.Ring.Crossover
