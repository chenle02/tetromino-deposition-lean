/-
Le Chen. Change the orders in both tables at fixed circumference. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalCrossover.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.ConditionalCrossover

open Crossover

/-- Raise the time cutoff for both observations. The limiting ratios
are still taken along the original counts and times, respectively. -/
lemma both_clocks.{u} {α : unitInterval} {B : ℝ → ℝ} {L : ℕ} [NeZero L]
    {T s t₀ k K c C σ₂ : ℝ} (hs : s ≤ t₀)
    (change : ∀ t : ℝ, t₀ ≤ t →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Surface L), ScaleTable P H B T t k K → table P H c C t)
    (source : ScaleExperiments.{u} L α B T s k K σ₂) :
    experiments.{u} L α t₀ c C σ₂ := by
  intro S _ P _ Z hz F
  obtain ⟨fixed,rate,poisson⟩ := source S P Z hz
  refine ⟨fun n hn => change _ hn S P (F n) (fixed n (hs.trans hn)),rate,?_⟩
  intro J hj H
  obtain ⟨times,limit⟩ := poisson J hj
  exact ⟨fun t ht => change _ ht S P (H t) (times t (hs.trans ht)),limit⟩

end TetrominoDeposition.Ring.ConditionalCrossover
