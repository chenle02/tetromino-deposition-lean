/-
Le Chen. Maximum of the word read on one ring, in physical time. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpeedGaps.MeanPeak
public import TetrominoDeposition.Ring.SpeedGaps.BlockLimit
public import TetrominoDeposition.Ring.WeakSign.Clocks

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

def flatMean (L : ℕ) [NeZero L] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Cell.Bits) (t : Time) : ℝ :=
  ∫ ω, peak (run (word L (N ω) (M ω) t) 0) ∂P

lemma flatMean_limit (hm : MarkedClocks α P N M) (hL : 3 ≤ L) :
    Tendsto (fun t : Time => flatMean L P N M t / (t : ℝ)) atTop
      (𝓝 ((L : ℝ) * launchSpeed L (Cell.cellLaw α))) := by
  obtain ⟨hz,hi⟩ := WeakSign.letter_law (M := L) hm
  have hs := WeakSign.statistics hm hL
  exact mean_peak_limit hs (clock_limit (cell_admissible hL α) hz hm.1 hi hs).2

/-- For each block count, the intermediate expected maxima may depend
on that count. Only the two endpoint means must be on the original law. -/
lemma gap_of_blocks (hm : MarkedClocks α P N M) (hL : 3 ≤ L)
    {T g : ℝ} (hg : 0 < g) {d : Time} (hd : 0 < (d : ℝ)) (hdt : (d : ℝ) ≤ 3 * T)
    (h : ∀ k : ℕ, 0 < k → ∃ m : ℕ → ℝ,
      m 0 = flatMean L P N M (k * d) ∧ m k = flatMean (2*L) P N M (k * d) ∧
      ∀ j, j < k → g * Real.sqrt L ≤ m (j+1) - m j) :
    let μ := Cell.cellLaw α
    (g / 3) * (Real.sqrt L / T) ≤
      ((2*L : ℕ) : ℝ) * launchSpeed (2*L) μ - (L : ℝ) * launchSpeed L μ := by
  intro μ
  have h₂ : 3 ≤ 2 * L := by omega
  refine speed_of_gain hd hdt hg (Real.sqrt_nonneg _) (flatMean_limit hm hL)
    (flatMean_limit hm h₂) ?_
  intro k hk
  obtain ⟨m, h₀, he, hj⟩ := h k hk
  rw [← h₀, ← he]
  exact telescope hj

end TetrominoDeposition.Ring.SpeedGaps
