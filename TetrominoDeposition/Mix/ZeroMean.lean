/-
Le Chen. The four clauses of `ZeroRays.Paths` on the mean size of the centred score at the
Brownian endpoint: nonnegative, continuous, unbounded and o(s^(3/4)).
-/
module

public import TetrominoDeposition.Mix.ZeroLower
public import TetrominoDeposition.Mix.ZeroContinuity
public import TetrominoDeposition.Mix.ZeroTails.Box

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Mix.ZeroPaths

open Graphical (Counts)
open ZeroRays

universe u

/-- A mean size of order s^(5/8) is o(s^(3/4)). -/
lemma growth_small {m : ℝ → ℝ} {B : ℝ} (h : ZeroTails.Growth B m) :
    Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
  have hz : Tendsto (fun s : ℝ => B * s ^ (-((1 : ℝ) / 8))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact div_nonneg (h s hs).1 (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have h0 : 0 < s := by linarith
    rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add h0]
    norm_num
    exact (h s h0.le).2 s hs le_rfl

/-- **The clauses on the mean in `Paths`**, at every affine piece of the speed. -/
theorem mean_clauses {g : ℝ → ℝ} (hg : ScoreSpeed.{u} 0 g) {S : Type u} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {W : S → Noise}
    (h : BrownianClocks P N W) {l r b ν η : ℝ} (hp : Piece g l r b ν η) :
    let m := scoreMean g P N W b
    (∀ s, 0 ≤ s → 0 ≤ m s) ∧ ContinuousOn m (Ici 0) ∧ ¬ BddAbove (m '' Ici 0) ∧
      Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
  obtain ⟨B, F⟩ := ZeroTails.facts h (ZeroScore.speed_zero hg) hp
  exact ⟨fun s hs => (F.growth s hs).1, mean_continuous h g b, mean_unbounded h g b,
    growth_small F.growth⟩

end TetrominoDeposition.Mix.ZeroPaths
