/-
Le Chen. The first half of `MixOrderTarget`, without hypotheses: at every sticky fraction in
[0,1] the clocks, the marks and the Brownian motions exist, and on every choice of them the
flat solution, the heights from every line and the heights of the Brownian model exist. The
last two are unique among all deterministic trajectories on one full event. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Mix.NoiseModel
import TetrominoDeposition.Mix.Frac.Exists
import TetrominoDeposition.Mix.NoiseExists
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Cell.FlatClosure
import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

/-- The Brownian rule is the rule of `NoiseConstruction` with reward zero. -/
lemma brownianPath_iff (n : ℤ → ℝ≥0 → ℕ) (w : ℤ → ℝ≥0 → ℝ) (v : ℝ) (h : ℤ → ℝ≥0 → ℝ) :
    BrownianPath n w v h ↔ NoisePath 0 n w (fun i => v * i) h := by
  simp only [BrownianPath, NoisePath, add_zero]

/-- The heights of the Brownian model exist from every slope on every choice of the clocks and the
motions, and one full event gives uniqueness among all deterministic trajectories. -/
theorem brownianHeights_unique {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → ℤ → ℝ≥0 → ℕ} {W : S → ℤ → ℝ≥0 → ℝ}
    (h : BrownianClocks P N W) (v : ℝ) :
    ∃ H, BrownianHeights P N W v H ∧ ∀ᵐ ω ∂P, ∀ k, BrownianPath (N ω) (W ω) v k → k = H ω := by
  obtain ⟨U, mU, use⟩ := noiseConstruction 0
  have hg := (Graphical.depth_and_good (N := N) (P := P) h.1).2
  have hc := (Frac.brownian_mix h).cadlag
  refine ⟨fun ω => U (N ω, W ω, fun i => v * i), ⟨fun i t => ?_, ?_⟩, ?_⟩
  · exact (mU i t).comp (h.1.1.prodMk (h.2.1.prodMk measurable_const))
  · filter_upwards [hg, hc] with ω hω hw
    exact (brownianPath_iff _ _ _ _).2 (use _ hω _ hw _).1
  · filter_upwards [hg, hc] with ω hω hw k hk
    exact (use _ hω _ hw _).2.1 k ((brownianPath_iff _ _ _ _).1 hk)

/-- **The models of T:mix-order exist at every sticky fraction, zero and one included.** -/
theorem modelsExist (α : unitInterval) : ModelsExist.{u} α := by
  obtain ⟨-, ⟨U, hU⟩, flat⟩ := Cell.flatConstruction.{u}
  refine ⟨(flat α).1, ?_, fun S _ P _ N B h => ⟨?_, SpeedBridge.line_heights h⟩,
    fun S _ P _ N W h => brownianHeights_unique h⟩
  · obtain ⟨S, m, P, hP, N, W, h⟩ := Frac.brownian_exists.{u}
    exact ⟨S, m, P, hP, N, W, h⟩
  · exact ⟨_, (((flat α).2 S P N B h).2.2 U hU).1⟩

end TetrominoDeposition.Mix
