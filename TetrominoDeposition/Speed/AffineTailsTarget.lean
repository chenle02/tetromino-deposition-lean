/-
Le Chen. The two tails of the paths inside an affine interval of the speed:
E:power-affine-tails of L:power-affine-paths. Book, Chapter 14, proof.
-/
module

public import TetrominoDeposition.Speed.NearbyTarget
public import TetrominoDeposition.Cell.PassageTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed

open Graphical Cell

/-- Conditional on an affine piece of the speed (slope ν on [u − h, u + h]), at horizons T beyond
some T₀, for durations s ≤ T: (1) over all suffix windows (a, s] with the common final time s,
outputs y in an interval of length D(T) and inputs x, the centred passage plus (h/2)|x − y −
ν(s − a)| exceeds zD with probability at most C e^{−cz}; (2) the centred score over (0, s] at
the output 0 falls below −zD with probability at most C e^{−cz}. Constants depend on α, u, ν
and h only. No model is known to have such a piece; the consumer is clause A. -/
def AffineTails.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ u ν h : ℝ, 0 < h → h ≤ 1 →
  ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ T₀ ∧
  ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    (∀ θ : ℝ, |θ| ≤ h →
      velocity P N (marks ∘ B) (u + θ) = velocity P N (marks ∘ B) u + ν * θ) →
  ∀ T : ℝ, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T →
    let D := horizonScale (affineMean P N B u) T
    let g := velocity P N (marks ∘ B) u
    (∀ (m z : ℝ), 1 ≤ z →
      P.real {ω | ∃ (a : Time) (x y q : ℤ), a ≤ s ∧ m ≤ y ∧ (y : ℝ) ≤ m + D ∧
        passage (N ω) (marks (B ω)) a s x y = q ∧
        z * D < (q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - a) * g +
          h / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)|} ≤ C * Real.exp (-(c * z))) ∧
    (∀ z : ℝ, 1 ≤ z →
      P.real {ω | affineScore P N B u ν 0 0 s ω < -(z * D)} ≤ C * Real.exp (-(c * z)))

end TetrominoDeposition.Speed
