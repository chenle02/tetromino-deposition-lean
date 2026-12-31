/-
Le Chen. T:sh-order. Growth and fluctuation of the square anchors, part E1 of
P:sh-equilibrium with E:sh-equilibrium-1 and E:sh-equilibrium-3. Book, Chapter 20, proof.
Statement only.
-/
module

public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- F_t(u,i): the best score of a path to the anchor i at time t from the line of slope u, less
ui. Every decision earns one. -/
def anchorScore (N : Ω → Counts) (t : Time) (u : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  score 1 (N ω) full i (initialWindow t) .output u

/-- g(u) = v_μ(2u)/2, with v_μ the speed of the physical columns for the supported square. -/
def anchorSpeed (P : Measure Ω) (N : Ω → Counts) (u : ℝ) : ℝ :=
  velocity P N (fun _ _ => (10, false)) (2 * u) / 2

/-- m_t(u) = E F_t(u,0). -/
def anchorMean (P : Measure Ω) (N : Ω → Counts) (t : Time) (u : ℝ) : ℝ :=
  ∫ ω, anchorScore N t u 0 ω ∂P

/-- L_t(u) = E|F_t(u,0) - E F_t(u,0)|. -/
def anchorMad (P : Measure Ω) (N : Ω → Counts) (t : Time) (u : ℝ) : ℝ :=
  ∫ ω, |anchorScore N t u 0 ω - anchorMean P N t u| ∂P

/-- J_t(u,n) = E|F_t(u,0) - F_t(u,n)|. -/
def anchorSpread (P : Measure Ω) (N : Ω → Counts) (t : Time) (u : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, |anchorScore N t u 0 ω - anchorScore N t u n ω| ∂P

/-- E:sh-equilibrium-1. One constant serves all clocks, all ages t ≥ 2 and all real slopes. -/
def AnchorSpreadLower : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ u : ℝ,
      let L := anchorMad P N t u
      let J := anchorSpread P N t u
      let l := Real.log (2 + (t : ℝ))
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ c₀ * t / (1 + L) ^ 2 → c₀ * n / l ≤ J n * (1 + J n)) ∧
      c₀ * ((t : ℝ) / l) ^ (1 / 4 : ℝ) ≤ 1 + L

/-- The speed claims of E1. One function g is the speed for every choice of clocks. The bound 1 +
|u| ≤ g(u) comes from the proof in the book. -/
def AnchorSpeedShape : Prop :=
  ∃ g : ℝ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
      anchorSpeed P N = g ∧
      (∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P) ∧
      (∀ (t : Time) (u : ℝ), anchorMean P N t u ≤ t * g u) ∧
      (∀ u : ℝ, Tendsto (fun t : Time => anchorMean P N t u / t) atTop (𝓝 (g u))) ∧
      (∀ u : ℝ, g (-u) = g u) ∧ ConvexOn ℝ univ g ∧ (∀ u w : ℝ, |g u - g w| ≤ |u - w|) ∧
      ∀ u : ℝ, 1 + |u| ≤ g u

/-- E:sh-equilibrium-3, on each compact set of slopes and at every age. The constants depend only
on the bound U for the slopes. -/
def AnchorConcentration : Prop :=
  ∀ U : ℝ, 0 ≤ U → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ u : ℝ, |u| ≤ U → ∀ t : Time,
        let g := anchorSpeed P N u
        let r := √((1 + (t : ℝ)) * Real.log (2 + (t : ℝ)))
        0 ≤ t * g - anchorMean P N t u ∧ t * g - anchorMean P N t u ≤ C * r ∧
        ∀ (i : ℤ) (x : ℝ), C * r ≤ x →
          P.real {ω | x < |anchorScore N t u i ω - t * g|} ≤
            C * Real.exp (-(c * min (x ^ 2 / (1 + (t : ℝ))) x))

/-- **E1 of P:sh-equilibrium.** -/
def AnchorGrowth : Prop :=
  AnchorSpreadLower.{u} ∧ AnchorSpeedShape.{u} ∧ AnchorConcentration.{u}

end TetrominoDeposition.Sh
