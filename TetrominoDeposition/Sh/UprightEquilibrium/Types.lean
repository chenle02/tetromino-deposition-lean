/- Le Chen. I2. Reorder the quantifiers of I1 for use by the proof of I2. The order in this
file follows Sh/AnchorGrowthTarget. -/
module
public import TetrominoDeposition.Sh.UprightEquilibriumTarget

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium
open Graphical

universe u

def BarShape : Prop :=
  ∃ g : ℝ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
      Growth.speed P N = g ∧
      (∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (field N t u i) P) ∧
      (∀ (t : Time) (u : ℝ), Growth.mean P N t u ≤ t * g u) ∧
      (∀ u : ℝ, Tendsto (fun t : Time => Growth.mean P N t u / t) atTop (𝓝 (g u))) ∧
      (∀ u : ℝ, g (-u) = g u) ∧ ConvexOn ℝ univ g ∧ (∀ u w : ℝ, |g u - g w| ≤ |u - w|) ∧
      ∀ u : ℝ, 3/4 + |u| ≤ g u

def Data : Prop :=
  Growth.SpreadLower.{u} ∧ BarShape.{u} ∧ Growth.Concentration.{u}

theorem barShape (h : Growth.SpeedShape.{u}) : BarShape.{u} := by
  obtain ⟨g, ⟨he, hc, -, h⟩, hl, hb⟩ := h
  refine ⟨g, fun Ω _ P _ N hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := h Ω P N hn
  exact ⟨funext h₁, fun t u => (h₂ u).1 t, fun t u => (h₂ u).2.1 t, fun u => (h₂ u).2.2,
    he, hc, hl, hb⟩

theorem data (h : UprightGrowth.{u}) : Data.{u} :=
  ⟨h.1, barShape h.2.1, h.2.2⟩

end TetrominoDeposition.Sh.Upright.Equilibrium
