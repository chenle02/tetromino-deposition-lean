/-
Le Chen. T:sh-order, I3, L:sh-i3. I3b. Bar evolution and speed data used in the age
comparison. Book, Chapter 20. Adapts Sh.Equilibrium.{Window,Moment,Rate}.
-/
module

public import TetrominoDeposition.Sh.UprightSmallTiltsTarget
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Cell Speed

universe u

/-- Evolve a profile in bar units. A move pays three quarters. -/
abbrev flowOf (n : Counts) (h : Profile ℝ) : Time → Profile ℝ := run (3/4) n full 0 h

def line (e : ℝ) : Profile ℝ := fun x => e * x

lemma reward_range : (3/4:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num

/-- Arrange the I1 estimates for one speed, keeping the clock law arbitrary. -/
def SpeedIs (g : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
      Upright.Growth.speed P N = g ∧
      (∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (Upright.field N t u i) P) ∧
      (∀ (t : Time) (u : ℝ), Upright.Growth.mean P N t u ≤ t * g u) ∧
      (∀ u : ℝ, Tendsto (fun t : Time => Upright.Growth.mean P N t u / t) atTop (𝓝 (g u))) ∧
      (∀ u : ℝ, g (-u) = g u) ∧ ConvexOn ℝ univ g ∧ (∀ u w : ℝ, |g u - g w| ≤ |u - w|) ∧
      ∀ u : ℝ, 3/4 + |u| ≤ g u

lemma speed_exists (h : Upright.Growth.SpeedShape.{u}) : ∃ g, SpeedIs.{u} g := by
  obtain ⟨g, ⟨even, conv, _, data⟩, lip, low⟩ := h
  refine ⟨g, fun Ω _ P _ N hN => ?_⟩
  obtain ⟨vel, est⟩ := data Ω P N hN
  exact ⟨funext vel, fun t e i => (est e).1 t i, fun t e => (est e).2.1 t,
    fun e => (est e).2.2, even, conv, lip, low⟩

end TetrominoDeposition.Sh.UprightStrict
