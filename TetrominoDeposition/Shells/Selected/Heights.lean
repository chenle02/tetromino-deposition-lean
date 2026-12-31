/-
Le Chen. The unpriced field on a deterministic slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Fixed
import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A greatest reward attained from a single site. -/
def Greatest (P : History → Prop) (i : ℤ) (x : ℝ) : Prop :=
  IsGreatest {s : ℝ | ∃ p : History, P p ∧ p.start = i ∧ s = p.reward} x

/-- On each deterministic time slab, read the unpriced scores at
all sites. Either choice at the final deterministic face gives the
same scores almost surely. The field need only have the specified
versions on the original paired samples. -/
def Heights (P : Measure Ω) (X : ℝ → Ω → ℝ)
    (R : Measure Ω') (f : Ω' → AxisZ) : Prop :=
  let μ := R.map f
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, 0 ≤ a →
    ∃ G : ℤ → AxisZ → ℝ, Oscillation μ G C ∧
      (∀ i, Measurable (G i) ∧ (Diameter.Region.mk a (a+t) univ).Local (G i) ∧
        IdentDistrib (G i) (X t) μ P) ∧
      ∀ᵐ ω ∂R, ∀ i : ℤ, Greatest (slab a t (f ω)) i (G i (f ω)) ∧
        Greatest (Diameter.panel a t (f ω)) i (G i (f ω))

end TetrominoDeposition.Shells.Selected
