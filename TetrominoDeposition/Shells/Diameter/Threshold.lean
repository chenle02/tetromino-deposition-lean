/-
Le Chen. The full and exterior tests at the upper threshold of the comparison. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- Avoidance is required throughout the comparison box on both
layers, including both deterministic faces. -/
def Avoids (U : Region) (p : History) : Prop :=
  ∀ c, IsLayer none c → c ∈ Icc (before U.lo) (after U.hi) → p.site c ∉ U.sites

/-- Rivals consist of the floor, if any, and all avoiding scores.
Using individual comparisons also handles missing classes. -/
def Clears (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (X : AxisZ) (s : ℝ) : Prop :=
  (∀ y, floor = some y → y ≤ s) ∧
  ∀ p z, Scores (slab a T X) f p z → Avoids U p → z ≤ s

/-- The piecewise linear test of the box, thresholded at one. -/
def Leads (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (b : ℝ) (X : AxisZ) : Prop :=
  ∃ p s, Scores (slab a T X) f p s ∧ Clears a T f U floor X (s-b)

/-- A prefix and suffix with one common price yield a high enough
score if the required gain can be inserted. No hypothesis of an
actual connection enters this exterior test. -/
def Bridge (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (b u t : ℝ) (I : Set ℤ) (gain : ℝ) (X : AxisZ) : Prop :=
  ∃ p q : History, p.Across X none (before a) (before u) ∧
    q.Across X none (before (u+t)) (after (a+T)) ∧
    p.finish ∈ I ∧ q.start ∈ I ∧ ∃ r, f p.start q.finish r ∧
      Clears a T f U floor X (r + p.reward + gain + q.reward - b)

end TetrominoDeposition.Shells.Diameter
