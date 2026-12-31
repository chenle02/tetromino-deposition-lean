/-
Le Chen. The exponential moment consumed in the common launch proof. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

/-- The bin with index zero starts at z. -/
def bin (S : Scales) (s : ℝ) (z i : ℤ) : Set ℤ :=
  Ico (z+i*⌈S.W s⌉) (z+(i+1)*⌈S.W s⌉)

/-- Either layer at either endpoint. Zero duration is allowed. -/
def Between (S : Scales) (a s : ℝ) (z i j : ℤ) (X : AxisZ) (p : History) : Prop :=
  p.Valid X none ∧ before a ≤ p.first ∧ p.last ≤ after (a+s) ∧
    p.start ∈ bin S s z i ∧ p.finish ∈ bin S s z j

/-- Take the maximum after exponentiating. A missing connection
contributes zero and every attained score contributes a positive value. -/
def Moment (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (X : AxisZ) (w : ℝ) : Prop :=
  IsGreatest (insert 0 ((fun p : History => Real.exp (rate * (p.centered v / S.B s))) ''
    {p | Between S a s z i j X p})) w

/-- One choice of constants for all bins, anchors and deterministic
time translates. The exponential maximum has a local measurable version. -/
def Estimate (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ rate c C : ℝ, 0 < rate ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ s : ℝ in atTop,
    ∀ a : ℝ, ∀ z i j : ℤ, ∃ Z : AxisZ → ℝ,
      Measurable Z ∧ (Diameter.Region.mk a (a+s) univ).Local Z ∧
      (∀ X, 0 ≤ Z X) ∧ (∀ X, RegularAxis X → FiniteSearch X → Moment S v rate a s z i j X (Z X)) ∧
      Integrable Z μ ∧ (∫ X, Z X ∂μ) ≤ C * Real.exp (-c * |(i:ℝ)-j|)

end TetrominoDeposition.Shells.Free
