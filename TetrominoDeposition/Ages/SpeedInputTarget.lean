/-
Le Chen. The derivative of the speed near slope zero, from the comparison of ages at a
prescribed cell of slopes and the saving on a band. Book, Chapter 14 (L:power-modulus).
-/
module

public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

universe v

/-- A03 at a prescribed cell of seven slopes b + jr, |j| ≤ 3. The slope b is
given. The two inner secants differ by at least m and the two outer ones by at
most K m. The constants A and C depend on K and precede the diagram, the cell,
the age T and the extra age z. -/
def CellAges (α : unitInterval) : Prop :=
  ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ K : ℝ, 1 ≤ K → ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
    AtFraction.{v} α fun X => ∀ b r m T : ℝ, 0 < r → r ≤ 1 → |b| + 3*r ≤ a₁ →
      m * r ≤ (X.speed (b+2*r) - X.speed (b+r)) - (X.speed (b-r) - X.speed (b-2*r)) →
      (X.speed (b+3*r) - X.speed (b+2*r)) - (X.speed (b-2*r) - X.speed (b-3*r)) ≤ K * m * r →
      1 ≤ T → 4 ≤ T * m → A * Real.sqrt (T * Real.log (2+T)) ≤ T * r * m →
      ∀ z : ℝ, 0 ≤ z → X.ageDistance b (T+z) T ≤ C * r

/-- Z11 on the sticky clock: a power saving in the first absolute deviation,
uniform on a band of slopes about zero. Slope zero alone is not enough. -/
def SavingBand (α : unitInterval) : Prop :=
  ∃ U δ C s₀ : ℝ, 0 < U ∧ 0 < δ ∧ δ < 1/2 ∧ 0 < C ∧ 1 ≤ s₀ ∧
    AtFraction.{v} α fun X => ∀ s : ℝ, s₀ ≤ s → ∀ u : ℝ, |u| ≤ U →
      X.fluct s u ≤ C * s ^ (1/2 - δ)

/-- A04. The conclusion is the SpeedInput hypothesis of AgeInputSupply, with
a, γ and C₀ chosen before the diagram. -/
def SpeedInputSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → CellAges.{v} α → SavingBand.{v} α →
    ∃ a ∈ Ioc (0 : ℝ) (1/4), ∃ γ : ℝ, 0 < γ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      AtFraction.{v} α (fun X => X.SpeedInput a γ C₀)

end TetrominoDeposition.Ages
