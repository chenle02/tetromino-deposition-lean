/-
Le Chen. The bounds after the strict drop, on the velocity, scale and stationary law of
B14a. Book, Chapter 16 (L:tt-directions, L:tt-shortfall, E:tt-R, L:tt-join, L:tt-long-join);
Chapter 15 (E:fixed-comparison).
-/
module

public import TetrominoDeposition.Cell.CommonBoundsTarget
public import TetrominoDeposition.Cell.ShortfallTarget
public import TetrominoDeposition.Ring.Join.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables Ring.Join

universe u

/-- The strict drop of B²/s at one fixed multiple (P:tt-ratios, first
clause). It is a premise below. `PhysicalStrictDrop` (B12) concludes it. -/
def StrictDrop (B : ℝ → ℝ) : Prop :=
  ∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
    (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s)

/-- The conclusion of `FixedVariance`, centred at the common speed v₀:
one-point bounds for the score, and variance of order B² for flat solutions. -/
def VarianceBounds (α : unitInterval) (v₀ : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      (∀ t : Time, t₀ ≤ (t:ℝ) → ∀ y : ℤ,
        let S := scoreFromZero N (marks ∘ M) .output 0 y t
        let X := fun ω => S ω - (t:ℝ) * v₀
        Integrable S P ∧ c * B t ≤ (∫ ω, |S ω - ∫ w, S w ∂P| ∂P) ∧
        Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) ≤ C * B t ^ 2) ∧
      ∀ H : Ω → ℤ → Time → ℕ, FlatSolution P N M H →
        ∀ t : ℝ, t₀ ≤ t →
          let Y := fun ω => (H ω 0 t.toNNReal : ℝ)
          MemLp Y 2 P ∧ c * B t ^ 2 ≤ variance Y P ∧ variance Y P ≤ C * B t ^ 2

/-- The conclusion of `ConditionalShortfall` at the common speed v₀. -/
def LineShortfall (α : unitInterval) (v₀ : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ ∧ 0 < t₁ ∧ (∀ D, 1 ≤ D → 0 < p D) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        Ring.Box.lineShortfall P N M v₀ B δ t₁ p

/-- The conclusion of `Ring.Joins` at the common speed v₀. As there, the
constants may depend on the clock space. -/
def JoinBounds (α : unitInterval) (v₀ : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    (∀ D : ℝ, 1 ≤ D → ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (z u : ℝ) (t : Time), 1 ≤ u → C * u^k ≤ (t : ℝ) →
        P.real {ω | ¬ ∀ (s r : Time) (x y : ℤ), (r : ℝ) ≤ D * t →
          (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
          |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
          Joined (N ω) (M ω) v₀ s r x y (C * B t * u^k)} ≤ C * Real.exp (-u)) ∧
    (∀ D : ℝ, 1 ≤ D → ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ Ring.Box.fullJoin P N M v₀ B D C p) ∧
    (∀ D : ℝ, 1 ≤ D → ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧
      ∀ (r M' : ℝ) (s : Time) (z₁ z₂ : ℝ), r₁ ≤ r → 1 ≤ M' →
        |z₁ - z₂| ≤ D * M' * B r ^ 2 →
        P.real {ω | ¬ ∀ (e : Time) (x y : ℤ), (e : ℝ) = s + M' * r →
          |(x : ℝ) - z₂| ≤ B r ^ 2 → |(y : ℝ) - z₁| ≤ B r ^ 2 →
          Joined (N ω) (M ω) v₀ s e x y (C * M' * B r)} ≤ C * Real.exp (-(c * M'^ν)))

/-- B14b. Under the inputs of `CommonBounds`, for the same v, B and σ:
the variance, direction and shortfall bounds, and, from the strict drop of
the same B, the scales with both power ratios and the joins. -/
def CommonOrder : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FlatSpatialMoments.{u} α → CenteredScores.{u} α →
  PhysicalAllowance.{u} α → FixedMeetLower.{u} α →
  ∀ v B : ℝ → ℝ, CommonVelocityOn.{u} α v → PhysicalScaleProps v B →
  ∀ σ : Measure (Profile ℝ), StationaryRoughness.{u} α (v 0) σ →
    (VarianceBounds.{u} α (v 0) B ∧ Directions.{u} α (v 0) B ∧ LineShortfall.{u} α (v 0) B) ∧
    (StrictDrop B →
      (∃ S : Scales, S.B = B ∧ S.Physical v) ∧ JoinBounds.{u} α (v 0) B)

end TetrominoDeposition.Cell
