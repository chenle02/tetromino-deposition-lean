/-
Le Chen. Unit B of milestone 4, statement only: T:mix-order at every fraction
in [0,1], from the positive fractions and the limits in the fraction. The constants do not
change. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Mix.FractionLimitTarget
public import TetrominoDeposition.Mix.OrderSupplyTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

universe u

/-- The seven clauses of T:mix-order with one choice of c, C, s₀, h₀ made before the fraction.
This is the second half of `MixOrderTarget`, word for word. -/
def FullOrder : Prop :=
  ∃ c C s₀ h₀ : ℝ, 0 < c ∧ c < C ∧ 1 ≤ s₀ ∧ 0 < h₀ ∧
    Clause1.{u} c C ∧ Clause2.{u} c C ∧ Clause3.{u} c C h₀ ∧ Clause4.{u} c C h₀ ∧
    Clause5.{u} c C s₀ ∧ Clause6.{u} c C s₀ ∧ Clause7.{u} s₀

/-- **Unit B of milestone 4.** -/
def FullOrderSupply : Prop :=
  PositiveOrder.{u} → FractionLimits.{u} → FullOrder.{u}

/-! ### The halves at fraction zero

Each half takes its clause from the positive fractions to fraction zero with the same constants.
The constants are arbitrary reals, because `PositiveOrder` gives them under an existential. -/

/-- Clause 2 at fraction zero. -/
def VarianceZero (c C : ℝ) : Prop :=
  FractionLimits.{u} → (∀ α : unitInterval, 0 < (α : ℝ) → VarianceAt.{u} α c C) →
    VarianceAt.{u} 0 c C

/-- Clause 3 at fraction zero. -/
def SpeedGainZero (c C h₀ : ℝ) : Prop :=
  FractionLimits.{u} → (∀ α : unitInterval, 0 < (α : ℝ) → SpeedGainAt.{u} α c C h₀) →
    SpeedGainAt.{u} 0 c C h₀

/-- Clause 5 at fraction zero. -/
def DeficitZero (c C s₀ : ℝ) : Prop :=
  FractionLimits.{u} → (∀ α : unitInterval, 0 < (α : ℝ) → DeficitAt.{u} α c C s₀) →
    DeficitAt.{u} 0 c C s₀

/-- Clause 6 at fraction zero. -/
def ScoreTailZero (c C s₀ : ℝ) : Prop :=
  FractionLimits.{u} → (∀ α : unitInterval, 0 < (α : ℝ) → ScoreTailAt.{u} α c C s₀) →
    ScoreTailAt.{u} 0 c C s₀

/-- Clause 7 at fraction zero and at one order q. -/
def ScoreNormZero (q lo hi s₀ : ℝ) : Prop :=
  FractionLimits.{u} → (∀ α : unitInterval, 0 < (α : ℝ) → ScoreNormAt.{u} α q lo hi s₀) →
    ScoreNormAt.{u} 0 q lo hi s₀

/-- A fraction is zero or positive. -/
lemma every_fraction {Q : unitInterval → Prop} (h : ∀ α : unitInterval, 0 < (α : ℝ) → Q α)
    (h0 : Q 0) (α : unitInterval) : Q α := by
  rcases α.2.1.eq_or_lt with e | e
  · obtain rfl : α = 0 := Subtype.ext e.symm
    exact h0
  · exact h α e

/-- The five halves give the unit. Nothing but the case distinction is used. -/
theorem fullOrder_of (k2 : ∀ c C, VarianceZero.{u} c C)
    (k3 : ∀ c C h₀, SpeedGainZero.{u} c C h₀) (k5 : ∀ c C s₀, DeficitZero.{u} c C s₀)
    (k6 : ∀ c C s₀, ScoreTailZero.{u} c C s₀)
    (k7 : ∀ q lo hi s₀, 1 ≤ q → ScoreNormZero.{u} q lo hi s₀) : FullOrderSupply.{u} := by
  rintro ⟨c, C, s₀, h₀, hc, hC, hs, hh, p1, p2, p3, p4, p5, p6, p7⟩ L
  refine ⟨c, C, s₀, h₀, hc, hC, hs, hh, p1, every_fraction p2 (k2 _ _ L p2),
    every_fraction p3 (k3 _ _ _ L p3), p4, every_fraction p5 (k5 _ _ _ L p5),
    every_fraction p6 (k6 _ _ _ L p6), fun q hq => ?_⟩
  obtain ⟨lo, hi, hl, hh, p⟩ := p7 q hq
  exact ⟨lo, hi, hl, hh, every_fraction p (k7 _ _ _ _ hq L p)⟩

end TetrominoDeposition.Mix
