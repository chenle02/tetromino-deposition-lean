/-
Le Chen. Statement only: one strict chord gives a smaller fluctuation
power, and the edge estimates up to the inverse of the defect, with constants chosen before
the sticky fraction. Book, Chapter 14, for positive fractions: P:power-chord with
E:power-chord and E:power-fourth, E:power-edge, E:power-edge-size, L:power-edge-pair,
L:power-edge-two and Steps 1 and 2 for T:power-upper.
-/
module

public import TetrominoDeposition.Ages.ScoreInput

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages

universe v

/-- **Unit F3, statement only.** P:power-chord. The power γ and the constant C depend on z
and ω alone and serve every positive fraction and every realization. The book asks for some
band of slopes. This one is the band of its proof. Ages and slopes are sticky, so
X.score 0 s u y is G_s(u,y) of E:power-score and X.speed is g. -/
def UniformChord : Prop :=
  ∀ z ω : ℝ, 0 < z → 0 < ω → ω < 1 → ∃ γ C : ℝ, 0 < γ ∧ γ < 1/2 ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      X.speed z - X.speed 0 ≤ (1 - ω) * z →
      ∀ s : ℝ, 1 ≤ s → ∀ u : ℝ, |u| ≤ ω * z / 8 → ∀ y : ℤ,
        let F := fun ω => X.score 0 s u y ω - s * X.speed u
        MemLp F 4 X.law ∧ (eLpNorm F 4 X.law).toReal ≤ C * s ^ (1/2 - γ : ℝ)

/-! ### Near the edge of the reachable interval -/

section Edge

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The speed gains at least 1 - ε from slope zero to slope one. The case ε = 0 is
E:power-edge, by convexity, evenness and the Lipschitz bound. -/
def NearEdge (ε : ℝ) : Prop := 0 ≤ ε ∧ X.speed 0 + 1 - ε ≤ X.speed 1

/-- X_r of E:power-edge-size: the largest flat excess over the sites within distance r. -/
def excess (r : ℝ) (ω : S) : ℝ :=
  ⨆ y : Finset.Icc (-⌊r⌋) ⌊r⌋, max (X.score 0 r 0 y ω - r * X.speed 0) 0

/-- Y_r of E:power-edge-size: the flat shortfall at site zero. -/
def shortfall (r : ℝ) (ω : S) : ℝ := max (r * X.speed 0 - X.score 0 r 0 0 ω) 0

/-- K is at least one and at least K(T) of E:power-edge-size, with a = 1/16 and moment 80. -/
def EdgeSize (T K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ l ∈ Icc 1 T,
    (MemLp (excess X l) 80 X.law ∧ (eLpNorm (excess X l) 80 X.law).toReal ≤ K * l ^ (1/16 : ℝ)) ∧
    MemLp (shortfall X l) 80 X.law ∧
      (eLpNorm (shortfall X l) 80 X.law).toReal ≤ K * l ^ (1/16 : ℝ)

/-- One duration r below a horizon T, and T below the inverse of the defect. The scale
M_r of E:power-edge-size is K r^(1/16). -/
def EdgeTriple (ε K r T : ℝ) : Prop :=
  NearEdge X ε ∧ ε * T ≤ 1 ∧ EdgeSize X T K ∧ 1 ≤ r ∧ r ≤ T

end Edge

/-- L:power-edge-pair, E:power-edge-pair. Each start within r/120 reaches site zero at a cost of
order M_r. The event of failure is bounded, so nothing is assumed on measurability. -/
def EdgePair : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ε K r T : ℝ),
      EdgeTriple X ε K r T → r₀ ≤ r → ∀ x : ℤ, |(x : ℝ)| ≤ r / 120 →
        X.law.real {ω | ¬ ∃ q : ℝ, X.HasScore 0 r 0 x 0 ω q ∧
          r * X.speed 0 - C * (K * r ^ (1/16 : ℝ)) ≤ q} ≤ η

/-- L:power-edge-pair, last sentence: the deficit of the mean is of smaller order than M_r. -/
def EdgeDeficit : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ε K r T : ℝ),
      EdgeTriple X ε K r T → r₀ ≤ r → r * X.speed 0 - X.mean r 0 ≤ κ * (K * r ^ (1/16 : ℝ))

/-- L:power-edge-two, E:power-edge-small. -/
def EdgeTwo : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ε K r T : ℝ),
      EdgeTriple X ε K r T → r₀ ≤ r →
        let F := fun ω => X.score 0 r 0 0 ω - r * X.speed 0
        MemLp F 2 X.law ∧ (eLpNorm F 2 X.law).toReal ≤ κ * (K * r ^ (1/16 : ℝ))

/-- Steps 1 and 2 for T:power-upper: K(T) is bounded by an absolute constant for every
horizon up to the inverse of the defect. -/
def EdgeMoments : Prop :=
  ∃ C : ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ε T : ℝ),
    NearEdge X ε → 1 ≤ T → ε * T ≤ 1 → EdgeSize X T C

/-- **Unit F3, second statement only.** The edge estimates over all triples (α, r, T). The
first duration r₀ and the constants come before the fraction. -/
def UniformEdge : Prop :=
  EdgePair.{v} ∧ EdgeDeficit.{v} ∧ EdgeTwo.{v} ∧ EdgeMoments.{v}

end TetrominoDeposition.Mix
