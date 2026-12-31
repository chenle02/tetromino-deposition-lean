/-
Le Chen. Statement only: L:mix-joins (E:mix-46, steering a path towards a
moving site), L:mix-a35 (all prescribed points at one scale) and L:mix-a36 (two distant bins),
with constants common to all fractions 0 < α ≤ 1. Every probability is the law of the clocks
of X. For the steering that space also carries the independent coins. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PowerRatioTarget
public import TetrominoDeposition.Mix.ComparisonTarget
public import TetrominoDeposition.Ring.DyadicBox.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A connection over the sticky ages from e to f, from the output x at f back to the input y at e,
at a cost of at most K. The set w decides at each end whether a launch at that very time is read, so
either layer is allowed at either end. The cost of a path is (f-e) g less its centred score. -/
def Connects (e f : ℝ) (x y : ℤ) (K : ℝ) (ω : S) : Prop :=
  ∀ w : Set Time, Ioo (X.physical e) (X.physical f) ⊆ w → w ⊆ Icc (X.physical e) (X.physical f) →
    ∃ (q : ℤ) (V : Set ℤ), Ring.Box.segment (X.N ω) (X.B ω) (X.physical e) w x y q V ∧
      (f - e) * X.speed 0 - (X.d * q - X.drift * (f - e)) ≤ K

/-- All sites within D A² of z are connected, over all pairs of ages in [e, e + D t] that are t/2 to
2t apart, at a cost of at most K. -/
def joinsNear (e t A D K : ℝ) (z : ℝ) : Set S :=
  {ω | ∀ (r f : ℝ) (x y : ℤ), e ≤ r → f ≤ e + D * t → t / 2 ≤ f - r → f - r ≤ 2 * t →
    |(x:ℝ) - z| ≤ D * A ^ 2 → |(y:ℝ) - z| ≤ D * A ^ 2 → Connects X r f x y K ω}

/-- All sites within A² of z₂ at the age f are connected to all sites within A² of z₁ at the age e,
at a cost of at most K. -/
def joinsBins (e f A K : ℝ) (z₁ z₂ : ℝ) : Set S :=
  {ω | ∀ x y : ℤ, |(x:ℝ) - z₂| ≤ A ^ 2 → |(y:ℝ) - z₁| ≤ A ^ 2 → Connects X e f x y K ω}

end OneDiagram

/-- **L:mix-joins**, E:mix-46. The path is read backwards over m intervals of length l, from the
output x₀ at the age ml. After j intervals it is at Z j, and y j is its target. The rule G chooses
the path from the record of (0,ml] and the coins, and precedes the space, so that it can be used at
every site and on every fresh interval. The second bound is for the sum of the positive costs, hence
also for the cost of the whole path. -/
def UniformSteering.{v} : Prop :=
  ∃ v lam d H t₀ : ℝ, 0 < v ∧ 0 < lam ∧ 0 < d ∧ 1 ≤ H ∧ 1 ≤ t₀ ∧
    ∀ α : unitInterval, 0 < (α:ℝ) → ∀ (l A : ℝ) (m : ℕ) (y : ℕ → ℝ) (x₀ : ℤ), t₀ ≤ l →
      (∀ j < m, |y (j+1) - y j| ≤ v * A ^ 2 / 2) →
      ∃ G : ℕ → Cell.Catalogue × (ℕ → ℝ) → ℤ, (∀ j, Measurable (G j)) ∧
        (∀ j x x' θ, Cell.atCut (m * l / (α:ℝ)).toNNReal x =
          Cell.atCut (m * l / (α:ℝ)).toNNReal x' → G j (x, θ) = G j (x', θ)) ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (U : ℕ → S → ℝ), X.α = α →
          IsScale X l A → (∀ j, HasLaw (U j) (volume.restrict (Icc (0:ℝ) 1)) X.law) →
          iIndepFun U X.law → IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law →
            let Z := fun j ω => G j ((X.N ω, Cell.marks (X.B ω)), fun i => U i ω)
            (∀ᵐ ω ∂X.law, Z 0 ω = x₀) ∧
            (∃ Q : ℕ → S → ℝ, (∀ᵐ ω ∂X.law, ∀ j < m,
                X.HasScore ((m - (j+1)) * l) l 0 (Z (j+1) ω) (Z j ω) ω (Q j ω)) ∧
              X.law.real {ω | H * m * A <
                ∑ j ∈ Finset.range m, max 0 (l * X.speed 0 - Q j ω)} ≤ Real.exp (-m)) ∧
            let E := fun ω => Real.exp (lam * |(Z m ω : ℝ) - y m| / A ^ 2)
            Integrable E X.law ∧
              ∫ ω, E ω ∂X.law ≤ H + Real.exp (-(d * m) + lam * |(x₀:ℝ) - y 0| / A ^ 2)

/-- **L:mix-a35.** The exponent k is chosen before the radius D, and J after it. The window of ages
starts at any e ≥ 0 and the centre z is any real number. -/
def UniformJoins.{v} : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ D : ℝ, 1 ≤ D → ∃ J : ℝ, 1 ≤ J ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A u e z : ℝ), 1 ≤ u →
      J * u ^ k ≤ t → IsScale X t A → 0 ≤ e →
        X.law.real (joinsNear X e t A D (J * A * u ^ k) z)ᶜ ≤ J * Real.exp (-u)

/-- **L:mix-a36.** The rate c and the exponent ν are chosen before the slope D of the two bins, and
the cost factor C and the first age after it. The number M of intervals is any real M ≥ 1. -/
def UniformLongJoins.{v} : Prop :=
  ∃ c ν : ℝ, 0 < c ∧ 0 < ν ∧ ν ≤ 1 / 2 ∧ ∀ D : ℝ, 1 ≤ D → ∃ C r₀ : ℝ, 1 ≤ C ∧ 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A M e z₁ z₂ : ℝ), r₀ ≤ r → 1 ≤ M →
      IsScale X r A → 0 ≤ e → |z₁ - z₂| ≤ D * M * A ^ 2 →
        X.law.real (joinsBins X e (e + M * r) A (C * M * A) z₁ z₂)ᶜ ≤
          C * Real.exp (-(c * M ^ ν))

/-- The unit C4. The redraw bound (L:mix-redraw) is proved, so it is not an input. -/
def JoinsSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDirections.{v} →
    UniformSteering.{v} ∧ UniformJoins.{v} ∧ UniformLongJoins.{v}

end TetrominoDeposition.Mix
