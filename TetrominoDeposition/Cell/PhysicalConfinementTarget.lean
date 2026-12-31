/-
Le Chen. B11, both-layer confinement and the cost of staying in a moving strip. Book, Chapter
16. Finite tests (11) and (12).
-/
module

public import TetrominoDeposition.Cell.PhysicalExcessTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- Membership of a fixed route in the closed moving strip. At physical
time w+t the centre is z. At w it is z+b². Test both faces at each cut. -/
def inPhysicalStrip (n : Counts) (a : Marks) (w t : Time) (z b ζ : ℝ)
    (cs : List ℤ) (x y q : ℤ) : Prop :=
  ∀ (r : Time) (e : Bool) (p : ℤ), r ∈ Icc w (w + t) →
    modCutPos n a w (w + t) cs x y q r e p →
    |(p : ℝ) - z - modBackAge w t r * b ^ 2 / (t : ℝ)| ≤ 4 * ζ * b ^ 2

/-- B11a, under the negation of the strict drop. At one arbitrarily late
age, confinement and the full-age excess test hold together outside one
exceptional set per deterministic slab and centre. -/
def PhysicalConfinement : Prop :=
  PhysicalModulus.{u} → PhysicalExcess.{u} →
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (v B : ℝ → ℝ),
    PhysicalScaleProps v B →
    FixedTailBounds.{u} α v B →
    ScaleShortfallInput.{u} α v B →
    FlatSpatialMoments.{u} α →
    (¬ ∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s)) →
    ∀ ζ L e ε T : ℝ, 0 < ζ → ζ < 1 / 8 → 0 < L → 0 < e → 0 < ε →
      ∃ t : Time, max 1 T ≤ (t : ℝ) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          ∀ (w : Time) (z : ℝ), ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ ε ∧
            ∀ ω ∉ E, ∀ (x y q : ℤ) (cs : List ℤ),
              Route (N ω) (marks (M ω)) w y (Ioc w (w + t)) cs x q →
              let b := B (t : ℝ)
              |(y : ℝ) - z| ≤ ζ * b ^ 2 →
              -L ≤ ((q : ℝ) - (t : ℝ) * v 0) / b →
              1 - ζ / 4 ≤ ((x : ℝ) - y) / b ^ 2 →
              inPhysicalStrip (N ω) (marks (M ω)) w t z b ζ cs x y q ∧
                ((x : ℝ) - y) / b ^ 2 ≤ 1 + e

/-- Both endpoints are free in the strip. The default −K is a candidate
even if there is no full route. -/
def physicalStripValues (n : Counts) (a : Marks) (w t : Time) (z v₀ b ζ K : ℝ) : Set ℝ :=
  insert (-K) {u | ∃ (x y q : ℤ) (cs : List ℤ),
    Route n a w y (Ioc w (w + t)) cs x q ∧
    inPhysicalStrip n a w t z b ζ cs x y q ∧
    u = ((q : ℝ) - (t : ℝ) * v₀) / b}

/-- B11b, at every sufficiently large age. Y is the actual strip maximum
with default −K, up to a null set for each centre. H bounds the free-end
reward from the full starting window. Constants precede the marked space. -/
def PhysicalStripCost : Prop :=
  PhysicalModulus.{u} →
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (v B : ℝ → ℝ),
    PhysicalScaleProps v B →
    FixedTailBounds.{u} α v B →
    ScaleShortfallInput.{u} α v B →
    FlatSpatialMoments.{u} α →
    ∃ K ζ θ δ C T : ℝ, 1 ≤ K ∧ 0 < ζ ∧ ζ < 1 / 8 ∧ 0 < θ ∧ 0 < δ ∧ δ < 1 ∧
      0 < C ∧ 1 ≤ T ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        ∀ (w t : Time), T ≤ (t : ℝ) →
          let b := B (t : ℝ)
          let k : ℤ := ⌈9 * ζ * b ^ 2⌉
          ∃ Y : ℝ → Ω → ℝ, ∀ z : ℝ,
            Measurable (Y z) ∧
            (∀ᵐ ω ∂P, IsGreatest
              (physicalStripValues (N ω) (marks (M ω)) w t z (v 0) b ζ K) (Y z ω)) ∧
            IndepFun (Y z) (Y (z + k)) P ∧ IdentDistrib (Y z) (Y (z + k)) P P ∧
            (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y z ω)) ∂P) ≤ ENNReal.ofReal (1 - δ) ∧
            ∃ H : Ω → ℝ, Measurable H ∧
              (∀ᵐ ω ∂P, ∀ x y q : ℤ, q ∈ weightsAt (N ω) (marks (M ω)) w (w + t) x y →
                |(y : ℝ) - z| ≤ b ^ 2 → ((q : ℝ) - (t : ℝ) * v 0) / b ≤ H ω) ∧
              (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * H ω)) ∂P) ≤ ENNReal.ofReal C

end TetrominoDeposition.Cell
