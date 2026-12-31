/-
Le Chen. Conclusions only: L:mix-grid (E:mix-47, the cost between the
points of a grid), L:mix-a38 (E:mix-48, the variance of a tilted maximum), L:mix-tilt
(E:mix-49 and E:mix-50, its mean) and L:mix-a40 (E:mix-51, a bound for all paths), with
constants common to all fractions. Sticky units. Every probability is the law of the clocks of
X. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Dual.Lemmas
public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Cell.PhysicalModulusTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Marks)
open Ages (Diagram)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The event of E:mix-47 for m intervals of length r from the age e on. Between any two points of
the partition, at the distance h, every pair of sites within m² A² of z is joined by a path. The
least cost h g - q of such a path is of the order of h φ, up to an error on the scale B of h. The
function φ is the convex dual of g - g(0), in sticky units. -/
def gridCosts (e r A z c C E p : ℝ) (m : ℕ) : Set S :=
  {ω | ∀ i j : ℕ, i < j → j ≤ m → ∀ (h B : ℝ) (x y : ℤ), h = ((j:ℝ) - i) * r → IsScale X h B →
    |(x:ℝ) - z| ≤ m ^ 2 * A ^ 2 → |(y:ℝ) - z| ≤ m ^ 2 * A ^ 2 →
      let φ := Shells.Dual.phi X.speed (((x:ℝ) - y) / h)
      ∃ q : ℝ, X.HasScore (e + i * r) h 0 x y ω q ∧
        c * (h * φ) - E * B * Real.log m ^ p ≤ h * X.speed 0 - q ∧
        h * X.speed 0 - q ≤ C * (h * φ) + E * B * Real.log m ^ p}

end OneDiagram

/-- **L:mix-grid.** The constants c, C, E and the power p of the logarithm come first, then the
first length r₀ m for each number m of intervals. The velocities that occur have a finite cost φ.
The bound is for one sample of the clocks. The exponent 14 leaves room for the m + 1 samples of the
book, whose union has the exponent 12. -/
def UniformGridCost.{v} : Prop :=
  ∃ (c C E p : ℝ) (r₀ : ℕ → ℝ), 0 < c ∧ 1 ≤ C ∧ 1 ≤ E ∧ 0 < p ∧ (∀ m, 1 ≤ r₀ m) ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (r A : ℝ), 3 ≤ m → r₀ m ≤ r →
      IsScale X r A →
        (∀ q : ℝ, |q| ≤ 2 * m ^ 2 * A ^ 2 / r → BddAbove (Shells.Dual.values X.speed q)) ∧
        ∀ e z : ℝ, 0 ≤ e →
          X.law.real (gridCosts X e r A z c C E p m)ᶜ ≤ (m:ℝ) ^ (-14 : ℝ)

/-- **L:mix-a38**, E:mix-48. The book's F_t(l) is the flat score with the tilt l, less t g. The
saving δ is chosen before the radius P of the tilts, and the factor C and the first lengths after
it. -/
def UniformTiltedVariance.{v} : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ P : ℝ, 0 ≤ P → ∃ (C : ℝ) (r₀ : ℕ → ℝ), 0 < C ∧ (∀ m, 1 ≤ r₀ m) ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (r A u : ℝ), 1 ≤ m → r₀ m ≤ r →
      IsScale X r A → |u| ≤ P →
        MemLp (X.score 0 (m * r) (u / A) 0) 2 X.law ∧
        variance (X.score 0 (m * r) (u / A) 0) X.law ≤ C * (m:ℝ) ^ (-δ) * (m * A) ^ 2

/-- **L:mix-tilt.** First E:mix-49: the mean of the tilted score per interval is within ε A of its
limit, from a number m₀ of intervals on, and from a length r₀ m on that may depend on m. The share η
of the intervals that is given up is small against ε and the limit k, as L:mix-a40 needs. Then
E:mix-50, with l = m - ⌈η m⌉ and any number N of blocks of length l r: an exponential moment of the
largest tilted score with its output y in one cell of width η m A². The supremum over the cell is
stated through a measurable upper bound, which reads only the clocks of its interval. -/
def UniformTiltedMean.{v} : Prop :=
  ∀ P ε : ℝ, 1 ≤ P → 0 < ε → ε ≤ 1 →
    ∃ (η H : ℝ) (m₀ : ℕ) (r₀ : ℕ → ℝ), 0 < η ∧ η ≤ 1 / 4 ∧ 0 < H ∧ 1 ≤ m₀ ∧ 4 / η ≤ m₀ ∧
      (∀ m, 1 ≤ r₀ m) ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (r A u : ℝ), m₀ ≤ m → r₀ m ≤ r →
      IsScale X r A → |u| ≤ P →
        let a := (∫ ω, (X.score 0 (m * r) (u / A) 0 ω - m * r * X.speed 0) ∂X.law) / (m * A)
        let k := r * (X.speed (u / A) - X.speed 0) / A
        (Integrable (X.score 0 (m * r) (u / A) 0) X.law ∧ 0 ≤ k - a ∧ k - a ≤ ε ∧
          η * k ≤ ε / 64) ∧
        ∀ (N : ℕ) (e z : ℝ), 1 ≤ N → 0 ≤ e →
          let t := N * ((m:ℝ) - ⌈η * m⌉₊) * r
          ∃ G : Counts × Marks → ℝ, Measurable G ∧
            let F := fun ω => G (Cell.modSlab (X.N ω) (Cell.marks (X.B ω)) (X.physical e)
              (X.physical (e + t)))
            (∀ᵐ ω ∂X.law, ∀ y : ℤ, |(y:ℝ) - z| ≤ η * m * A ^ 2 / 2 →
              X.score e t (u / A) y ω - t * X.speed 0 ≤ F ω) ∧
            Integrable (fun ω => Real.exp (H * F ω / (m * A))) X.law ∧
            ∫ ω, Real.exp (H * F ω / (m * A)) ∂X.law ≤ Real.exp (H * N * (a + ε / 2))

/-- **L:mix-a40**, E:mix-51. One event serves all paths of duration M r whose output y is in a given
interval of length D M A². The slope u / A is fixed. The number M is real. Since the tilted score is
the largest value over the paths from y, the event is stated with the score. -/
def UniformTiltedBound.{v} : Prop :=
  ∀ D P ξ : ℝ, 0 < D → 0 < P → 0 < ξ → ∃ c C M₀ r₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ M₀ ∧ 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (M r A u e z : ℝ), M₀ ≤ M → r₀ ≤ r →
      IsScale X r A → |u| ≤ P → 0 ≤ e →
        X.law.real {ω | ∃ y : ℤ, |(y:ℝ) - z| ≤ D * M * A ^ 2 / 2 ∧
          M * r * X.speed (u / A) + ξ * M * A < X.score e (M * r) (u / A) y ω} ≤
            C * Real.exp (-(c * M))

end TetrominoDeposition.Mix
