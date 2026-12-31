/-
Le Chen. L:goe-adjoint, part 1, for the reference field of T:goe-flat. Many layers of the
exponential model from a stationary row, the reverse array, and the exact symmetry of the
pinned pair at one half. Statement only. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.ExpLayerTarget
public import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Goe.ExpLayer

/-! ### Many layers -/

/-- The row after k layers from the row W, with the weights η k in the layer k. Its site i stands
for the site i + k/2 of the book. -/
def rows (W : ℤ → ℝ) (η : ℕ → ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => W
  | k + 1 => up (rows W η k) (η k)

/-- The reverse weights of the layer k. -/
def backs (W : ℤ → ℝ) (η : ℕ → ℤ → ℝ) (k : ℕ) : ℤ → ℝ := back (rows W η k) (η k)

/-- The row after 2r layers at the site j of the book, minus 4r. -/
def output (r : ℕ) (W : ℤ → ℝ) (η : ℕ → ℤ → ℝ) (j : ℤ) : ℝ := rows W η (2 * r) (j - r) - 4 * r

/-- The start W is pinned at zero with increments of law stepLaw ρ, the weights are exponential
of rate one, and all increments and weights together are independent. -/
structure StationaryStart {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ρ : ℝ)
    (W : Ω → ℤ → ℝ) (η : Ω → ℕ → ℤ → ℝ) : Prop where
  pinned : ∀ ω, W ω 0 = 0
  step : ∀ i, HasLaw (fun ω => diff (W ω) i) (stepLaw ρ) P
  weight : ∀ k i, HasLaw (fun ω => η ω k i) (expMeasure 1) P
  independent : iIndepFun
    (fun (s : ℤ ⊕ ℕ × ℤ) ω => Sum.elim (diff (W ω)) (fun p => η ω p.1 p.2) s) P

/-! ### Targets -/

/-- **The reverse array.** After l layers the increments of the last row have the law of the
increments at the start, the reverse weights of all layers are exponential of rate one, and all
of them together are independent. -/
def ReverseArrayTarget : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Ω → ℤ → ℝ) (η : Ω → ℕ → ℤ → ℝ), StationaryStart P ρ W η → ∀ l : ℕ,
        (∀ i, HasLaw (fun ω => diff (rows (W ω) (η ω) l) i) (stepLaw ρ) P) ∧
        (∀ (k : Fin l) (i : ℤ), HasLaw (fun ω => backs (W ω) (η ω) k i) (expMeasure 1) P) ∧
        iIndepFun (fun (s : ℤ ⊕ Fin l × ℤ) ω =>
          Sum.elim (diff (rows (W ω) (η ω) l)) (fun p => backs (W ω) (η ω) p.1 p.2) s) P

/-- **The level of the output at zero.** It is integrable, and its mean is the sum of the means
along r edges of each kind. -/
def OutputMeanTarget : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Ω → ℤ → ℝ) (η : Ω → ℕ → ℤ → ℝ), StationaryStart P ρ W η → ∀ r : ℕ,
        Integrable (fun ω => output r (W ω) (η ω) 0) P ∧
        ∫ ω, output r (W ω) (η ω) 0 ∂P = r * (1 / ρ + 1 / (1 - ρ)) - 4 * r

/-- **The exact symmetry at one half.** The start and the output Y have the joint law of
Y(0) - Y and Y(0) - W, as pairs of whole rows, with the relative level kept. -/
def PairSymmetryTarget : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℤ → ℝ) (η : Ω → ℕ → ℤ → ℝ), StationaryStart P (1 / 2) W η → ∀ r : ℕ,
      IdentDistrib (fun ω => (W ω, output r (W ω) (η ω)))
        (fun ω => ((fun j => output r (W ω) (η ω) 0 - output r (W ω) (η ω) j),
          fun j => output r (W ω) (η ω) 0 - W ω j)) P P

end TetrominoDeposition.Goe.ExpLayer
