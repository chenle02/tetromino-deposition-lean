/-
Le Chen. T:goe-flat and C:goe-variance by the short route, statements only: what the
comparison uses of its second evolution. Only the kernels of single steps occur, not a field
in four variables, and steps are composed at dyadic durations only. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.EvolutionTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Goe

/-- The durations m / 2^j. -/
def IsDyadic (a : ℝ) : Prop := ∃ m j : ℕ, a = m / 2 ^ j

variable {Ω : Type} [MeasurableSpace Ω]

/-- **A step evolution** of variance rate V. k h is the random kernel of duration h, input site
first. Every clause but `composition` concerns one duration. Kernels of different durations need
not be defined jointly in a useful way: composition is a statement in law, for two independent
kernels. -/
structure StepEvolution (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) (V : ℝ≥0) : Prop where
  measurable : ∀ h : ℝ, 0 < h → Measurable (k h)
  continuous : ∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))
  translation : ∀ h b : ℝ, 0 < h → IdentDistrib (fun ω x y => k h ω (x + b) (y + b)) (k h) P P
  /-- Two independent steps of dyadic durations a and b. Almost surely the maximum over the middle
  site is attained at all pairs of end sites, and as a kernel in both sites it has the law of the
  step a + b. -/
  composition : ∀ a b : ℝ, IsDyadic a → IsDyadic b → 0 < a → 0 < b → a + b ≤ 1 →
    (∀ᵐ p ∂P.prod P, ∀ x y : ℝ, IsGreatest (range fun w => k a p.1 x w + k b p.2 w y)
      (⨆ w : ℝ, k a p.1 x w + k b p.2 w y)) ∧
    IdentDistrib (fun (p : Ω × Ω) x y => ⨆ w : ℝ, k a p.1 x w + k b p.2 w y) (k (a + b))
      (P.prod P) P
  strip : QuadraticStrip P k
  agreement : RectangleAgreement P k
  stripReverse : QuadraticStrip P (transposed k)
  agreementReverse : RectangleAgreement P (transposed k)
  /-- Zero drift, as in `ZeroDrift`. -/
  zeroDrift : ∀ h : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S)
    [IsProbabilityMeasure Q] (B : S → ℝ → ℝ), LineBrownian Q V B →
    IdentDistrib (fun (p : Ω × S) y => forward (k h p.1) (B p.2) y - forward (k h p.1) (B p.2) 0)
      B (P.prod Q) Q
  /-- The mean current h p² / 4 at every drift p, as in `MeanCurrent`. -/
  mean : ∀ h p : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S)
    [IsProbabilityMeasure Q] (B : S → ℝ → ℝ), LineBrownian Q V B →
    Integrable (fun q : Ω × S => forward (k h q.1) (fun x => B q.2 x + p * x) 0) (P.prod Q) ∧
      ∫ q : Ω × S, forward (k h q.1) (fun x => B q.2 x + p * x) 0 ∂P.prod Q = h * p ^ 2 / 4
  /-- The stationary pair can be drawn from its output, with the common level. -/
  pair : ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q V B → ReversiblePair P k Q B

end TetrominoDeposition.Goe
