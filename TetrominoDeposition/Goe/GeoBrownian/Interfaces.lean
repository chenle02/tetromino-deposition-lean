/- Le Chen. Internal interfaces of T8. For use with the limits of GeoLimitTarget. The three scaling
implications are proved separately. -/
module

public import TetrominoDeposition.Goe.GeoLimitTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
namespace TetrominoDeposition.Goe.Geo

def LimitDriftDyadic : Prop := OnLimits fun Ω _ P k =>
  ∀ h : ℝ, IsDyadic h → 0 < h → h ≤ 1 →
    ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q 2 B →
    IdentDistrib (fun (p : Ω × S) y => forward (k h p.1) (B p.2) y - forward (k h p.1) (B p.2) 0)
      B (P.prod Q) Q

def LimitMeanDyadic : Prop := OnLimits fun Ω _ P k =>
  ∀ h p : ℝ, IsDyadic h → 0 < h → h ≤ 1 →
    ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q 2 B →
    Integrable (fun q : Ω × S => forward (k h q.1) (fun x => B q.2 x + p * x) 0) (P.prod Q) ∧
      ∫ q : Ω × S, forward (k h q.1) (fun x => B q.2 x + p * x) 0 ∂P.prod Q = h * p ^ 2 / 4

def LimitPairDyadic : Prop := OnLimits fun Ω _ P k =>
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q 2 B → ∀ h : ℝ, IsDyadic h → 0 < h → h ≤ 1 → IdentDistrib
    (fun p : Ω × S => (B p.2, fullOutput (k h p.1) (B p.2)))
    (fun p : Ω × S => (fun x => reverseInput (k h p.1) (B p.2) x - reverseInput (k h p.1) (B p.2) 0,
      fun y => B p.2 y - reverseInput (k h p.1) (B p.2) 0)) (P.prod Q) (P.prod Q)

/-- Required from time scaling, using the three preceding propositions. -/
def TimeScaling : Prop :=
  (LimitDriftDyadic → LimitDrift) ∧ (LimitMeanDyadic → LimitMean) ∧ (LimitPairDyadic → LimitPair)

/-- At one fixed site the maximum is attained. Apply also to the transposed
kernel and the negated Brownian motion to read the negative of a minimum. -/
def ContinuumCut : Prop :=
  ∀ (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure S) [IsProbabilityMeasure Q]
    (k : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ), QuadraticStrip P k → LineBrownian Q 2 B →
    ∀ h p x : ℝ, 0 < h → Measurable (k h) → (∀ ω, Continuous (Function.uncurry (k h ω))) →
    let f := fun (q : Ω × S) (y : ℝ) => B q.2 y + p * y + k h q.1 y x
    Measurable (fun q => ⨆ y, f q y) ∧
      ∀ᵐ q ∂P.prod Q, ∃ y : ℝ, ∀ z : ℝ, f q z ≤ f q y

end TetrominoDeposition.Goe.Geo
