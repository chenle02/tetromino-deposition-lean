/-
Le Chen. The interface of the proof of T:goe-flat, statements only. An evolution is a random
field with the properties that the proof uses of both fields, the limit of the deposition
model and the reference field. Then the change to the final units, and the statement that the
reference field is an evolution. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.DefinitionsAgree

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Goe

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Two properties of the steps

k h is the random kernel of duration h, input site first. Both properties are stated for such
a family and not for a field, so that they also apply to the transposed kernel. -/

/-- The steps of a field, from time zero. -/
def stepsOf (K : Ω → Field) : ℝ → Ω → ℝ → ℝ → ℝ := fun h ω => step h (K ω)

/-- The quadratic strip: at every duration h, for the outputs y in a given interval of length
h^(2/3) and all inputs x, the kernel lies between -C (y-x)²/h - C h^(1/3) uⁿ and
-c (y-x)²/h + C h^(1/3) uⁿ, off an event of probability at most C exp(-u). -/
def QuadraticStrip (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) : Prop :=
  ∃ (c C : ℝ) (n : ℕ), 0 < c ∧ 0 < C ∧ ∀ h a u : ℝ, 0 < h → 1 ≤ u →
    P {ω | ¬ ∀ y ∈ Icc a (a + h ^ (2 / 3 : ℝ)), ∀ x : ℝ,
        -(C * ((y - x) ^ 2 / h)) - C * h ^ (1 / 3 : ℝ) * u ^ n ≤ k h ω x y ∧
          k h ω x y ≤ -(c * ((y - x) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * u ^ n}
      ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- Agreement on rectangles, with continuous kernels: near up to three separated output
intervals the step agrees with independent copies of itself, one for each interval, off an
event of small probability. The exponent τ is part of the choice, as in the book: a fixed
exponent would not survive a change of the unit of length. -/
def RectangleAgreement (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) : Prop :=
  ∃ C c τ : ℝ, 0 < C ∧ 0 < c ∧ 0 < τ ∧ τ < 1 ∧ ∀ h M R : ℝ, 0 < h → h ≤ 1 → 1 ≤ M → 1 ≤ R →
    ∀ (n : ℕ) (a b : Fin n → ℝ), n ≤ 3 →
      (∀ i, a i ≤ b i ∧ b i - a i ≤ M * h ^ (2 / 3 : ℝ)) →
      (Pairwise fun i j => Disjoint
        (Icc (a i - R * h ^ (2 / 3 : ℝ)) (b i + R * h ^ (2 / 3 : ℝ)))
        (Icc (a j - R * h ^ (2 / 3 : ℝ)) (b j + R * h ^ (2 / 3 : ℝ)))) →
      ∃ (T : Type) (_ : MeasurableSpace T) (U : Measure T) (_ : IsProbabilityMeasure U)
        (κ : T → ℝ → ℝ → ℝ) (copy : Fin n → T → ℝ → ℝ → ℝ),
        (∀ θ, Continuous (uncurry (κ θ))) ∧ (∀ i θ, Continuous (uncurry (copy i θ))) ∧
        IdentDistrib κ (k h) U P ∧ (∀ i, IdentDistrib (copy i) (k h) U P) ∧
        iIndepFun copy U ∧
        U {θ | ¬ ∀ i, ∀ y ∈ Icc (a i) (b i), ∀ x : ℝ,
            |x - y| ≤ R ^ τ * h ^ (2 / 3 : ℝ) → κ θ x y = copy i θ x y}
          ≤ ENNReal.ofReal (C * (M + 1) * Real.exp (-(c * R ^ c)))

/-! ### The interface -/

/-- Zero drift: a Brownian input of rate V, independent of the field, has an output whose
increments have the law of the input. -/
def ZeroDrift (P : Measure Ω) (K : Ω → Field) (V : ℝ≥0) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q V B →
    IdentDistrib (fun (p : Ω × S) y => forward (step h (K p.1)) (B p.2) y -
      forward (step h (K p.1)) (B p.2) 0) B (P.prod Q) Q

/-- **An evolution** of variance rate V. -/
structure Evolution (P : Measure Ω) (K : Ω → Field) (V : ℝ≥0) : Prop where
  measurable : Measurable K
  /-- Only s < t matters. -/
  off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0
  continuous : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
    {p | p.1.1 < p.2.1}
  translation : ∀ a b : ℝ, IdentDistrib (fun ω s x t y => K ω (s + a) (x + b) (t + a) (y + b)) K P P
  slabs : ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), Monotone r →
    iIndepFun (fun (i : Fin n) ω => slab (r i.castSucc) (r i.succ) (K ω)) P
  composition : ∀ s r t : ℝ, s < r → r < t → ∀ᵐ ω ∂P, ∀ x y : ℝ,
    IsGreatest (range fun w => K ω s x r w + K ω r w t y) (K ω s x t y)
  strip : QuadraticStrip P (stepsOf K)
  agreement : RectangleAgreement P (stepsOf K)
  zeroDrift : ZeroDrift P K V

/-- The mean current: from a Brownian input of rate V with drift p, the current at zero over a
time h is integrable and has mean h m p². -/
def MeanCurrent (P : Measure Ω) (K : Ω → Field) (V : ℝ≥0) (m : ℝ) : Prop :=
  ∀ h p : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q V B →
    Integrable (fun q : Ω × S => forward (step h (K q.1)) (fun x => B q.2 x + p * x) 0)
      (P.prod Q) ∧
    ∫ q : Ω × S, forward (step h (K q.1)) (fun x => B q.2 x + p * x) 0 ∂P.prod Q = h * m * p ^ 2

/-- An evolution in the final units: variance rate two and mean current h p² / 4. -/
structure UnitEvolution (P : Measure Ω) (K : Ω → Field) : Prop where
  evolution : Evolution P K 2
  mean : MeanCurrent P K 2 (1 / 4)

/-! ### The change to the final units -/

/-- Rewards divided by σ and sites divided by ℓ. Times are unchanged. -/
def unitField (σ ℓ : ℝ) (K : Field) : Field := fun s x t y => σ⁻¹ * K s (ℓ * x) t (ℓ * y)

/-- The book's length ℓ = 2 σ² / D, for σ = (Λ D² / 2)^(1/3). -/
def unitLength (D : ℝ≥0) (Λ : ℝ) : ℝ := 2 * flatScale D Λ ^ 2 / D

/-- **The change of units.** An evolution of rate D > 0 with mean current h Λ p² / 2, Λ > 0,
is in the final units after division by σ and ℓ. -/
def UnitChangeTarget : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field)
    (D : ℝ≥0) (Λ : ℝ), 0 < D → 0 < Λ → Evolution P K D → MeanCurrent P K D (Λ / 2) →
    UnitEvolution P fun ω => unitField (flatScale D Λ) (unitLength D Λ) (K ω)

/-! ### The reference field -/

/-- What L:goe-step uses of the reverse action of one of the two evolutions: the two properties
of the steps for the transposed kernel, and the stationary pair drawn from its output. -/
structure ReverseSteps (P : Measure Ω) (K : Ω → Field) : Prop where
  strip : QuadraticStrip P (transposed (stepsOf K))
  agreement : RectangleAgreement P (transposed (stepsOf K))
  pair : ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), TwoSidedMotion Q B → ReversiblePair P (stepsOf K) Q B

/-- **The reference field is an evolution** of rate two, with its reverse steps. Its mean
current is a separate statement. -/
def ReferenceEvolutionTarget : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
    ReferenceField P K → Evolution P K 2 ∧ ReverseSteps P K

end TetrominoDeposition.Goe
