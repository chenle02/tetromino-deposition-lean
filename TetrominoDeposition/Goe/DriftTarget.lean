/-
Le Chen. T:goe-flat, statements only: the first half of L:goe-drift, for any
evolution. The bound on the current and on the maximizers for a Brownian input with a
Lipschitz drift, the preservation of every constant drift, and the mean current h j(p) with
j(0) = 0. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.EvolutionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Goe

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### One step, from a Brownian input with a Lipschitz drift -/

/-- **The current and the displacement**, E:goe-drift-3. The input is H = B + g, where B has
rate V and g has Lipschitz constant A. Off an event of probability at most C exp(-u), for all
outputs y in an interval of length h^(2/3) and all closed input windows W that contain y: the
maximum over W is attained, the current is at most C h^(1/3) uⁿ, and every maximizer is within
C h^(2/3) uⁿ of y. The constants depend on the kernel, on V and on a bound M of A h^(1/3) only.
So for A ≤ A₀ and h ≤ T they depend on A₀ and T, and for A = 0 they hold at every h. -/
def StepTail (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) (V : ℝ≥0) : Prop :=
  ∀ M : ℝ, ∃ (C : ℝ) (n : ℕ), 0 < C ∧
    ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (B : S → ℝ → ℝ),
    LineBrownian Q V B → ∀ (A : ℝ≥0) (g : ℝ → ℝ), LipschitzWith A g →
    ∀ h a u : ℝ, 0 < h → A * h ^ (1 / 3 : ℝ) ≤ M → 1 ≤ u →
      (P.prod Q) {q | ¬ ∀ y ∈ Icc a (a + h ^ (2 / 3 : ℝ)), ∀ W : Set ℝ, IsClosed W → y ∈ W →
          (∃ x ∈ W, IsMaxOn (fun x => B q.2 x + g x + k h q.1 x y) W x) ∧
          |windowOutput (k h q.1) W (fun x => B q.2 x + g x) y - (B q.2 y + g y)| ≤
            C * h ^ (1 / 3 : ℝ) * u ^ n ∧
          ∀ x ∈ W, IsMaxOn (fun x => B q.2 x + g x + k h q.1 x y) W x →
            |x - y| ≤ C * h ^ (2 / 3 : ℝ) * u ^ n}
        ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- Almost surely the maxima over the whole line are finite and the output is continuous. -/
def OutputContinuous (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) (V : ℝ≥0) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (B : S → ℝ → ℝ),
    LineBrownian Q V B → ∀ (A : ℝ≥0) (g : ℝ → ℝ), LipschitzWith A g → ∀ h : ℝ, 0 < h →
      ∀ᵐ q : Ω × S ∂P.prod Q,
        (∀ y, BddAbove (range fun x => B q.2 x + g x + k h q.1 x y)) ∧
          Continuous (forward (k h q.1) fun x => B q.2 x + g x)

/-- **U6, first part.** Both hold for continuous kernels in a quadratic strip. No law of the
output is used, so this applies to the steps of an evolution and to transposed steps. -/
def StepTailTarget : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ → Ω → ℝ → ℝ → ℝ) (V : ℝ≥0), (∀ h : ℝ, 0 < h → Measurable (k h)) →
    (∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))) → QuadraticStrip P k →
    StepTail P k V ∧ OutputContinuous P k V

/-! ### Constant drifts -/

/-- Every drift is preserved: from a Brownian input of rate V with drift p, independent of the
field, the increments of the output have the law of the input. -/
def DriftKept (P : Measure Ω) (K : Ω → Field) (V : ℝ≥0) : Prop :=
  ∀ h p : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q V B →
    IdentDistrib (fun (q : Ω × S) y => forward (step h (K q.1)) (fun x => B q.2 x + p * x) y -
      forward (step h (K q.1)) (fun x => B q.2 x + p * x) 0) (fun s y => B s y + p * y)
      (P.prod Q) Q

/-- The current at every site x over a time h is integrable with mean h j(p), for one function
j of the drift with j(0) = 0. -/
def CurrentLinear (P : Measure Ω) (K : Ω → Field) (V : ℝ≥0) : Prop :=
  ∃ j : ℝ → ℝ, j 0 = 0 ∧ ∀ h p x : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S)
    [IsProbabilityMeasure Q] (B : S → ℝ → ℝ), LineBrownian Q V B →
    Integrable (fun q : Ω × S => forward (step h (K q.1)) (fun z => B q.2 z + p * z) x -
      (B q.2 x + p * x)) (P.prod Q) ∧
    ∫ q : Ω × S, (forward (step h (K q.1)) (fun z => B q.2 z + p * z) x -
      (B q.2 x + p * x)) ∂P.prod Q = h * j p

/-- **U6, second part**, the first half of L:goe-drift: an evolution of positive rate preserves
every drift, and its mean current is h j(p) with j(0) = 0. -/
def DriftTarget : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field)
    (V : ℝ≥0), 0 < V → Evolution P K V → DriftKept P K V ∧ CurrentLinear P K V

end TetrominoDeposition.Goe
