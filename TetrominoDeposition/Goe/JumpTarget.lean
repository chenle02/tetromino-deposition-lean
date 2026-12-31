/-
Le Chen. T:goe-flat, statements only: the comparison of one short step of two random kernels.
L:goe-gap (the relative level) and L:goe-step (error h^(11/10) in a single output test), for two
abstract kernels. No deposition model occurs here. Book, Chapter 18.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Support

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Goe

/-! ### The input and the action -/

/-- B is a Brownian motion on the whole line of variance rate two, zero at zero, with every
path continuous. -/
structure TwoSidedMotion {S : Type} [MeasurableSpace S] (Q : Measure S) (B : S → ℝ → ℝ) :
    Prop where
  measurable : Measurable B
  continuous : ∀ σ, Continuous (B σ)
  pinned : ∀ σ, B σ 0 = 0
  independent : HasIndepIncrements (fun (x : ℝ) σ => B σ x) Q
  gaussian : ∀ x y : ℝ, x ≤ y →
    HasLaw (fun σ => B σ y - B σ x) (gaussianReal 0 (2 * (y - x).toNNReal)) Q

/-- The output of the kernel k from the input H, computed on the input window W. The first
argument of k is the input site and the second the output site. -/
def windowOutput (k : ℝ → ℝ → ℝ) (W : Set ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ := ⨆ x : W, H x + k x y

/-- The forward action, with the maximum over the whole line. -/
def fullOutput (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ := ⨆ x : ℝ, H x + k x y

/-- The reverse action, a minimum over the output site. -/
def reverseInput (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := ⨅ y : ℝ, H y - k x y

/-! ### The hypotheses on one kernel

K h is the random kernel of duration h, for 0 < h ≤ 1. The input B lives on a second space, so
it is independent of the kernel. All constants are chosen before h, the drift and the sites. -/

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]

/-- The kernel is continuous, and its law is invariant under translation of space. -/
structure SpatialKernel (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) : Prop where
  measurable : ∀ h : ℝ, 0 < h → h ≤ 1 → Measurable (K h)
  continuous : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ω, Continuous (uncurry (K h ω))
  translation : ∀ h b : ℝ, 0 < h → h ≤ 1 →
    IdentDistrib (fun ω x y => K h ω (x + b) (y + b)) (K h) P P

/-- For drifts θ with |θ| ≤ A and up to m output intervals of lengths at most M r, r = h^(2/3),
whose enlargements by R r on both sides are disjoint: the outputs agree as functions with those
computed on the enlarged windows from independent copies, off an event of probability at most
C (M + 1) exp(-c R^c). The kernel and its copies are independent of the input. The coupling may
depend on the configuration and on the drift. -/
def LocalAgreement (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) (Q : Measure S) (B : S → ℝ → ℝ)
    (m : ℕ) (A : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h θ M R : ℝ, 0 < h → h ≤ 1 → |θ| ≤ A → 1 ≤ M → 1 ≤ R →
    ∀ (n : ℕ) (a b : Fin n → ℝ), n ≤ m →
      (∀ i, a i ≤ b i ∧ b i - a i ≤ M * h ^ (2 / 3 : ℝ)) →
      let W := fun i => Icc (a i - R * h ^ (2 / 3 : ℝ)) (b i + R * h ^ (2 / 3 : ℝ))
      (Pairwise fun i j => Disjoint (W i) (W j)) →
      ∃ (T : Type) (_ : MeasurableSpace T) (U : Measure T) (_ : IsProbabilityMeasure U)
        (k : T → ℝ → ℝ → ℝ) (copy : Fin n → T → ℝ → ℝ → ℝ),
        (∀ τ, Continuous (uncurry (k τ))) ∧ (∀ i τ, Continuous (uncurry (copy i τ))) ∧
        IdentDistrib k (K h) U P ∧ (∀ i, IdentDistrib (copy i) (K h) U P) ∧
        iIndepFun copy U ∧
        (U.prod Q) {p | ¬ ∀ i, ∀ y ∈ Icc (a i) (b i),
            fullOutput (k p.1) (fun x => B p.2 x + θ * x) y =
              windowOutput (copy i p.1) (W i) (fun x => B p.2 x + θ * x) y}
          ≤ ENNReal.ofReal (C * (M + 1) * Real.exp (-(c * R ^ c)))

/-- The second moments: for |θ| ≤ 1 and an input window that contains [x - r, x + r], the full
and the restricted current at x have L² norm at most C h^(1/3). -/
def CurrentMoments (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) (Q : Measure S) (B : S → ℝ → ℝ) :
    Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h θ x : ℝ, 0 < h → h ≤ 1 → |θ| ≤ 1 →
    eLpNorm (fun p : Ω × S => fullOutput (K h p.1) (fun z => B p.2 z + θ * z) x -
      (B p.2 x + θ * x)) 2 (P.prod Q) ≤ ENNReal.ofReal (C * h ^ (1 / 3 : ℝ)) ∧
    ∀ a b : ℝ, a ≤ x - h ^ (2 / 3 : ℝ) → x + h ^ (2 / 3 : ℝ) ≤ b →
      eLpNorm (fun p : Ω × S => windowOutput (K h p.1) (Icc a b) (fun z => B p.2 z + θ * z) x -
        (B p.2 x + θ * x)) 2 (P.prod Q) ≤ ENNReal.ofReal (C * h ^ (1 / 3 : ℝ))

/-- The three hypotheses of the book for comparing two evolutions, Chapter 18. -/
structure ShortEvolution (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) (Q : Measure S)
    (B : S → ℝ → ℝ) : Prop where
  kernel : SpatialKernel P K
  /-- Almost surely the maxima are finite and the output is continuous. -/
  output : ∀ h θ : ℝ, 0 < h → h ≤ 1 → |θ| ≤ 1 → ∀ᵐ p : Ω × S ∂P.prod Q,
    (∀ y, BddAbove (range fun x => B p.2 x + θ * x + K h p.1 x y)) ∧
      Continuous (fullOutput (K h p.1) fun x => B p.2 x + θ * x)
  /-- Hypothesis 1, the mean current. -/
  mean : ∀ h θ x : ℝ, 0 < h → h ≤ 1 → |θ| ≤ 1 →
    ∫ p : Ω × S, (fullOutput (K h p.1) (fun z => B p.2 z + θ * z) x - (B p.2 x + θ * x))
      ∂P.prod Q = h * θ ^ 2 / 4
  /-- Hypothesis 1, zero drift: the output increments have the law of the input. -/
  stationary : ∀ h : ℝ, 0 < h → h ≤ 1 →
    IdentDistrib (fun (p : Ω × S) y => fullOutput (K h p.1) (B p.2) y -
      fullOutput (K h p.1) (B p.2) 0) B (P.prod Q) Q
  /-- Hypothesis 2. -/
  moments : CurrentMoments P K Q B
  /-- Hypothesis 3. -/
  agreement : LocalAgreement P K Q B 3 1

/-- Property 2 of the book, Chapter 18, first part, for the forward action: on an output interval
of length u^(2/3) the maxima are attained, and the current and the displacement of every
maximizer are at most C u^(1/3) ξ^k and C u^(2/3) ξ^k, off probability C exp(-ξ). -/
def ConfinedMaxima (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) (Q : Measure S) (B : S → ℝ → ℝ) :
    Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ u a ξ : ℝ, 0 < u → u ≤ 1 → 1 ≤ ξ →
    (P.prod Q) {p | ¬ ∀ y ∈ Icc a (a + u ^ (2 / 3 : ℝ)),
        (∃ x, IsMaxOn (fun x => B p.2 x + K u p.1 x y) univ x) ∧
        |fullOutput (K u p.1) (B p.2) y - B p.2 y| ≤ C * u ^ (1 / 3 : ℝ) * ξ ^ k ∧
        ∀ x, IsMaxOn (fun x => B p.2 x + K u p.1 x y) univ x →
          |x - y| ≤ C * u ^ (2 / 3 : ℝ) * ξ ^ k}
      ≤ ENNReal.ofReal (C * Real.exp (-ξ))

/-- The transposed kernel. The reverse action of k on H is minus the forward action of the
transposed kernel on -H, and -B has the law of B. -/
def transposed (K : ℝ → Ω → ℝ → ℝ → ℝ) : ℝ → Ω → ℝ → ℝ → ℝ := fun h ω x y => K h ω y x

/-- The stationary pair can be drawn from its output: a Brownian input with its forward output
has the law of the reverse input of a Brownian profile with that profile. Both pairs are taken
up to a common constant, by setting the input to zero at zero. -/
def ReversiblePair (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) (Q : Measure S) (B : S → ℝ → ℝ) :
    Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → IdentDistrib
    (fun p : Ω × S => (B p.2, fullOutput (K h p.1) (B p.2)))
    (fun p : Ω × S => (fun x => reverseInput (K h p.1) (B p.2) x - reverseInput (K h p.1) (B p.2) 0,
      fun y => B p.2 y - reverseInput (K h p.1) (B p.2) 0)) (P.prod Q) (P.prod Q)

/-! ### L:goe-gap -/

variable {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The input on [a,z] and the output on [z + h^(3/5), e], for the zero-drift input that is
zero at z. The level of the output is kept. -/
def separatedPair (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (h a z e : ℝ) (p : Ω × S) :
    (Icc a z → ℝ) × (Icc (z + h ^ (3 / 5 : ℝ)) e → ℝ) :=
  (fun x => B p.2 x - B p.2 z, fun y => fullOutput (K h p.1) (fun x => B p.2 x - B p.2 z) y)

/-- The conclusion of L:goe-gap: for intervals in [-h^(-A), h^(-A)] the two laws of the separated
pair differ by at most C_N h^N on every measurable set, for every N. -/
def RelativeLevel (P₁ : Measure Ω₁) (K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ) (P₂ : Measure Ω₂)
    (K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ) (Q : Measure S) (B : S → ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ h a z e : ℝ, 0 < h → h ≤ 1 →
    -h ^ (-A) ≤ a → a ≤ z → z + h ^ (3 / 5 : ℝ) ≤ e → e ≤ h ^ (-A) →
    ∀ E : Set ((Icc a z → ℝ) × (Icc (z + h ^ (3 / 5 : ℝ)) e → ℝ)), MeasurableSet E →
      |(P₁.prod Q).real {p | separatedPair K₁ B h a z e p ∈ E} -
        (P₂.prod Q).real {p | separatedPair K₂ B h a z e p ∈ E}| ≤ C * h ^ N

/-- **L:goe-gap** for two abstract kernels. -/
def RelativeLevelTarget : Prop :=
  ∀ (Ω₁ Ω₂ S : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (Q : Measure S) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q]
    (K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ) (K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ),
    TwoSidedMotion Q B → ShortEvolution P₁ K₁ Q B → ShortEvolution P₂ K₂ Q B →
    ∀ A : ℝ, 0 < A → RelativeLevel P₁ K₁ P₂ K₂ Q B A

/-! ### L:goe-step -/

variable {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- The product of the two tests. The input is B + ζ. The first test reads it at the sites
x_i + δ. The second reads at zero the output of three independent steps: the kernel K₂ for the
time s, then the middle kernel K for the time h, then the kernel K₁ for the time t. The point is
((ζ,δ), ((ω₁, ω, ω₂), σ)). -/
def testProduct (K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ) (K : ℝ → Ω₀ → ℝ → ℝ → ℝ) (K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ)
    (B : S → ℝ → ℝ) (ψ : ℝ → ℝ) {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (x : Fin m → ℚ) (s h t : ℝ)
    (q : (ℝ × ℝ) × (Ω₁ × Ω₀ × Ω₂) × S) : ℝ :=
  φ (fun i => B q.2.2 (x i + q.1.2) + q.1.1) *
    ψ (fullOutput (K₁ t q.2.1.1) (fullOutput (K h q.2.1.2.1)
      (fullOutput (K₂ s q.2.1.2.2) fun z => B q.2.2 z + q.1.1)) 0)

/-- Lebesgue measure for the level ζ, the uniform law on [0,1/j] for the shift δ, and the
product law for the three kernels and the input. -/
def testMeasure (P₁ : Measure Ω₁) (P : Measure Ω₀) (P₂ : Measure Ω₂) (Q : Measure S) (j : ℕ) :
    Measure ((ℝ × ℝ) × (Ω₁ × Ω₀ × Ω₂) × S) :=
  (volume.prod ((j : ENNReal) • volume.restrict (Icc (0 : ℝ) (1 / j)))).prod
    ((P₁.prod (P.prod P₂)).prod Q)

/-- The conclusion of L:goe-step, with P₁, K₁ for the candidate and P₂, K₂ for the reference:
|⟨ḡ, Q_s (P_h - Q_h) P_t f⟩| ≤ C h^(11/10) (1 + |log h|)^C, where t = 1 - s - h, uniformly for
ε ≤ s ≤ 1 - ε - h. Both pairings are integrals of integrable functions. -/
def StepComparison (P₁ : Measure Ω₁) (K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ) (P₂ : Measure Ω₂)
    (K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ) (Q : Measure S) (B : S → ℝ → ℝ) : Prop :=
  ∀ (ψ : ℝ → ℝ) (m : ℕ) (φ : (Fin m → ℝ) → ℝ) (x : Fin m → ℚ) (j : ℕ) (ε : ℝ),
    1 ≤ m → 1 ≤ j → 0 < ε → ε < 1 / 2 →
    (∃ L : ℝ≥0, LipschitzWith L ψ) → HasCompactSupport ψ →
    (∃ L : ℝ≥0, LipschitzWith L φ) → HasCompactSupport φ →
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h s : ℝ, 0 < h → h ≤ h₀ → ε ≤ s → s ≤ 1 - ε - h →
      Integrable (testProduct K₁ K₁ K₂ B ψ φ x s h (1 - s - h)) (testMeasure P₁ P₁ P₂ Q j) ∧
      Integrable (testProduct K₁ K₂ K₂ B ψ φ x s h (1 - s - h)) (testMeasure P₁ P₂ P₂ Q j) ∧
      |∫ q, testProduct K₁ K₁ K₂ B ψ φ x s h (1 - s - h) q ∂testMeasure P₁ P₁ P₂ Q j -
        ∫ q, testProduct K₁ K₂ K₂ B ψ φ x s h (1 - s - h) q ∂testMeasure P₁ P₂ P₂ Q j| ≤
        C * h ^ (11 / 10 : ℝ) * (1 + |Real.log h|) ^ C

/-- What L:goe-step uses besides the relative level: both kernels preserve zero-drift Brownian
increments, the forward action of the first and the reverse action of the second are local, and
the stationary pair of the second can be drawn from its output. -/
structure StepHypotheses (P₁ : Measure Ω₁) (K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ) (P₂ : Measure Ω₂)
    (K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ) (Q : Measure S) (B : S → ℝ → ℝ) : Prop where
  first : ShortEvolution P₁ K₁ Q B
  second : ShortEvolution P₂ K₂ Q B
  confined : ConfinedMaxima P₁ K₁ Q B
  confinedReverse : ConfinedMaxima P₂ (transposed K₂) Q B
  agreementReverse : LocalAgreement P₂ (transposed K₂) Q B 2 0
  pair : ReversiblePair P₂ K₂ Q B

/-- **L:goe-step** for two abstract kernels, with the conclusion of L:goe-gap at A = 1 as a
hypothesis. -/
def StepFromLevelTarget : Prop :=
  ∀ (Ω₁ Ω₂ S : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (Q : Measure S) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q]
    (K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ) (K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ),
    TwoSidedMotion Q B → StepHypotheses P₁ K₁ P₂ K₂ Q B →
    RelativeLevel P₁ K₁ P₂ K₂ Q B 1 → StepComparison P₁ K₁ P₂ K₂ Q B

/-- **The comparison step.** Both lemmas together. -/
def StepTarget : Prop :=
  ∀ (Ω₁ Ω₂ S : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (Q : Measure S) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q]
    (K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ) (K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ),
    TwoSidedMotion Q B → StepHypotheses P₁ K₁ P₂ K₂ Q B → StepComparison P₁ K₁ P₂ K₂ Q B

end TetrominoDeposition.Goe
