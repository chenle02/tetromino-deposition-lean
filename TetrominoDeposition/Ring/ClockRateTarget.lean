/-
Le Chen. Count and Poisson contributions to the variance rate. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.RateTarget
public import Mathlib.Probability.CondVar

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]

def ClockRates (P : Measure Ω) (Z : Ω → Stream L) (N : Time → Ω → ℕ) (γ σ₂ : ℝ) : Prop :=
  let F := fun t ω => originColumn Z (N t ω) ω
  let M := fun t => MeasurableSpace.comap (N t) inferInstance
  (∀ t, MemLp (F t) 2 P) ∧
  Tendsto (fun t : Time => (∫ ω, condVar (M t) (F t) P ω ∂P) / (t:ℝ))
    atTop (𝓝 ((L:ℝ)*σ₂)) ∧
  Tendsto (fun t : Time => variance (P[F t | M t]) P / (t:ℝ))
    atTop (𝓝 ((L:ℝ)*γ^2)) ∧
  Tendsto (fun t : Time => variance (F t) P / (t:ℝ))
    atTop (𝓝 ((L:ℝ)*(σ₂ + γ^2)))

/-- The same σ₂ for the deterministic counts and the conditional variance
at Poisson times. Only independence at each observation time is needed. -/
def HeightRates.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    0 < interactionMass μ →
      let γ := launchSpeed L μ
      meanArea μ / (L:ℝ) ≤ γ ∧
      meanWidth μ ^ 2 / (L:ℝ) ≤ meanArea μ ^ 2 / (L:ℝ) ∧
      meanArea μ ^ 2 / (L:ℝ) ≤ (L:ℝ) * γ^2 ∧
      ∃ σ₂ C : ℝ, 0 ≤ σ₂ ∧ 0 ≤ C ∧
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
          (Z : S → Stream L), IID P (letterLaw L μ) Z →
          CountRate P Z γ σ₂ C ∧
          ∀ N : Time → S → ℕ, (∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧
            HasLaw (N t) (poissonMeasure (L*t)) P) → ClockRates P Z N γ σ₂

/-- The actual site clocks and any reader satisfying the A1 specification.
Here γ is defined directly from the supremum over positive Poisson times. -/
def RingHeightRates.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    0 < interactionMass μ →
    ∃ σ₂ C : ℝ, 0 ≤ σ₂ ∧ 0 ≤ C ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Marks) (A : SiteCounts L → ℕ → ZMod L),
        Inputs μ P N B → ClockLaw μ P N B A →
          let R := sites L ∘ N
          let K := fun t ω => total (R ω) t
          let Z := fun ω k => (A (R ω) k,B ω (0,k))
          let H := fun t ω => height (Z ω) (K t ω)
          let γ := ringSpeed P H / L
          γ = launchSpeed L μ ∧ CountRate P Z γ σ₂ C ∧ ClockRates P Z K γ σ₂

end TetrominoDeposition.Ring
