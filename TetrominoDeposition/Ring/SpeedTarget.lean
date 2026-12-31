/-
Le Chen. The two speeds at fixed width. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.ModelTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

abbrev wordLaw (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ) :=
  Measure.pi fun _ : Fin n => letterLaw L μ

def expectedHeight (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ) : ℝ :=
  ∫ u, run (List.ofFn u) 0 0 ∂wordLaw L μ n

/-- Auxiliary speed per launch, independent of any realization. -/
def launchSpeed (L : ℕ) [NeZero L] (μ : Measure Mark) : ℝ :=
  sSup (range fun m : ℕ => expectedHeight L μ (m+1) / ((m+1 : ℕ) : ℝ))

/-- The supremum uses positive integer Poisson times. -/
def ringSpeed (P : Measure Ω) (H : Time → Ω → Surface L) : ℝ :=
  sSup (range fun m : ℕ =>
    (∫ ω, H ((m+1 : ℕ) : Time) ω 0 ∂P) / ((m+1 : ℕ) : ℝ))

/-- One full event for all sites and convergence in mean absolute error
at each site. The parameter ranges over all nonnegative times or counts. -/
def ColumnsLimit {ι : Type} [Preorder ι] (P : Measure Ω)
    (H : ι → Ω → Surface L) (scale : ι → ℝ) (v : ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ x, Tendsto (fun t => H t ω x / scale t) atTop (𝓝 v)) ∧
  ∀ x, (∀ t, Integrable (fun ω => H t ω x / scale t) P) ∧
    Tendsto (fun t => ∫ ω, |H t ω x / scale t - v| ∂P) atTop (𝓝 0)

/-- The same v works for every IID stream of letters and for every reader
that realizes the model and clocks law. No interacting mass is required. -/
def FixedSpeeds.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    let v := (L : ℝ) * launchSpeed L μ
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P],
      (∀ Z, IID P (letterLaw L μ) Z →
        let H := fun n ω => height (Z ω) n
        ColumnsLimit P H (fun n => (n : ℝ) / L) v ∧
        ColumnsLimit P H (fun n => (n : ℝ)) (v / L)) ∧
      ∀ N B (A : SiteCounts L → ℕ → ZMod L), Inputs μ P N B → ClockLaw μ P N B A →
        let C := sites L ∘ N
        let K := total ∘ C
        let Z := fun ω k => (A (C ω) k,B ω (0,k))
        let H := fun t ω => height (Z ω) (K ω t)
        ringSpeed P H = v ∧ ColumnsLimit P H (fun t => (t : ℝ)) v

end TetrominoDeposition.Ring
