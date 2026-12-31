/-
Le Chen. P:sh-chord, one strict chord, step 2, conclusion: prescribed sites and many
terminals, for the marks of a jar and a tilt centred at m. Statement only. Book, Chapter 20,
for L:power-prescribed and L:power-many (Chapter 14). For the single cell:
`Cell.PrescribedAndMany`. Physical units.
-/
module

public import TetrominoDeposition.Sh.TrackTarget
public import TetrominoDeposition.Sh.RunTarget
public import TetrominoDeposition.Cell.PrescribedTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω]

/-- No route from x to y over (t,t+s] has weight k with k + m(x - y) at least c. -/
def tiltMissed (N : Ω → Counts) (B : Ω → Marks) (m : ℝ) (t s : Time) (x y : ℤ) (c : ℝ) : Set Ω :=
  {ω | ¬ ∃ k ∈ weightsAt (N ω) (B ω) t (t+s) x y, c ≤ (k:ℝ) + m*((x:ℝ)-y)}

/-- L:power-prescribed for a jar. Both ends of the interval of slopes stay below λ, and the
rate grows quadratically beyond both. The cutoff is uniform in the tail parameters. -/
def MarkPrescribed.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      ∀ m : ℝ, let v := centred (velocity P N B) m
      ∀ a ν c q : ℝ, 0 < a → 0 < c → 8 ≤ q → ν < chordClock μ → Margin v a ν c →
        ∀ᶠ T : ℝ in atTop,
          ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
            H.K ∈ markUsable P N B m H a q →
            ∀ (t s : Time) (w e E : ℝ),
              |w| < a → T^(-(3:ℝ)/1000) ≤ edgeDist a w →
              T^((89:ℝ)/100) ≤ (s:ℝ) → (s:ℝ) ≤ 3*T →
              T^((44:ℝ)/100) ≤ e → e ≤ T^((51:ℝ)/100) →
              0 ≤ E → E ≤ T^((51:ℝ)/100) → E ≤ T^((5:ℝ)/1000)*e →
              ∀ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ E →
                let F := tiltMissed N B m t s x y (bestValue v a s ((x:ℝ)-y) - 54*e)
                NullMeasurableSet F P ∧
                  P.real F ≤ 4000*(pieceBound H v a w s e E)^q + T^(-10*q)

/-- L:power-many for a jar: all incoming scores on one deterministic interval of sites. -/
def MarkMany.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      ∀ m : ℝ, let v := centred (velocity P N B) m
      ∀ a ν c q : ℝ, 0 < a → 0 < c → 8 ≤ q → ν < chordClock μ → Margin v a ν c →
        ∀ᶠ T : ℝ in atTop,
          ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
            H.K ∈ markUsable P N B m H a q →
            ∀ (t s : Time) (w e : ℝ),
              |w| < a → T^(-(3:ℝ)/1000) ≤ edgeDist a w →
              T^((96:ℝ)/100) ≤ (s:ℝ) → (s:ℝ) ≤ 2*T →
              T^((48:ℝ)/100) ≤ e → e ≤ T^((51:ℝ)/100) →
              ∀ X : ℝ,
                let W : Window := ⟨(t,t+s),le_self_add⟩
                let F := {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X + width v a s w e) ∧
                  (s:ℝ)*v w + 56*e < lineScore (N ω) (B ω) z W .output (m+w)}
                NullMeasurableSet F P ∧
                  P.real F ≤ (10000000*(envelope H v a w s e/e))^q + T^(-5*q)

/-- **Step 2, conclusion.** -/
def MarkPrescribedAndMany.{w} : Prop := MarkPrescribed.{w} ∧ MarkMany.{w}

end TetrominoDeposition.Sh.Link
