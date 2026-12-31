/-
Le Chen. P:sh-chord, one strict chord: the least envelope constant and moments on small sets,
for the marks of a jar and a tilt centred at m. Statement only. Book, Chapter 20 ("initial
finiteness"), for P:power-chord (Chapter 14). For the single cell: `Cell.SmallSetMoment` and
`Cell.LeastEnvelope`. Physical units.
-/
module

public import TetrominoDeposition.Sh.TrackTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

/-- `Cell.SmallSetMoment` for a convex v that need not be even. -/
def SlopeMoment.{w} : Prop :=
  ∀ H : TailParameters, H.Valid → ∀ v : ℝ → ℝ, ConvexOn ℝ univ v →
    ∀ a w s q : ℝ, 0 < a → |w| < a → 1 ≤ s → 8 ≤ q →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ), AEMeasurable X P → admits P X H v a w s q →
      momentAt P X H v a w s q

/-- `Cell.LeastEnvelope` for any marks with interacting mass and any centre m. The least constant
exists, and serves every duration, tilt and site. No bound as H.ζ goes to zero is asserted. -/
def MarkEnvelope.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      ∀ (m : ℝ) (H : TailParameters), H.Valid → ∀ a q : ℝ, 0 < a → 8 ≤ q →
        ∃ k, IsLeast (markUsable P N B m H a q) k ∧
          ∀ t : Time, 1 ≤ (t:ℝ) → ∀ w : ℝ, |w| < a → ∀ z : ℤ,
            momentAt P (markError P N B m t w z) { H with K := k }
              (centred (velocity P N B) m) a w t q

/-- **The envelope for a jar.** -/
def EnvelopeForJar.{w} : Prop := SlopeMoment.{w} ∧ MarkEnvelope.{w}

end TetrominoDeposition.Sh.Link
