/-
Le Chen. T:sh-order, P:sh-chord U1, unit A5. From medians to speed, at a general centre.
Statement only. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.TrackTarget
public import TetrominoDeposition.Cell.ScaleTrackingTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

/-- L:power-centre. For a fixed law, centre and margin data, the same
constant works for all large H. Both cutoffs precede the clock space.
The height scale is unrestricted. -/
def MarkMeanTail.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ m₀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
        let A := base H
        let q := momentOrder H
        ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
          ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts) (J : Ω → Marks), Inputs μ P N J →
            let g := centred (velocity P N J) m₀
            Margin g a κ c →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
              let h := powers H K ζ
              K ∈ markUsable P N J m₀ h a q →
              ∀ u : ℝ, |u| < a →
                let S := heightScale h g a u T 1
                let F := scoreFromZero N J .output (m₀+u) 0 T
                let m := ∫ ω, F ω ∂P
                Integrable F P ∧ Integrable (fun ω => (F ω - m)^4) P ∧
                (∫ ω, (F ω - m)^4 ∂P) ≤ (C*A⁻¹*S)^4 ∧
                ∀ x : ℝ, 0 < x →
                  x*(P.real {ω | x < |F ω - m|})^(1/q)/envelope h g a u T x ≤
                    C*A^(-1+h.ε)

/-- L:power-join-deficit. Use the same physical tilt for the two
durations T and L. One extension fraction works for all large H. -/
def MarkJoinDeficit.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ m₀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ᶠ H : ℕ in atTop,
        let q := momentOrder H
        ∀ᶠ X : ℝ in atTop, ∀ T L : Time, (T:ℝ) = X → (L:ℝ) = (2-η)*X →
          ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts) (J : Ω → Marks), Inputs μ P N J →
            let g := centred (velocity P N J) m₀
            Margin g a κ c →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
              let h := powers H K ζ
              K ∈ markUsable P N J m₀ h a q →
              ∀ u : ℝ, |u| < a →
                let F := scoreFromZero N J .output (m₀+u) 0
                let D := fun t : Time => (t:ℝ)*g u - ∫ ω, F t ω ∂P
                2*D T ≤ D L + heightScale h g a u T 1/20

/-- Iterated bound in the proof of P:power-chord. -/
def MarkBiasBound.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ m₀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ →
      ∀ᶠ H : ℕ in atTop,
        let q := momentOrder H
        ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
          ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts) (J : Ω → Marks), Inputs μ P N J →
            let g := centred (velocity P N J) m₀
            Margin g a κ c →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
              let h := powers H K ζ
              K ∈ markUsable P N J m₀ h a q →
              ∀ u : ℝ, |u| < a →
                let F := scoreFromZero N J .output (m₀+u) 0 T
                (T:ℝ)*g u - (∫ ω, F ω ∂P) ≤ heightScale h g a u T 1/10

/-- **A5.** The three physical estimates and the strict chord in normalized units, with its
original order of quantifiers. -/
def Centring.{w} : Prop :=
  MarkMeanTail.{w} ∧ MarkJoinDeficit.{w} ∧ MarkBiasBound.{w} ∧ ChordStrict.{w}

end TetrominoDeposition.Sh.Link
