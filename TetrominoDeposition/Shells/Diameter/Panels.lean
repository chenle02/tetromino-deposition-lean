/-
Le Chen. Line inputs at one bin and one confined gain test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ordinary panel cuts all use the same side. An endpoint of the
full interval may leave a zero-duration final piece. -/
def panel (a t : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none (before a) (before (a+t))

/-- The single-bin penalty of, with its exponential tail written as a uniform exponential moment.
The error Z can be read in this interval. There is no input about a list of panels. -/
def Bins (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ τ C t₁ : ℝ, 0 < τ ∧ 0 < C ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
      ∃ Z : AxisZ → ℝ, Measurable Z ∧ (Region.mk a (a+t) univ).Local Z ∧
        Integrable (fun X => Real.exp (τ*Z X)) (P.map f) ∧
        (∫ X, Real.exp (τ*Z X) ∂P.map f) ≤ C ∧
        ∀ᵐ ω ∂P, 0 ≤ Z (f ω) ∧
          ∀ p : History, panel a t (f ω) p → (p.start:ℝ) ∈ Ico z (z + S.W t) →
            |(p.displacement:ℝ)| / (2*S.W t) - Z (f ω) ≤ p.cost v / S.B t

/-- Every pair in the inner band must connect within the outer one. -/
def Gain (S : Scales) (v a t z A H D : ℝ) (X : AxisZ) : Prop :=
  ∀ i ∈ siteWindow z (A*S.W t), ∀ y ∈ siteWindow z (A*S.W t),
    ∃ p : History, panel a t X p ∧ p.start = i ∧ p.finish = y ∧
      p.Confined none (siteWindow z (D*S.W t)) ∧ p.cost v ≤ -(H*S.B t)

/-- Only event 1 of the forcing proposition. The lower probability
and radius work at every centre and deterministic translate. -/
def ConfinedGain (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ A H : ℝ, 0 < A → 0 < H → ∃ D p t₁ : ℝ, A < D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
      let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
      ∃ E : Set AxisZ, Reads (Gain S v a t z A H D) E ∧
        R.Local (fun X => X ∈ E) ∧ R.Increasing E ∧ p ≤ μ.real E

end TetrominoDeposition.Shells.Diameter
