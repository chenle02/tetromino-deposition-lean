/-
Le Chen. Conclusions of unit C10 of plan (c) that unit D8 uses, statement only: L:mix-a52 in
the power case and L:mix-a53, with constants common to all fractions 0 < α ≤ 1. This file
belongs to the owner of C10. The film is a pair of independent copies of the clocks, one on
each side of time zero, and every probability is for its law. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Shells.Diameter.Bounds
public import TetrominoDeposition.Shells.Selected.Loss

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Shells

/-- Two independent copies of the clocks, for the negative and the positive times. -/
def film {S : Type*} [MeasurableSpace S] (X : Diagram S) : S × S → AxisZ :=
  Prod.map (Cell.stored X.N X.B) (Cell.stored X.N X.B)

/-- The law of the film. -/
def filmLaw {S : Type*} [MeasurableSpace S] (X : Diagram S) : Measure AxisZ :=
  (X.law.prod X.law).map (film X)

/-- **L:mix-a52**, power case, with s = T^(1-κ). A physical duration is a sticky one divided by α,
and a score counts launches, so a tolerance A of the book is A / d here. For any list, of starts
with free ends or of whole pairs, and for any prices independent of the clocks: the maximum
falls into a given interval of length A_s, and two contenders at tolerance A_s are more than
T^(-c) A_T² apart at some layer, each with probability at most C T^(-c). -/
def UniformDiameter.{v} : Prop :=
  ∀ p K κ : ℝ, 1 ≤ p → 1 ≤ K → κ ∈ Ioo (0:ℝ) (1/2) →
    ∃ c C T₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T A As a : ℝ), T₀ ≤ T →
        IsScale X T A → IsScale X (T ^ (1-κ)) As →
          ∀ (m : ℕ) (l : Diameter.Layout m), l.fits (T ^ p) (K * A ^ 2) →
            Diameter.Uniform (filmLaw X) (C * T ^ (-c))
              (Diameter.Hits a (T / X.α) (As / X.d) l) ∧
            Diameter.Uniform (filmLaw X) (C * T ^ (-c))
              (Diameter.Wide a (T / X.α) (As / X.d) (T ^ (-c) * A ^ 2) l)

/-- **L:mix-a53.** The mean of the free score from zero over the duration t is below t g by an
amount between c A and C A. From any nonempty interval of starts of diameter at most d₀ A² the
least cost L over (a, a+t] has the exponential moment exp(-c) at -rate / A. L is measurable and
depends on that slab alone. The cost is attained for almost every point of the space of the two
copies, not of their law: a set of full measure for the law reads countably many times only, so it
also contains films whose launches pile up and that have no path at all. -/
def UniformLoss.{v} : Prop :=
  ∃ c C d₀ rate t₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < d₀ ∧ 0 < rate ∧ 1 ≤ t₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₀ ≤ t → IsScale X t A →
      (c * A ≤ t * X.speed 0 - ∫ ω, X.score 0 t 0 0 ω ∂X.law ∧
        t * X.speed 0 - ∫ ω, X.score 0 t 0 0 ω ∂X.law ≤ C * A) ∧
      ∀ a : ℝ, 0 ≤ a → ∀ J : Set ℤ, Selected.Short J (d₀ * A ^ 2) →
        ∃ L : AxisZ → ℝ, Measurable L ∧ (Diameter.Region.mk a (a + t / X.α) univ).Local L ∧
          (∀ᵐ ω ∂X.law.prod X.law,
            LeastCost (fun p => Diameter.slab a (t / X.α) (film X ω) p ∧ p.start ∈ J)
              (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0) ↑(L (film X ω))) ∧
          Integrable (fun Y => Real.exp (-rate * (X.d * L Y) / A)) (filmLaw X) ∧
          ∫ Y, Real.exp (-rate * (X.d * L Y) / A) ∂filmLaw X ≤ Real.exp (-c)

end TetrominoDeposition.Mix
