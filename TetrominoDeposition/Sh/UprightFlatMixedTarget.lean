/-
Le Chen. T:sh-order, I15a. Flat subtraction for P:sh-bar-order. Book, Chapter 20.
Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightMassTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical (Counts Clocks Time)
open Shells.Variables (Scales kappa)

universe u

/-- The full first integral of B1, in book units, with the same
age and site measure as the second integral Cuts.Data.y. -/
def x {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (d : Cuts.Data) : ℝ :=
  ∫ o, ∫ ω, priceCut N d.H d.list o ω ∂P ∂Exchange.cuts 1 d.H

/-- The full determinant of E:sh-bar-exchange-I14. Both experiments
use the same clock law. The products are of separately integrated values. -/
def Determinant (S : Scales) (ζ a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∀ l h : Ordered.Offers, l.allowed n (S.W n) a → h.allowed n (S.W n) a →
        let H := ((n : ℝ) ^ (1 + ζ)).toNNReal
        let d : Cuts.Data := ⟨n, H, a, l⟩
        let e : Cuts.Data := ⟨n, H, a, h⟩
        |x P N d * e.y P N - d.y P N * x P N e| ≤ C * (n : ℝ) ^ (-c)

/-- Real duration at width m. Only large positive m are tested. -/
def duration (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  √(m : ℝ) / kappa g (1 / √(m : ℝ))

/-- Both comparisons are back at the original sites on the same flat
sample. The reference left offer and the right offer are zero. -/
def Subtraction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (H : Time) (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) (B : ℝ) : Prop :=
  let F := fun ω i => field N H 0 i ω
  let Z := fun ω => (Gaussian.offered A hA f (F ω) - F ω 0) * (F ω (j+1) - F ω j)
  let D := xj P N H {0} (Finset.singleton_nonempty 0) (fun _ => 0) j - xj P N H A hA f j
  Integrable Z P ∧ D = (∫ ω, Z ω ∂P) ∧ |D| ≤ B

/-- The common scale, individual subtractions and summed flat bound.
The sum estimate also covers k at or below the rounded gap. -/
def Estimate (S : Scales) (g : ℝ → ℝ) (ζ a σx : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    let s := duration g m
    let n := ⌈s⌉₊
    let H := ((n : ℝ) ^ (1 + ζ)).toNNReal
    let d := ⌈(m : ℝ) * (n : ℝ) ^ (-a)⌉₊
    S.t₀ ≤ s ∧ S.W s = m ∧ (m : ℝ) ≤ S.W n ∧ S.W n ≤ 2 * m ∧
    c * (n : ℝ) ^ (2 * S.a) ≤ m ∧ (m : ℝ) ≤ C * (n : ℝ) ^ (2 * S.b) ∧
    (m : ℝ) ≤ C * n ∧ 1 ≤ d ∧ d ≤ m ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ f : ℤ → ℝ, A.sup' hA f = 0 →
        (∀ j : ℕ, d ≤ j → j < m → Subtraction P N H A hA f j (C * (n : ℝ) ^ (-σx))) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ m →
          let F := fun ω i => field N H 0 i ω
          let Z := fun ω => (Gaussian.offered A hA f (F ω) - F ω 0) * (F ω k - F ω 0)
          Integrable Z P ∧
            |∫ ω, Z ω ∂P| ≤ C * m * ((n : ℝ) ^ (-σx) + √((d : ℝ) / m))

end TetrominoDeposition.Sh.Upright.FlatSubtraction

namespace TetrominoDeposition.Sh

open Shells.Variables (Scales)
open Upright.Cuts (MassBound eta)

/-- I15a. The parameters of I14 are supplied with its determinant.
The upper bounds on a are the admissibility and late regimes of I12d. -/
def UprightFlatMixed.{u} : Prop :=
  Upright.FlatMoments.{u} → Upright.IntegratedPrice.{u} → Upright.PriceMass.{u} →
  Upright.IntegratedMeeting.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    ∀ P₅ : ℝ, MassBound.{u} S 4 (1/4) P₅ →
    ∀ ζ a : ℝ, ζ ∈ Ioo (0 : ℝ) (1/2) → 0 < a → a ≤ eta S / 4 → a ≤ eta S * ζ / 8 →
      Upright.FlatSubtraction.Determinant.{u} S ζ a →
        ∃ σx : ℝ, 0 < σx ∧ Upright.FlatSubtraction.Estimate.{u} S g ζ a σx

end TetrominoDeposition.Sh
