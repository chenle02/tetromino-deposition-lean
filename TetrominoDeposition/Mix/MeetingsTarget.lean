/-
Le Chen. Statement only: L:mix-count-meetings (E:mix-64, the best score
between two bins with both times free) and L:mix-a61 (added launches after which all good
segments near a point use a common launch), with constants common to all fractions 0 < α ≤ 1.
The clocks are the film of two independent copies, one on each side of time zero. A physical
duration is a sticky one divided by α, and a score counts launches, so a score A of the book
is A / d here. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Shells.Common.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Shells

/-- The i-th bin of ⌈A²⌉ consecutive sites. The bin with the number zero starts at z. -/
def scoreBin (A : ℝ) (z i : ℤ) : Set ℤ := Ico (z + i * ⌈A ^ 2⌉) (z + (i + 1) * ⌈A ^ 2⌉)

/-- A path from the bin i to the bin j inside the physical time band [a, a + t]. Both times are
free, with either layer at each, and the duration may be zero. -/
def FreeSegment (a t A : ℝ) (z i j : ℤ) (Y : AxisZ) (p : History) : Prop :=
  p.Valid Y none ∧ before a ≤ p.first ∧ p.last ≤ after (a + t) ∧
    p.start ∈ scoreBin A z i ∧ p.finish ∈ scoreBin A z j

/-- **L:mix-count-meetings**, E:mix-64. Z is the largest exp(rate U) over the paths from the bin i
to the bin j in a band of sticky duration s, where U is the centred score divided by A. It is 0 when
there is no path. One rate, one decay c, one factor F and one first age serve all fractions, time
bands and bins. Z is measurable and reads its band only. -/
def UniformFreeScores.{v} : Prop :=
  ∃ rate c F s₀ : ℝ, 0 < rate ∧ 0 < c ∧ 0 < F ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      let v := Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0
      ∀ (a : ℝ) (z i j : ℤ), ∃ Z : AxisZ → ℝ, Measurable Z ∧
        (Diameter.Region.mk a (a + s / X.α) univ).Local Z ∧ (∀ Y, 0 ≤ Z Y) ∧
        (∀ᵐ ω ∂X.law.prod X.law, IsGreatest
          (insert 0 ((fun p : History => Real.exp (rate * (X.d * p.centered v / A))) ''
            {p | FreeSegment a (s / X.α) A z i j (film X ω) p})) (Z (film X ω))) ∧
        Integrable Z (filmLaw X) ∧ ∫ Y, Z Y ∂filmLaw X ≤ F * Real.exp (-(c * |(i:ℝ) - j|))

/-- **L:mix-a61.** The reader of a band and the rules for the added launches come first. For each m
and each error ξ the bound K and the first age r₀ are common to all fractions. K bounds the score
level L in units of A, and the density of the output. The band has the sticky duration b ≤ r / 2,
the additions lie within A² of y, and the level h may depend on the place (u, y).
`Shells.Common.Change` is the statement for one place: the local input test G of probability at
least 1 - ξ, the kernel, its density, and the three requirements, which hold together with
conditional probability at least 1/2. Its arguments are the physical duration of the rectangle, the
score unit A / d and the width A². -/
def UniformSharedLaunch.{v} : Prop :=
  ∃ (read : Insertion.Reader)
    (k : ∀ (S : Type v) [MeasurableSpace S], Diagram S → Insertion.Request → Insertion.Rule),
    Insertion.Extraction read ∧
    ∀ m ξ : ℝ, 1 ≤ m → 0 < ξ → ∃ K r₀ : ℝ, 1 ≤ K ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
        ∃ b L : ℝ, 0 < b ∧ b ≤ r / 2 ∧ L ≤ K * A ∧
          ∀ u y : ℝ, ∃ h : ℝ, 2 * m * A ≤ h ∧ h ≤ L ∧
            Common.Change (X.law.prod X.law) (film X) (filmLaw X) read (k S X)
              (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0) (r / X.α) (X.d⁻¹ * A) (A ^ 2) m ξ K
              u y (b / X.α) (X.d⁻¹ * L) (X.d⁻¹ * h)

/-- L:mix-count-meetings from the displacement (E:mix-10) and the joins (L:mix-a35, C4). -/
def FreeScoresSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformJoins.{v} →
    UniformFreeScores.{v}

/-- L:mix-a61 from the cost bounds (L:mix-cost, C6), the gain in a box (L:mix-a46, C7) and
L:mix-count-meetings. The insertion law and the comparison of certificates are proved, so they are
not inputs. -/
def SharedLaunchSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformCosts.{v} → UniformBoxGain.{v} →
    UniformFreeScores.{v} → UniformSharedLaunch.{v}

end TetrominoDeposition.Mix
