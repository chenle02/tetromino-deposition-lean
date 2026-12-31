/-
Le Chen. Statement only: L:mix-a62 (E:mix-65), the conditional moments of
the number of places where two paths that were apart before can meet, with constants common to
all fractions 0 < α ≤ 1. The clocks are the film of two independent copies, one on each side
of time zero. A physical duration is a sticky one divided by α, and a score counts launches,
so a score A of the book is A / d here. Space is not scaled. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MeetingsTarget
public import TetrominoDeposition.Shells.Count.Bound

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Shells

/-- **L:mix-a62**, E:mix-65. A centre is a place (u, y), with u in physical time. Its rectangle has
the sticky duration r. For each C, order p and error ξ the tests G come first: one local event for
each centre, of probability at least 1 - ξ, that does not depend on the family of centres, on the
packing D, on the horizon or on the face rewards. Then for each D the bound K and the first age r₀
are common to all fractions.
`Shells.Count.Uniform` is the bound for one age. For any probability space of independent data, any
horizon and any two problems with measurable face rewards, there is a measurable reader E of the
event E_ζ(C). For each finite family of centres with packing at most D and at least 8r from the time
faces, if the face rewards read the clocks outside the rectangles only and both maxima are
attained almost surely, then the p-th moment of the number of centres with E_ζ(C) and G_ζ is at most
K, given any exterior event and given any σ-algebra of exterior events. -/
def UniformMeetingCount.{v} : Prop :=
  ∀ C : ℝ, 10 ≤ C → ∀ p : ℕ, 0 < p → ∀ ξ : ℝ, 0 < ξ →
    ∃ G : ∀ (S : Type v) [MeasurableSpace S], Diagram S → ℝ → Count.Centre → Set AxisZ,
      ∀ D : ℕ, ∃ (K : ℝ≥0∞) (r₀ : ℝ), K < ∞ ∧ 1 ≤ r₀ ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
          Count.Tests (filmLaw X) (r / X.α) (A ^ 2) ξ (G S X r) ∧
          Count.Uniform.{v} (X.law.prod X.law) (film X) (filmLaw X)
            (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0) (r / X.α) (A / X.d) (A ^ 2) C p D K
            (G S X r)

/-- L:mix-a62 from L:mix-a61 (D4). The scale is used only for A² ≥ 2 from some age on. The packing
and the comparison of the two paths are proved without constants, so they are not inputs. -/
def MeetingCountSupply.{v} : Prop :=
  UniformScale.{v} → UniformSharedLaunch.{v} → UniformMeetingCount.{v}

end TetrominoDeposition.Mix
