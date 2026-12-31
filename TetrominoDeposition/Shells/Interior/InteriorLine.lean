/-
Le Chen. Earlier ordinary estimates at one scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Own

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (slab RangeCost)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Use the ordinary lemma at cutoff t/8, for all pairs simultaneously.
The path is tested against its own endpoints, with no interior box. -/
def PairControl (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 1 ≤ D ∧
    ∀ᶠ t : ℝ in Filter.atTop, ∀ a : ℝ, ∀ y : ℤ,
      P.real {ω | ∃ p, Own a t y (K*S.W t) (S.B t) (f ω) p ∧
        ¬ RangeCost S v (t/8) D p} ≤ δ

/-- The second forcing event, with the end and the motion unrestricted. -/
def Force (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ K H : ℝ, 0 < K → 0 < H → ∃ p : ℝ, 0 < p ∧
    ∀ᶠ t : ℝ in Filter.atTop, ∀ a : ℝ, ∀ y : ℤ,
      P.real {ω | ∃ q : History, slab a t (f ω) q ∧
        q.start ∈ siteWindow y (K*S.W t) ∧ q.cost v ≤ H*S.B t} ≤ 1 - p

end TetrominoDeposition.Shells.Interior
