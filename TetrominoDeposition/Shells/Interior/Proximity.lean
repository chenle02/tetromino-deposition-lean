/-
Le Chen. Two disjoint paths remaining close on every layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Own

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (slab)
open Variables (Scales)

def ClosePair (v a t y w d h : ℝ) (X : AxisZ) : Prop :=
  ∃ p q : History, slab a t X p ∧ p.start ∈ siteWindow y w ∧ p.cost v ≤ d ∧
    slab a t X q ∧ q.start ∈ siteWindow y w ∧ q.cost v ≤ d ∧
    p.Apart q none ∧ p.Close q none h

/-- No restrictions on endpoints or intermediate ranges. -/
def CloseLimit (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h ∈ Ioc (0:ℝ) h₀, ∀ᶠ t : ℝ in Filter.atTop,
      ∀ a : ℝ, ∀ y : ℤ, ∃ E,
        Reads (ClosePair v a t y (K*S.W t) (K*S.B t) (h*S.W t)) E ∧ μ.real E ≤ δ

end TetrominoDeposition.Shells.Interior
