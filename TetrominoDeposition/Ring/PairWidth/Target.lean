/-
Le Chen. Squared width from distant ordered pairs on the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ModelTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

/-- The shorter of the two directed arc lengths in sites. -/
def PairWidth.cycleDist {L : ℕ} [NeZero L] (x y : ZMod L) : ℕ :=
  min (y - x).val (x - y).val

/-- E:rc-pairs and its Jensen consequence. The cutoff is the real
third of the circumference, expressed without integer division.
Both clocks use the same implication from separation. -/
def PairWidth.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L],
    (∀ h : Surface L, widthSq h =
      (∑ x, ∑ y, (h x - h y)^2) / (2 * (L : ℝ)^2)) ∧
    (6 ≤ L → L^2 ≤ 4 * ∑ x : ZMod L,
      (Finset.univ.filter fun y => L ≤ 3 * PairWidth.cycleDist x y).card) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (H : Ω → Surface L), (∀ x, MemLp (fun ω => H ω x) 2 P) →
      (∫ ω, widthSq (H ω) ∂P) =
        (∑ x, ∑ y, ∫ ω, (H ω x - H ω y)^2 ∂P) / (2 * (L : ℝ)^2) ∧
      (6 ≤ L → ∀ c : ℝ, 0 ≤ c →
        (∀ x y, L ≤ 3 * PairWidth.cycleDist x y →
          c * Real.sqrt L ≤ ∫ ω, |H ω x - H ω y| ∂P) →
        c^2 * L / 8 ≤ ∫ ω, widthSq (H ω) ∂P)

end TetrominoDeposition.Ring
