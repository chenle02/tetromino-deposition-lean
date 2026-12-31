/-
Le Chen. The direct count of prices near a contact. Book, Chapter 15 (the bound that
still contains t, the scale T_p, the weighted sum over prices). Statement only.
-/
module

public import TetrominoDeposition.Cell.IncrementSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements

/-- At a contact with allowance h the price is within h of the score difference X_n (Chapter 15).
So the prices cost a polynomial in h times the scale T_p, for any events with this window, and
at each time. The same sum over the prices beyond A gains (1+A)^(−m) from m more moments. -/
def PriceCount.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n →
      let X := diff N M t n
      let T := scale P N M t n
      (∀ᵐ ω ∂P, ∀ s : Time, s ≤ t → ∀ (a : ℤ) (h : ℝ),
        Contact (N ω) (marks (M ω)) t s n a h → |(a:ℝ) - X ω| ≤ h) ∧
      ∀ p : ℕ, 1 ≤ T p ∧
        ∫⁻ ω, ENNReal.ofReal ((1 + |X ω|) ^ p) ∂P ≤ ENNReal.ofReal (T p) ∧
        ∀ h : ℝ, 1 ≤ h →
          (∀ E : ℤ → Set Ω, (∀ a, NullMeasurableSet (E a) P) →
            (∀ᵐ ω ∂P, ∀ a, ω ∈ E a → |(a:ℝ) - X ω| ≤ h) →
              ∑' a, weight p a * P (E a) ≤ ENNReal.ofReal (3*h * (1+h)^p * T p)) ∧
          contactTime P N M t n p h ≤ ENNReal.ofReal (t * (3*h * (1+h)^p * T p)) ∧
          ∀ (A : ℝ) (m : ℕ), 0 ≤ A →
            (∑' a : ℤ, if A ≤ |(a:ℝ)| then weight p a * ∫⁻ s in Ioc (0:ℝ) t,
              P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h} else 0) ≤
              ENNReal.ofReal (t * (3*h * (1+h)^(p+m) * T (p+m)) / (1+A)^m)

end TetrominoDeposition.Cell
