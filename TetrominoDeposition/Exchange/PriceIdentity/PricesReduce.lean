/-
Le Chen. Reduction of G02 FlatSide.Prices on the physical priceTable to the full
price integral identity on one marked clock space (law invariance handles all
other Diagrams at fraction α).
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.LawBridge
public import TetrominoDeposition.Exchange.PriceTableTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma priceTable_x_eq_fullX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Family Ω)
    (b₀ : ℝ) (n : ℕ) (N ρ : ℝ) (l : Ordered.Offers) :
    (priceTable P F b₀ n N ρ l).x =
      ∫ o, ∫ ω, (F.sample n l).price o ω ∂P ∂F.ν n := rfl

lemma prices_of_price_id_on_law {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}
    (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good)
    (hcore : ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
      A ⊆ Finset.Icc (-(n : ℤ)) 0 → A.max' hA = 0 → 0 < j → j ≤ (n : ℤ) →
      (Gaussian.FlatSide.experiment A hA f j).allowed n (W n) g →
      (∫ o, ∫ ω, ((priceFamily N B (α : ℝ) W ζ g good).sample n
          (Gaussian.FlatSide.experiment A hA f j)).price o ω ∂P ∂(priceFamily N B (α : ℝ) W ζ g good).ν n) =
        (1/2 : ℝ) * (
          (∫ ω, (Gaussian.offered A hA f
              (fun i => lineScore (N ω) (marks (B ω)) i
                (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
            lineScore (N ω) (marks (B ω)) (j+1)
              (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P) -
          (∫ ω, (Gaussian.offered A hA f
              (fun i => lineScore (N ω) (marks (B ω)) i
                (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
            lineScore (N ω) (marks (B ω)) j
              (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P))) :
    ∀ (ρ b₀ : ℝ), Gaussian.FlatSide.Prices.{u} α W
      (priceTable P (priceFamily N B (α : ℝ) W ζ g good) b₀) ρ ζ g := by
  intro ρ b₀
  filter_upwards [hcore] with n hn
  intro ΩX _ X hXα
  have hMCX : MarkedClocks α X.law X.N X.B := by rw [← hXα]; exact X.clocks
  dsimp only
  intro A hA f j hsub hmax hj0 hjn hall
  have hc := hn A hA f j hsub hmax hj0 hjn hall
  rw [priceTable_x_eq_fullX]
  simp only [scoreFromZero, Function.comp_apply]
  have h1 := sq_integral_indep_law hMC hMCX (((n : ℝ) ^ (1+ζ)).toNNReal) hA f (j+1)
  have h2 := sq_integral_indep_law hMC hMCX (((n : ℝ) ^ (1+ζ)).toNNReal) hA f j
  -- h1 and h2 have X on left and P on right; rewrite RHS goal integrals over X.law via h1.symm/h2.symm
  have e1 : (∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (X.N ω) (marks (X.B ω)) i (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
        lineScore (X.N ω) (marks (X.B ω)) (j+1) (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂X.law) =
      ∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
        lineScore (N ω) (marks (B ω)) (j+1) (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P := h1
  have e2 : (∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (X.N ω) (marks (X.B ω)) i (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
        lineScore (X.N ω) (marks (X.B ω)) j (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂X.law) =
      ∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
        lineScore (N ω) (marks (B ω)) j (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P := h2
  rw [e1, e2]
  exact hc

end TetrominoDeposition.Exchange.PriceIdentity
