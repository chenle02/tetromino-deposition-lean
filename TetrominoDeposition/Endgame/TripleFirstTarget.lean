/-
Le Chen. The common first-interval rows and the two pinned output laws. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMiddleTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

/-- One row array before the choice of input profile. Apply with stationary
output law for the stationary start and the actual pinned height law for the
Gaussian start. The start cutoff is absolute, independent of the output site. -/
def TripleFirst.{u} : Prop :=
  ∀ (θ : unitInterval) (S : Type u) [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (data : LocalData S),
    MarkedClocks θ P data.N data.A →
    (∀ᶠ n : ℕ in atTop, 1 ≤ data.B n ∧ data.B n ≤ (n : ℝ)) →
    ∃ rows : ℕ → S → Offers.Rows,
      let ρ := fun n => P.map (rows n)
      (∀ n, AEMeasurable (rows n) P ∧ IsProbabilityMeasure (ρ n) ∧
        ∀ᵐ w ∂P, ∀ j i : ℤ,
          let q := Cell.passage (data.N w) (Cell.marks (data.A w)) 0 n i j
          (q = ⊥ → rows n w j i = (false, 0)) ∧
          ∀ k : ℤ, q = ↑k → rows n w j i = (true, (k : ℝ) - n * data.v)) ∧
      ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ],
        (∀ i : ℤ, Integrable (fun X => X i) μ) → LocalBounds P data μ →
        let out := fun n => (P.prod μ).map (Triple.pinnedHeight data n)
        (∀ n, IsProbabilityMeasure (out n)) ∧
        ∀ τ : ℕ → Gaussian.Law, (∀ n, out n = τ n) →
          ∀ d₀ e : ℝ, 0 < d₀ → 0 < e → Offers.First data.B d₀ e ρ μ τ

end TetrominoDeposition.Endgame
