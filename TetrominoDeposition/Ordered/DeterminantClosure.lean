module

public import TetrominoDeposition.Ordered.Loss
public import TetrominoDeposition.Ordered.PairLoss
public import TetrominoDeposition.Ordered.Assemble

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {O X F A : Type*} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {m b : ℕ} {ε η M q C θ c S D R : ℝ}

/-- Conditional finite exchange bound for the two determinants. -/
theorem conditionalDeterminant : ConditionalDeterminant := by
  intro O X F A _ _ _ _ τ Q ν ρ _ _ _ _ m b ε η c M S D R C q θ l r T rad d
    hb hm hε he hc _ hS hD hC hq ht hk hl hr hv hf hx
  have hs := signed_pair hl hr
  obtain ⟨hn, hcap, hmeas, hi, htotal⟩ := paired_bounds hl hr hc
  obtain ⟨U, hu, ha⟩ := select_radius hb hm hε he hC hq ht hk hf hx hn hmeas hi hs.1 hcap
  suffices h : |l.bulkX (τ.prod Q) c * r.bulkY (τ.prod Q) c -
      l.bulkY (τ.prod Q) c * r.bulkX (τ.prod Q) c| ≤
      bulkError (m / (2*b)) θ S (exceptionalCost m ε η c M S D) from
    ⟨h, determinant_loss hl hr hc hS h⟩
  rw [hs.2]
  apply scale_bulk ht ha
  · have hz := discarded_pair hl hr hc hD hf.regular hv
    apply (mul_le_mul_of_nonneg_left hu (sq_nonneg c)).trans
    rw [mul_add, ← mul_assoc (c^2) (M^2)]
    exact add_le_add hz le_rfl
  · rw [weighted_real MeasurableSet.univ hn hi, setIntegral_univ]
    exact htotal

end TetrominoDeposition.Ordered
