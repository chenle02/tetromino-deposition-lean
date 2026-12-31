/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.StrictPrices
public import TetrominoDeposition.Cell.NearbyInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

/-- The spatial conclusion at one time and slope. -/
def spreadBound (c d : ℝ) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u : ℝ) :=
  let L := scoreMAD P N B T u
  let J := siteSpread P N B T u
  ∀ n : ℕ, 2 ≤ n → (n:ℝ)*(1+L)^2 ≤ d*(T:ℝ) →
    c*((n:ℝ)-1) ≤ J n*(1+J n)*Real.log (2+(T:ℝ))^2

lemma positive_spread.{v} (α : unitInterval) (ha : 0 < α) :
    ∃ c d t₀ : ℝ, 0 < c ∧ 0 < d ∧ 2 ≤ t₀ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      ∀ T : Time, t₀ ≤ (T:ℝ) → ∀ u : ℝ, 0 ≤ u → spreadBound c d P N B T u := by
  obtain ⟨d,hd,hm⟩ := nearby_inputs.{v} α ha
  obtain ⟨c,t₀,hc,h0,hs⟩ := strict_prices.{v} α ha
  refine ⟨c/140,d,t₀,by positivity,hd,h0,?_⟩
  intro Ω _ P _ N B h T ht u hu n hn hn'
  obtain ⟨G,hG,hp⟩ := hs Ω P N B h T ht u hu
  have ht' := h0.trans ht
  have hl : 0 < Real.log (2+(T:ℝ)) := Real.log_pos (by linarith)
  refine spread_from_price (pow_pos hl 2) (sum_price_gains h hG ?_ (by omega)
    (by positivity) hp)
  intro j hj hjn
  apply hm Ω P N B h T ht' u j hj
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn.le)
    (sq_nonneg _)) hn'

end Competition

end TetrominoDeposition.Cell
