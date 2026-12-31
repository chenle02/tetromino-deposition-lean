/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SweepSum
public import TetrominoDeposition.Cell.TieGainClosure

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

lemma strict_prices.{v} (α : unitInterval) (ha : 0 < α) :
    ∃ c t₀ : ℝ, 0 < c ∧ 2 ≤ t₀ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      ∀ T : Time, t₀ ≤ (T:ℝ) → ∀ u : ℝ, 0 ≤ u →
        ∃ G : Set Ω, P.real Gᶜ ≤ 1/8 ∧
          strictPays P N B G T u (c / Real.log (2+(T:ℝ))^2) := by
  obtain ⟨c,C,hc,_,hf⟩ := tieGain.{v} 1 zero_lt_one
  have ha' : 0 < (α:ℝ) := ha
  refine ⟨c*(α:ℝ),max 2 (8*C),mul_pos hc ha',le_max_left _ _,?_⟩
  intro Ω _ P _ N B h T ht u hu
  obtain ⟨hT,hC⟩ := max_le_iff.mp ht
  obtain ⟨G,_,hg,hg'⟩ := hf α Ω P N B h T (by exact_mod_cast hT)
  refine ⟨G,hg.trans ?_,?_⟩
  · rw [Real.rpow_neg_one,← div_eq_mul_inv,div_le_iff₀ (show 0 < (T:ℝ) by linarith)]
    linarith
  intro j hj i
  have he := (hg' j (by omega)).2.2 u ((i:ℝ)/2) (1/2) hu (by norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he
  exact he

end Competition

end TetrominoDeposition.Cell
