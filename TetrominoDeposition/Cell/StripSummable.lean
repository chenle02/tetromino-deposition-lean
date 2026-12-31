/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripEnergyLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma strip_summable_at (D : ℤ → Catalogue → ℝ) (x : Catalogue)
    (h : supFourth D x ≠ ∞) :
    Summable (fun i => D i x ^ 2) ∧
      ENNReal.ofReal (stripEnergy D x ^ 2) ≤ supFourth D x := by
  have hb (J : Finset ℤ) : (∑ i ∈ J, D i x ^ 2)^2 ≤ (supFourth D x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h).mp (le_iSup (fun J => finiteFourth D J x) J)
  have hs : Summable (fun i => D i x ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (fun J => Real.le_sqrt_of_sq_le (hb J))
  have ht : Tendsto (fun J : Finset ℤ => ∑ i ∈ J, D i x ^ 2) atTop (𝓝 (stripEnergy D x)) :=
    hs.hasSum
  exact ⟨hs,(ENNReal.ofReal_le_iff_le_toReal h).mpr
    (le_of_tendsto (ht.pow 2) (Eventually.of_forall hb))⟩

omit [IsProbabilityMeasure μ] in
lemma strip_summable_ae {D : ℤ → Catalogue → ℝ} (hm : ∀ i, Measurable (D i))
    (h : (∫⁻ x, supFourth D x ∂μ) ≤ ENNReal.ofReal C) :
    (∀ᵐ x ∂μ, Summable (fun i => D i x ^ 2)) ∧
      (∫⁻ x, ENNReal.ofReal (stripEnergy D x ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
  have ht := ae_lt_top (show Measurable (supFourth D) from
    Measurable.iSup (finiteFourth_meas hm)) (h.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨ht.mono fun x hx => (strip_summable_at D x hx.ne).1,
    (lintegral_mono_ae (ht.mono fun x hx => (strip_summable_at D x hx.ne).2)).trans h⟩

end Chord

end TetrominoDeposition.Cell
