/-
Le Chen. Outer bounds for unions, products and a single absolute moment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalInputs
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma real_cover {E F : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ F) :
    P.real E ≤ P.real F :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma real_one (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω) :
    P.real E ≤ 1 := by
  simp

lemma real_union_series (P : Measure Ω) [IsProbabilityMeasure P]
    {f : ℕ → ℝ} (E : ℕ → Set Ω) (hs : Summable f)
    (he : ∀ i, P.real (E i) ≤ f i) :
    P.real (⋃ i, E i) ≤ ∑' i, f i := by
  have hn : ∀ i, 0 ≤ f i := fun i => measureReal_nonneg.trans (he i)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (tsum_nonneg hn)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun i =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn i)).mpr (he i))

omit [IsProbabilityMeasure P] in
lemma real_union_two {E F : Set Ω} {x y : ℝ}
    (he : P.real E ≤ x) (hf : P.real F ≤ y) : P.real (E ∪ F) ≤ x + y :=
  (measureReal_union_le E F).trans (add_le_add he hf)

lemma profile_markov {Y : Ω → ℝ} (hm : Moment P Y p C B) (hp : 0 < p)
    (hb : 0 ≤ B) (hz : 0 < z) :
    P.real {ω | z < Y ω} ≤ C * (B / z) ^ p := by
  rw [Real.div_rpow hb hz.le, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (Y ω)) p) hm.2.1 (z^p)).trans hm.2.2)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
  exact fun ω h => Real.rpow_le_rpow hz.le ((le_of_lt h).trans (le_abs_self _)) hp.le

end TetrominoDeposition.Endgame
