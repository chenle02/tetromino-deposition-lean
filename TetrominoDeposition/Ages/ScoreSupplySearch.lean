/-
Le Chen. The common search radius and untilted reward tail. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyEnvelope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma search_tail (X : Diagram Ω) {c C : ℝ} (hc : c ≤ 1/2) (hC : 1 ≤ C)
    (hr : 2 * (rate X.α + |X.drift|) ≤ C) (hp : 0 ≤ p) (hz : C*(1+p) ≤ z) :
    X.law.real (excursion X p z) ≤ C * Real.exp (-c*z) := by
  obtain ⟨M,hi,he,hm⟩ := envelope X hp
  have hsub : excursion X p z ≤ᵐ[X.law] {ω | Real.exp (z - |X.drift| * p) ≤ M ω} :=
    hm.mono fun _ h => h.2 z
  have hprob : X.law.real (excursion X p z) ≤
      X.law.real {ω | Real.exp (z - |X.drift| * p) ≤ M ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have h0 := zero_le_one.trans hC
  have hz0 : 0 ≤ z := (mul_nonneg h0 (by positivity : 0 ≤ 1+p)).trans hz
  have hpow : rate X.α * p ≤ (z - |X.drift| * p) + -c*z := by
    linarith [mul_le_mul_of_nonneg_right hr hp, mul_le_mul_of_nonneg_right hc hz0]
  have ht := mul_meas_ge_le_integral_of_nonneg (hm.mono fun _ h => h.1) hi
    (Real.exp (z - |X.drift| * p))
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos (-c*z)).le hC)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (z - |X.drift| * p))
  rw [← Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hprob (Real.exp_pos _).le).trans
    (ht.trans (he.trans (Real.exp_le_exp.mpr hpow)))

end TetrominoDeposition.Ages.ScoreSupply
