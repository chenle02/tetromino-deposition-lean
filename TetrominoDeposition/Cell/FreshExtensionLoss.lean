/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionLayer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → ℝ} {X S U R θ A q ε t k m Z : ℝ}

lemma cost (h : LossTail P F U S R) (hs : 0 < S) (hr : start ≤ R)
    (hi : Integrable F P) (hf : 0 ≤ᵐ[P] F) (hu : 0 ≤ U) :
    (1-R^(-1000:ℝ))*U ≤ (∫ ω, F ω ∂P) + 110*start*S := by
  have hp : 0 < start := by linarith only [start_large]
  have hr' := hp.trans_le hr
  let Y := fun ω => capped U S R (F ω)
  have hy : AEMeasurable Y P :=
    aemeasurable_const.inf (aemeasurable_const.sup (aemeasurable_const.sub hi.aemeasurable))
  have hn : ∀ ω, 0 ≤ Y ω :=
    fun _ => le_min (by positivity) (le_max_left _ _)
  obtain ⟨hi',hc⟩ := layer_moment hy hn measureReal_le_one
    (by positivity : 0 < 55*start*S) (fun _ ht => layers h hs ht)
  obtain ⟨E,he,hb,hE⟩ := h R hr le_rfl
  have hj : Integrable (E.indicator fun _ => U) P := (integrable_const _).indicator₀ he
  have hd : ∀ᵐ ω ∂P, U ≤ F ω + Y ω + E.indicator (fun _ => U) ω := by
    filter_upwards [hf,hE] with ω hω hm
    change 0 ≤ F ω at hω
    by_cases ho : ω ∈ E
    · rw [indicator_of_mem ho]
      linarith [hn ω]
    rw [indicator_of_notMem ho,add_zero]
    exact sub_le_iff_le_add'.mp (le_min (hm ho) (le_max_right _ _))
  have hh := integral_mono_ae (integrable_const U) ((hi.add hi').add hj) hd
  rw [integral_const,probReal_univ,one_smul,integral_add' (hi.add hi') hj,
    integral_add' hi hi',integral_indicator₀ he,setIntegral_const,smul_eq_mul] at hh
  linarith only [hh,hc,mul_le_mul_of_nonneg_right hb hu]

lemma truncate (h : LossTail P F U S (X^((3:ℝ)/1000))) (hs : 0 < S)
    (hx : 1 ≤ X) (hr : start ≤ X^((3:ℝ)/1000))
    (hi : Integrable F P) (hf : 0 ≤ᵐ[P] F) (hu : 0 ≤ U) :
    (1-X^(-3:ℝ))*U ≤ (∫ ω, F ω ∂P) + 110*start*S := by
  have hh := cost h hs hr hi hf hu
  rwa [← Real.rpow_mul (zero_le_one.trans hx),show (3:ℝ)/1000 * -1000 = -3 by norm_num] at hh

end FreshExtension

end TetrominoDeposition.Cell
