/-
Le Chen. Vanishing lower tails and a quadratic estimate force the gain to vanish. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBalanceBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma gap_balance {C ε δ : ℝ} (hC : 0 < C) (he : 0 < ε) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {J R p F : Ω → ℝ} {B : ℝ}, 0 < B →
      Integrable J μ → Integrable R μ → Integrable p μ →
      (∫ x, J x ∂μ) = 0 → (∫ x, R x ∂μ) = 0 → (∫ x, p x ∂μ) = 0 →
      Integrable (fun x => F x ^ 2) μ → (∫ x, F x ^ 2 ∂μ) ≤ C*B^2 →
      (∀ᵐ x ∂μ, 2*F x ≤ J x + R x - p x) →
      μ.real {x | J x < -(η*B)} ≤ η → μ.real {x | R x < -(η*B)} ≤ η →
      μ.real {x | η*B < |p x|} ≤ η → μ.real {x | ε*B < J x} ≤ δ := by
  obtain ⟨η,L,hη,hL,hk⟩ := gap_balance_budget hC he hd
  refine ⟨η,hη,?_⟩
  intro Ω _ μ _ J R p F B hB hJ hR hp hJ' hR' hp' hf hc hA hj hr hq
  let U := {x | J x < -(η*B)} ∪ {x | R x < -(η*B)} ∪ {x | η*B < |p x|}
  let E := toMeasurable μ U
  have hU : μ.real E ≤ 3*η := by
    rw [measureReal_def,show μ E = μ U from measure_toMeasurable _]
    have h₁ := (measureReal_union_le _ _).trans (add_le_add hj hr)
    exact (measureReal_union_le _ _).trans ((add_le_add h₁ hq).trans_eq (by ring))
  let A := fun x => J x + R x - p x
  have hi : Integrable A μ := (hJ.add hR).sub hp
  have ha : Integrable (fun x => J x + R x) μ := hJ.add hR
  have hz : (∫ x, A x ∂μ) = 0 := by
    unfold A
    rw [integral_sub ha hp,integral_add hJ hR,hJ',hR',hp',add_zero,sub_zero]
  let g := fun x => L*B*A x + 3*η*L*B^2 + F x^2 + E.indicator (fun _ => L*(L+ε)*B^2) x
  obtain ⟨hg,hg'⟩ := gap_balance_test he hL hk (measurableSet_toMeasurable _ _) hU hi hz hf hc
  have h₀ : 0 < ε*L*B^2 := by positivity
  have hpos : ∀ᵐ x ∂μ, 0 ≤ g x ∧ (ε*B < J x → ε*L*B^2 ≤ g x) := by
    filter_upwards [hA] with x hx
    have hl := mul_pos hL hB
    unfold g A
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      have hh : ε*L*B^2 ≤ L*B*(J x + R x - p x) + 3*η*L*B^2 + F x^2 + L*(L+ε)*B^2 := by
        linarith only [sq_nonneg (F x+L*B),mul_le_mul_of_nonneg_left hx hl.le,
          show 0 ≤ 3*η*L*B^2 by positivity]
      exact ⟨h₀.le.trans hh,fun _ => hh⟩
    rw [indicator_of_notMem h,add_zero]
    have hu : x ∉ U := fun h' => h (subset_toMeasurable μ U h')
    simp only [U,mem_union,mem_ofPred_eq,not_or,not_lt] at hu
    have hm := (le_abs_self _).trans hu.2
    have hy := mul_le_mul_of_nonneg_left hu.1.2 hl.le
    have hw := mul_le_mul_of_nonneg_left hm hl.le
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hu.1.1 hl.le,hy,hw,sq_nonneg (F x)],
      fun h' => by linarith only [mul_le_mul_of_nonneg_left h'.le hl.le,hy,hw,sq_nonneg (F x),
        show 0 ≤ η*L*B^2 by positivity]⟩
  have hn : 0 ≤ᵐ[μ] g := hpos.mono fun _ h => h.1
  have ht := le_of_mul_le_mul_left
    ((mul_meas_ge_le_integral_of_nonneg hn hg _).trans hg') h₀
  refine le_trans ?_ ht
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hpos] with x hx using hx.2

end TetrominoDeposition.Ages.Diagram
