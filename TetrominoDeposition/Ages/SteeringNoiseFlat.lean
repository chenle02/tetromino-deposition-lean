/-
Le Chen. The final flat connection and its noise allowance. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Cell.Colour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {J D : ℝ} {x : ℤ}

/-- A twelfth is lost on the reach event and a further 1/48 on the
noise. The unconditional second moment suffices here. -/
lemma steering_noise_flat (hn : X.NoiseInput J) (hJ : 0 < J)
    (hD : 1 ≤ D) (hx : |(x : ℝ)| ≤ D) :
    X.law.real {ω | ¬ ∃ q, X.HasScore 0 (J*D) 0 x 0 ω q ∧ -(48*(J*D)+1) ≤ q} ≤
      5/48 := by
  let E := fun ω => stream true (X.N ω) (X.B ω)
  have hm : Measurable E :=
    (stream_measurable true).comp (X.clocks.1.1.prodMk X.clocks.2.1)
  obtain ⟨A, hA, hp, W, _, hi, hv, he⟩ := hn D hD x hx
  have ha : X.law.real ((E ⁻¹' A)ᶜ) ≤ 1/12 := by
    rw [probReal_compl_eq_one_sub (hm hA)]
    change 11/12 ≤ X.law.real (E ⁻¹' A) at hp
    linarith only [hp]
  have hv' : (∫ ω, W ω ^ 2 ∂X.law) ≤ J*D := by
    have h := (hv univ MeasurableSet.univ).2
    rw [preimage_univ, Measure.restrict_univ, probReal_univ, mul_one] at h
    exact h
  have ht : X.law.real {ω | 48*(J*D) ≤ W ω ^ 2} ≤ 1/48 := by
    have hD' := zero_lt_one.trans_le hD
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 48*(J*D))
    refine (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => sq_nonneg _) hi _).trans (hv'.trans_eq ?_)
    ring
  refine le_trans ?_ (((measureReal_union_le _ _).trans (add_le_add ha ht)).trans_eq
    (show (1:ℝ)/12 + 1/48 = 5/48 by norm_num))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [he] with ω hω hf
  by_cases hw : E ω ∈ A
  · obtain ⟨q,hq,hwq⟩ := hω hw
    refine Or.inr ?_
    change 48*(J*D) ≤ W ω ^ 2
    by_contra! hh
    exact hf ⟨q, hq, by nlinarith only [hwq, hh, sq_nonneg (W ω + 1/2)]⟩
  · exact Or.inl hw

end Diagram

end TetrominoDeposition.Ages
