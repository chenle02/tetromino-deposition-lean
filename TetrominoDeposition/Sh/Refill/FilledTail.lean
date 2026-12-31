/- Le Chen. R2. Regular radii. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorShellsTarget
public import TetrominoDeposition.Shells.Variables.Counting
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  {A n ρ J e : ℝ}

lemma exp_count {I : Finset ℕ} {F : ℕ → Set Ω}
    (hm : ∀ j ∈ I, MeasurableSet (F j)) (ha : 0 < A)
    (ht : (∫⁻ x, ENNReal.ofReal (Real.exp (A*((I.filter fun j => x ∈ F j).card:ℝ)))
      ∂P) ≤ ENNReal.ofReal (Real.exp I.card)) :
    P.real {x | e * (I.card:ℝ) < ((I.filter fun j => x ∈ F j).card:ℝ)} ≤
      Real.exp ((1-A*e)*I.card) := by
  let c := fun x => ((I.filter fun j => x ∈ F j).card:ℝ)
  have hc : Measurable c := by
    have h : c = fun x => ∑ j ∈ I, (F j).indicator (fun _ => (1:ℝ)) x := by
      ext x
      simp only [c,indicator_apply,Finset.sum_boole]
    rw [h]
    exact Finset.measurable_fun_sum _ (fun j hj => measurable_const.indicator (hm j hj))
  let f := fun x => ENNReal.ofReal (Real.exp (A*c x))
  have hf : Measurable f := (measurable_const.mul hc).exp.ennreal_ofReal
  let B := {x | e*(I.card:ℝ) < c x}
  have h : ENNReal.ofReal (Real.exp (A*(e*I.card))) * P B ≤ ENNReal.ofReal (Real.exp I.card) :=
    (mul_le_mul_of_nonneg_left (measure_mono (show B ⊆ {x | ENNReal.ofReal (Real.exp (A*(e*I.card))) ≤ f x}
      from fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_of_lt hx) ha.le)))) (bot_le : 0 ≤ ENNReal.ofReal (Real.exp (A*(e*I.card))))).trans
      ((mul_meas_ge_le_lintegral hf _).trans ht)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h'
  rw [show (1-A*e)*(I.card:ℝ) = I.card-A*(e*I.card) by ring,Real.exp_sub]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr h'

def slope (ρ : ℝ) : ℝ := ((1-ρ/4)-(1-ρ/2))/Real.log 2

lemma filled_rate (hρ : ρ ∈ Ioo 0 (1/2)) (hj : 0 < J) (he : 0 < e) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∀ n : ℝ, 1 ≤ n →
      Real.exp ((1-A*(e/40))*(scales ρ n).card) ≤ K*n^(-J) := by
  have hm : 0 < slope ρ := div_pos (by linarith [hρ.1]) (Real.log_pos one_lt_two)
  refine ⟨(1+J/slope ρ)/(e/40),Real.exp (J/slope ρ),by positivity,by positivity,fun n hn => ?_⟩
  rw [div_mul_cancel₀ _ (by positivity),Real.rpow_def_of_pos (zero_lt_one.trans_le hn),
    ← Real.exp_add,Real.exp_le_exp]
  have hi : slope ρ * Real.log n - 1 ≤ ((scales ρ n).card:ℝ) :=
    Variables.indices_size (d := 1-ρ/2) (e := 1-ρ/4)
      (by linarith [hρ.2]) (by linarith [hρ.1]) hn
  rw [show 1-(1+J/slope ρ) = -(J/slope ρ) by ring]
  refine (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr (by positivity))).trans_eq ?_
  have h0 := hm.ne'
  field_simp
  ring

end TetrominoDeposition.Sh.Refill
