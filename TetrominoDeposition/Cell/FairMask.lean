/-
Le Chen. Reading candidate marks in each stream's own launch order. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.MarkIndex
public import Mathlib.Probability.BorelCantelli

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

lemma fair_atom (e : Bool) :
    bernoulliMeasure true false unitInterval.half {e} ≠ 0 := by
  have h : unitInterval.toNNReal unitInterval.half ≠ 0 := by
    intro he
    have : (unitInterval.half : ℝ) = 0 := congrArg NNReal.toReal he
    norm_num [unitInterval.coe_half] at this
  cases e
  · rw [bernoulliMeasure_apply_singleton_right _ (by decide : true ≠ false),
      unitInterval.symm_half]
    exact ENNReal.coe_ne_zero.mpr h
  · rw [bernoulliMeasure_apply_singleton_left _ (by decide : true ≠ false)]
    exact ENNReal.coe_ne_zero.mpr h

lemma rich_mask_ae : ∀ᵐ K ∂coinLaw unitInterval.half, richMask K := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro e
  let P := coinLaw unitInterval.half
  let s := fun j : ℕ => (fun K : Bits => K (i,j)) ⁻¹' {e}
  have hm : ∀ j, MeasurableSet (s j) :=
    fun j => (measurable_pi_apply (i,j)) (measurableSet_singleton e)
  have hi : iIndepSet s P := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    have hf := (coin_iid unitInterval.half).precomp (g:=fun j : ℕ => (i,j))
      (fun _ _ h => congrArg Prod.snd h)
    exact fun S => hf.measure_inter_preimage_eq_mul S (sets:=fun _ => {e})
      (fun _ _ => measurableSet_singleton e)
  have hs : (∑' j, P (s j)) = ∞ := by
    have he (j : ℕ) : P (s j) = bernoulliMeasure true false unitInterval.half {e} :=
      (coin_eval _ (i,j)).measure_preimage (measurableSet_singleton e).nullMeasurableSet
    simp_rw [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (fair_atom e)
  have ha : ∀ᵐ K ∂P, K ∈ limsup s atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
      (measure_limsup_eq_one hm hi hs)
  filter_upwards [ha] with K h
  exact Nat.frequently_atTop_iff_infinite.mp (mem_limsup_iff_frequently_mem.mp h)

end TetrominoDeposition.Cell
