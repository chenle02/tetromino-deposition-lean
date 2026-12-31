/- Le Chen. V.4. A high moment pays for the union over the starting band. -/
module

public import TetrominoDeposition.Sh.CutMass.Site.Band
public import TetrominoDeposition.Ring.Restriction.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

open Shells.Diameter (grid grid_mem grid_card)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A B C R q e t : ℝ}

private lemma ratio (hA : 1 ≤ A) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R)
    (ht : 1 ≤ t) (hq : 1 ≤ q) (he : 3 ≤ e*q) (hr : t^e*A ≤ B*R) :
    (C*A/(B/4))^q ≤ (4*C*R)^q*t^(-(3:ℝ)) := by
  have hp := zero_lt_one.trans_le ht
  have h : C*A/(B/4) ≤ (4*C*R)*t^(-e) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hr hC.le]
  calc
    _ ≤ (4*C*R*t^(-e))^q :=
      Real.rpow_le_rpow (by positivity) h (zero_le_one.trans hq)
    _ = (4*C*R)^q*t^(-e*q) := by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_mul hp.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)

lemma oscillation {f : ℤ → Ω → ℝ}
    (hA : 1 ≤ A) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R)
    (ht : 1 ≤ t) (hq : 1 ≤ q) (he : 3 ≤ e*q) (hr : t^e*A ≤ B*R)
    (hw : A^2 ≤ t^(2:ℝ))
    (hx : ∀ i : ℤ, |(i : ℝ)| ≤ A^2 →
      MemLp (f i) (ENNReal.ofReal q) P ∧ lpNorm (f i) (ENNReal.ofReal q) P ≤ C*A) :
    P.real {ω | ¬ ∀ i : ℤ, |(i : ℝ)| ≤ A^2 → |f i ω| ≤ B/4} ≤
      3*(4*C*R)^q*t^(-(1:ℝ)) := by
  let g (i : ℤ) := {ω | B/4 ≤ |f i ω|}
  have hi (i) (h : i ∈ grid (A^2)) :
      P.real (g i) ≤ (4*C*R)^q*t^(-(3:ℝ)) := by
    obtain ⟨hm,hl⟩ := hx i (grid_mem.mp h)
    refine le_trans (Ring.Restriction.markov_real (X := fun ω => |f i ω|)
      (fun _ => abs_nonneg _) hq hm.norm (by positivity : 0 < B/4)) ?_
    rw [lpNorm_fun_abs hm.aestronglyMeasurable]
    exact (Real.rpow_le_rpow (div_nonneg lpNorm_nonneg (by positivity))
      (div_le_div_of_nonneg_right hl (by positivity)) (zero_le_one.trans hq)).trans
      (ratio hA hB hC hR ht hq he hr)
  refine (measureReal_mono (μ := P) (s₂ := ⋃ i ∈ grid (A^2), g i) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hi).trans ?_))
  · intro ω hω
    by_contra hf
    exact hω fun i h => le_of_not_ge fun hh =>
      hf (mem_iUnion₂.mpr ⟨i,grid_mem.mpr h,hh⟩)
  · rw [Finset.sum_const,nsmul_eq_mul]
    have hm := (grid_card (one_le_pow₀ hA (n := 2))).trans (mul_le_mul_of_nonneg_left hw
      (by norm_num : (0:ℝ) ≤ 3))
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (4*C*R)^q*t^(-(3:ℝ)))).trans_eq ?_
    rw [show -(1:ℝ) = 2+ -(3:ℝ) by norm_num,Real.rpow_add (zero_lt_one.trans_le ht)]
    ring

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
