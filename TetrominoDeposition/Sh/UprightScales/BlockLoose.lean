/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. An allowance large compared with the
duration. Book, Chapter 20. Adapted from Sh/Scales/BlockLoose.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockRise
public import TetrominoDeposition.Sh.UprightScales.BlockStage

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

variable {w b cap Q : ℝ}

lemma small_factor (b : ℝ) (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ d ≤ b ∧ tailFactor 1 1 2 * d^2 ≤ 1/64 := by
  let M := |tailFactor 1 1 2| + 1
  have hm : 0 < M := by unfold M; positivity
  let d := min b (min 1 (1/64/M))
  have hd : 0 < d := by unfold d; positivity
  have hle : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hle' : d ≤ 1/64/M := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  exact (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (show d^2 ≤ d by nlinarith) (sq_nonneg d) hm.le).trans ((le_div_iff₀' hm).mp hle')

lemma box_card (hw : 0 ≤ w) : ((box w).card : ℝ) ≤ 2*w+3 := by
  have hc : (0 : ℤ) ≤ ⌈w⌉ := Int.ceil_nonneg hw
  have he := Int.card_Icc_of_le _ _ (show -⌈w⌉ ≤ ⌈w⌉+1 by omega)
  have hu : ((box w).card : ℝ) ≤ ((Finset.Icc (-⌈w⌉) ⌈w⌉).card : ℝ) := by
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have he' : ((Finset.Icc (-⌈w⌉) ⌈w⌉).card : ℝ) = (⌈w⌉:ℝ)+1-(-(⌈w⌉:ℝ)) := by
    exact_mod_cast he
  linarith only [hu,he',Int.ceil_lt_add_one w]

lemma crude (I : AnchorLayer.{u}) (H : Clocks P N) (r : Time) (w b : ℝ) (hw : 0 ≤ w) :
    P.real (field N ⁻¹' high r b (box w)) ≤ (2*w+3)*Real.exp (Real.exp 1*(3*r)-b) := by
  let E (i : box w) := {ω | b < Upright.field N r 0 i.val ω}
  have he (i : box w) : P.real (E i) ≤ Real.exp (Real.exp 1*(3*r)-b) := by
    obtain ⟨hi,hp⟩ := I.2.2.2.1.2 (3/4) (by constructor <;> norm_num) Ω P N H
      (initialWindow r) i.val .output 0 1 zero_le_one
    simp only [one_mul,abs_zero,add_zero,span,initialWindow,tsub_zero] at hi hp
    rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos b).le)
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        hi (Real.exp b)).trans hp)
    exact fun _ h => (Real.exp_lt_exp.mpr h).le
  have hsub : field N ⁻¹' high r b (box w) ⊆ ⋃ i, E i := by
    rintro ω ⟨i,hi,h⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun i _ => he i).trans ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (box_card hw) (Real.exp_pos _).le

def looseSize (b cap v : ℝ) :=
  max 1 (max (8*v) (max (8*(2/cap+3)/b^2) ((2+6*Real.exp 1)/b)))

lemma crude_scale (hb : 0 < b) (_hc : 0 < cap) (hv : 0 ≤ v) (hr : (1:ℝ) ≤ r)
    (hz : 1 ≤ z) (hd : looseSize b cap v * r ≤ D) (hw : w ≤ D/cap) :
    (2*w+3)*Real.exp (Real.exp 1*(3*r)-(z*(b*D)+r*v)) ≤ Real.exp (-z) := by
  have hq : looseSize b cap v ≤ D :=
    (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hr).trans hd
  unfold looseSize at hq hd
  obtain ⟨hD,_,hs,_⟩ := (show 1 ≤ D ∧ 8*v ≤ D ∧ 8*(2/cap+3)/b^2 ≤ D ∧
      (2+6*Real.exp 1)/b ≤ D by simpa only [max_le_iff] using hq)
  have he : (2*w+3) ≤ Real.exp (b*D/2) := by
    have hd' := zero_le_one.trans hD
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hb)).mp hs) hd'
    have h₂ : 2*w+3 ≤ (b*D/2)^2 / 2 := by
      rw [div_eq_mul_inv] at hw
      rw [div_eq_mul_inv] at h₁
      linarith only [hw,h₁,hD]
    simpa only [show (2:ℕ).factorial = 2 from rfl,Nat.cast_ofNat] using
      h₂.trans (Real.pow_div_factorial_le_exp (b*D/2) (by positivity) 2)
  have ht : (2+6*Real.exp 1)/b * r ≤ D := le_trans (mul_le_mul_of_nonneg_right
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (zero_le_one.trans hr)) hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at ht
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hm : 1 ≤ b*D := by linarith only [hr,ht,mul_nonneg (Real.exp_pos 1).le (zero_le_one.trans hr)]
  linarith only [hr,ht,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hm),
    mul_nonneg (zero_le_one.trans hr) hv]

end TetrominoDeposition.Sh.UprightScales.Mult
