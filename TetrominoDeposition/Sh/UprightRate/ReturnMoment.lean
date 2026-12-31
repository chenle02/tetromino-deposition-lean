/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. Iteration and the rate limit.
Adapted from Cell.PowerReturnMoment.gain_moment and moment_bound
with the recursion for the bar.
-/
module

public import TetrominoDeposition.Sh.UprightRate.ReturnCover
import TetrominoDeposition.Sh.AnchorProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

lemma exp_power (h : Clocks P N) {θ : ℝ} (hθ : 0 ≤ θ) (m k : ℕ) :
    ∫ ω, Real.exp (θ * height N (k*m) ω) ∂P ≤
      Real.exp (Real.log (∫ ω, endWeight N θ m ω ∂P) * k) := by
  induction k with
  | zero =>
    rw [zero_mul,Nat.cast_zero,mul_zero,Real.exp_zero]
    have he : (fun ω => Real.exp (θ * height N 0 ω)) =ᵐ[P] fun _ => 1 := by
      filter_upwards [(depth_and_good h).2] with ω hn
      have e := BK.zero_score hn 0 0
      rw [BK.PaidScore,straight_eq hn le_rfl] at e
      unfold height
      rw [Nat.cast_zero,show free (N ω) 0 0 = 0 from e,mul_zero,Real.exp_zero]
    rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]
  | succ k ih =>
    have hpos : 0 < ∫ ω, endWeight N θ m ω ∂P := zero_lt_one.trans_le (endWeight_one h m hθ)
    simp only [height,Nat.succ_mul,Nat.cast_add,Nat.cast_succ,mul_add,mul_one,Real.exp_add,
      Real.exp_log hpos]
    refine (exp_step h hθ m ((k*m : ℕ) : Time)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ih hpos.le

lemma gain_moment (h : Clocks P N) {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (y : ℝ) (k : ℕ) :
    Real.exp (θ * ((Growth.speed P N 0 + y) * ((k*m : ℕ) : ℝ))) *
        gainProb P N y (k*m) ≤
      Real.exp (Real.log (∫ ω, endWeight N θ m ω ∂P) * k) := by
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (height_int h hθ.le ((k*m : ℕ) : Time))
    (Real.exp (θ * ((Growth.speed P N 0 + y) * ((k*m : ℕ) : ℝ))))
  refine le_trans ?_ (hmark.trans (exp_power h hθ.le m k))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hw =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hθ.le))) (Real.exp_pos _).le

/-- E:power-mgf, for every m ≥ 1 and θ ≥ 0, with the mean weight of one block. -/
theorem moment_bound (hI : BarRate.{u} I) (h : Clocks P N) {θ y : ℝ}
    (h0 : 0 ≤ θ) (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (m * (θ * (Growth.speed P N 0 + y) - I y)) ≤
      ∫ ω, endWeight N θ m ω ∂P := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hW := endWeight_one h m h0
  rcases h0.eq_or_lt with rfl | hθ
  · have hI0 : 0 ≤ I y := by
      have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 hy.le) hy.le
      rwa [hI.2.1] at this
    refine le_trans (Real.exp_le_one_iff.2 ?_) hW
    rw [zero_mul, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hm'.le (neg_nonpos.2 hI0)
  obtain ⟨hpos,-,hlim⟩ := hI.1 Ω P N h y hy
  have sub : Tendsto (fun k : ℕ => (k+1)*m) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hm)) tendsto_id
  have key : m * (θ * (Growth.speed P N 0 + y) - I y) ≤
      Real.log (∫ ω, endWeight N θ m ω ∂P) := by
    refine le_of_tendsto' (((hlim.comp sub).const_sub
      (θ * (Growth.speed P N 0 + y))).const_mul (m:ℝ)) fun k => ?_
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    have g := hpos ((k+1)*m) (Nat.mul_pos k.succ_pos hm)
    have a := Real.log_le_log (mul_pos (Real.exp_pos _) g) (gain_moment h hθ m y (k+1))
    rw [Real.log_mul (Real.exp_pos _).ne' g.ne', Real.log_exp, Real.log_exp] at a
    simp only [comp_apply, BarTest.cost]
    generalize Real.log (gainProb P N y ((k+1)*m)) = l at a ⊢
    push_cast at a ⊢
    have e : (m:ℝ) * (θ * (Growth.speed P N 0 + y) - -(l / (((k:ℝ)+1)*m))) =
        (θ * ((Growth.speed P N 0 + y) * (((k:ℝ)+1)*m)) + l) / ((k:ℝ)+1) := by
      field_simp
      ring
    rw [e, div_le_iff₀ hk]
    exact a
  exact (Real.le_log_iff_exp_le (by linarith)).1 key

end Return

end TetrominoDeposition.Sh.Upright.Gain
