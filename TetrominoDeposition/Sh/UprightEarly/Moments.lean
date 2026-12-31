/- Le Chen. I12b. Crude moments. Integration adapted from CutMass.CrudeMoments. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TetrominoDeposition.Sh.UprightEarly.Bound
public import TetrominoDeposition.Mix.NearCuts.Moments

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open scoped ENNReal

/-- The same constant works after either normalization. The hypothesis only
requires a measurable version, since cut readers agree on good clocks. -/
lemma of_tails {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ) (A : ℝ), 0 < A → AEStronglyMeasurable X P →
      (∀ y : ℝ, 0 ≤ y →
        P.real {ω | 10^12 * A * (1+y)^4 < ‖X ω‖} ≤ 300 * Real.exp (-2*y)) →
      MemLp X (ENNReal.ofReal p) P ∧ lpNorm X (ENNReal.ofReal p) P ≤ C * A := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨B,hB,h⟩ := Mix.NearCuts.moment_of_tails.{u} hp
  refine ⟨B^(1/p) * 10^12, by positivity, ?_⟩
  intro Ω _ P _ X A hA hX ht
  let K := (10:ℝ)^12 * A
  have hK : 0 < K := by unfold K; positivity
  have hi := h P (fun ω => ‖hX.mk X ω‖ₑ) K 1 hX.measurable_mk.eNorm hK le_rfl (by
    intro y hy
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (ht y hy)
    apply le_of_eq
    unfold Measure.real
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [hω, ← ofReal_norm]
    rw [← not_le, ENNReal.ofReal_le_ofReal_iff (by positivity), not_le])
  have hZ : (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal ((B^(1/p) * K)^p) := by
    rw [Real.mul_rpow (by positivity) hK.le, ← Real.rpow_mul hB.le,
      one_div_mul_cancel hp'.ne',Real.rpow_one]
    rw [Real.one_rpow, mul_one] at hi
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hi
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [hω]
  have hn : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B^(1/p) * K) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp')
      ENNReal.ofReal_ne_top hX, ENNReal.toReal_ofReal hp'.le]
    exact Mix.NearCuts.lpSize_le (Z := fun ω => ‖X ω‖ₑ) hp (by positivity) hZ
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hp').ne').mpr
    (hn.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm, mul_assoc _ ((10:ℝ)^12)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans
    (ENNReal.toReal_ofReal (by positivity)).le

theorem crude (A : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) :
    Crude.{u} S := by
  intro C₀ c₀ p hC _ hp
  obtain ⟨n₀,hn₀,hstart⟩ := starts (c₀ := c₀) hs hC
  obtain ⟨C,hc,hbound⟩ := of_tails.{u} hp
  refine ⟨C,n₀,hc,hn₀,?_⟩
  intro d hn hd D _ Ω _ P _ N hN
  have ht := hd.1.trans hd.2.1
  have ht' : 0 < (d.H:ℝ) := zero_lt_one.trans_le ht
  apply hbound P _ _ (by positivity) (count_meas A hN d D)
  intro y hy
  obtain ⟨K,J,_,_,hv⟩ := sizeVersions A d
  have h := size_tail A (hstart d hn hd) hv hN ht (y := 64*y + 256) (by linarith)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)) (h.trans ?_)
  · filter_upwards [(depth_and_good hN).2] with ω hm hω
    change _ < ‖d.count D (N ω)‖ at hω
    obtain ⟨_,_,_,_,_,_,_,_,he⟩ := (hv _ hm).2.1
    have hj : 0 ≤ J (N ω) := by rw [he]; positivity
    change 2000*(d.H:ℝ)+(64*y+256) < max (K (N ω)+J (N ω)) (d.portSize (N ω))
    by_contra! hh
    have hk := (le_max_left _ _).trans hh
    have hr : (d.H:ℝ) ≤ (d.H:ℝ)*(1+y) := by nlinarith
    have hz : K (N ω) ≤ 3000*((d.H:ℝ)*(1+y)) := by nlinarith only [hk,hj,ht,hy,mul_le_mul_of_nonneg_right ht hy]
    refine hω.not_ge ((count_le (hv _ hm) hr (ht.trans hr) hz D).trans ?_)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
      (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity) (by positivity)
  · rw [show -(1/32:ℝ)*(64*y+256) = -8+ -2*y by ring,Real.exp_add,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 8]

end TetrominoDeposition.Sh.Upright.Cuts
