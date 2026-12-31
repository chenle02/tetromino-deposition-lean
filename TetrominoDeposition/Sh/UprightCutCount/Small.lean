/- Le Chen. I12b sharp. Pay for all bad events with the crude moment of order twice the desired integer. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TetrominoDeposition.Sh.UprightCutCountTarget
public import TetrominoDeposition.Exchange.CutsClosure
public import TetrominoDeposition.Mix.NearCuts.Moments

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {p A : ℝ}

omit [IsProbabilityMeasure P] in
lemma moment_of_norm (hp : 0 < p) (hA : 0 ≤ A)
    (hf : MemLp f (ENNReal.ofReal p) P) (hh : lpNorm f (ENNReal.ofReal p) P ≤ A) :
    ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (A^p) := by
  have h := ENNReal.ofReal_le_ofReal hh
  rw [ofReal_lpNorm hf,eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp,← ENNReal.ofReal_rpow_of_nonneg hA hp.le]
  exact ENNReal.rpow_le_rpow h hp.le

omit [IsProbabilityMeasure P] in
lemma norm_of_moment (hp : 1 ≤ p) (hA : 0 ≤ A) (hf : AEStronglyMeasurable f P)
    (hh : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (A^p)) :
    MemLp f (ENNReal.ofReal p) P ∧ lpNorm f (ENNReal.ofReal p) P ≤ A := by
  have hp' := zero_lt_one.trans_le hp
  have hn : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal A := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp')
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp'.le]
    exact Mix.NearCuts.lpSize_le (Z := fun ω => ‖f ω‖ₑ) hp hA hh
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hp').ne').mpr
    (hn.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans (ENNReal.toReal_ofReal hA).le

/-- No measurability is needed for the discarded event. -/
lemma discarded {k : ℕ} (hk : 0 < k) {B T n J C₀ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hn : 1 ≤ n) (hT : 0 ≤ T) (ht : T ≤ n^C₀)
    (hJ : 2*C₀*(2*k:ℝ) = J)
    (hf : MemLp f (ENNReal.ofReal ((2*k:ℕ):ℝ)) P)
    (hh : lpNorm f (ENNReal.ofReal ((2*k:ℕ):ℝ)) P ≤ B*T^2)
    {E : Set (Ω × Ω)} (he : (P.prod P) E ≤ ENNReal.ofReal (A*n^(-J))) :
    ∫⁻ w, E.indicator (fun w => ‖f w.2‖ₑ ^ k) w ∂P.prod P ≤
      ENNReal.ofReal (A+B^(2*k)) := by
  have hn0 := one_pos.trans_le hn
  have hsnd : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (P.prod P) P := measurePreserving_snd
  have hnorm : lpNorm (f ∘ Prod.snd) (ENNReal.ofReal ((2*k:ℕ):ℝ)) (P.prod P) ≤ B*T^2 := by
    rw [← toReal_eLpNorm,eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hsnd,toReal_eLpNorm]
    exact hh
  have hm := moment_of_norm (p := ((2*k:ℕ):ℝ)) (by positivity) (by positivity)
    (hf.comp_measurePreserving hsnd) hnorm
  simp only [Function.comp_apply,ENNReal.rpow_natCast,
    Real.rpow_natCast] at hm
  have hm' : ∫⁻ w, ‖f w.2‖ₑ ^ (2*k) ∂P.prod P ≤ ENNReal.ofReal (B^(2*k)*n^J) := by
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hT ht 2) (2*k)).trans ?_
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_mul_natCast hn0.le]
    apply le_of_eq
    congr 1
    push_cast
    rw [← hJ]; ring
  let r := ENNReal.ofReal (n^J)
  let s := ENNReal.ofReal (n^(-J))
  have inv : r*s = 1 := by
    unfold r s
    rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add hn0]
    simp
  have hsm : AEMeasurable (fun w : Ω × Ω => s * ‖f w.2‖ₑ^(2*k)) (P.prod P) :=
    ((hf.comp_measurePreserving hsnd).aestronglyMeasurable.aemeasurable.eNorm.pow_const (2*k)).const_mul s
  calc _ ≤ ∫⁻ w, E.indicator (fun _ => r) w + s*‖f w.2‖ₑ^(2*k) ∂P.prod P := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ E
          · rw [indicator_of_mem hw,indicator_of_mem hw]
            rcases le_total (‖f w.2‖ₑ^k) r with hl|hl
            · exact hl.trans le_self_add
            refine le_trans ?_ le_add_self
            calc _ = s * (r * ‖f w.2‖ₑ^k) := by rw [← mul_assoc,mul_comm s,inv,one_mul]
              _ ≤ _ := by rw [two_mul,pow_add]; gcongr
          · rw [indicator_of_notMem hw]; exact zero_le
       _ ≤ r * ENNReal.ofReal (A*n^(-J)) + s * ENNReal.ofReal (B^(2*k)*n^J) := by
          rw [lintegral_add_right' _ hsm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact add_le_add ((lintegral_indicator_const_le E r).trans (mul_le_mul_right he _))
            (mul_le_mul_right hm' _)
       _ = _ := by
          rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add hA.le (by positivity)]
          change r * (_ * s) + s * (_ * r) = _
          rw [mul_left_comm r,mul_left_comm s,inv,mul_comm s r,inv,mul_one,mul_one]

end TetrominoDeposition.Sh.Upright.Cuts.B2
