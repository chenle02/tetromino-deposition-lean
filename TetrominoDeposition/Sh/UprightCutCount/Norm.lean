/- Le Chen. I12b sharp. Pass from integer moments to every real norm in the target. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Integer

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

theorem sharp {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hV : Swaps.Estimates.{u} S (v 0)) (hE : Counting.Estimate.{u} S (v 0))
    (hRead : Readers) (hSize : SizeTails.{u} S) (hCrude : Crude.{u} S) (hEarly : Cuts.Early.{u} S) :
    Sharp.{u} S := by
  intro C₀ c₀ D p ε hC₀ hc₀ hD hp hε
  have hp0 := zero_lt_one.trans_le hp
  let k := ⌈p⌉₊
  obtain ⟨C,n₀,hC,hn₀,h⟩ := integer_bound hS hV hE hRead hSize hCrude hEarly
    hC₀ hc₀ hD hε (k := k) (Nat.ceil_pos.mpr hp0)
  refine ⟨1+C,n₀,by positivity,hn₀,?_⟩
  intro d hn hd Ω _ P _ N hN
  have hn1 := Real.one_le_rpow hd.1 hε.le
  have hf := h d hn hd Ω P N hN
  refine norm_of_moment (A := (1+C)*d.n^ε) hp (mul_nonneg (by positivity)
    (zero_le_one.trans hn1)) (measured hRead hN d D) ?_
  calc _ ≤ ∫⁻ ω, 1 + ‖d.count D (N ω)‖ₑ ^ k ∂P :=
          lintegral_mono fun _ => Exchange.power_nat hp0.le (Nat.le_ceil p)
       _ = 1 + ∫⁻ ω, ‖d.count D (N ω)‖ₑ ^ k ∂P := by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
       _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (C * d.n ^ ε) :=
          add_le_add (by rw [ENNReal.ofReal_one]) hf
       _ ≤ _ := by
          rw [← ENNReal.ofReal_add zero_le_one (mul_nonneg hC.le (zero_le_one.trans hn1))]
          apply ENNReal.ofReal_le_ofReal
          exact (show 1+C*d.n^ε ≤ (1+C)*d.n^ε by linarith).trans
            (Real.self_le_rpow_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn1) hp)

end TetrominoDeposition.Sh.Upright.Cuts.B2
