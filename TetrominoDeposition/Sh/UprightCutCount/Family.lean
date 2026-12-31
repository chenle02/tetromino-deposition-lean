/- Le Chen. I12b sharp. Pass to X03 on the common normalized family. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Bounds
public import TetrominoDeposition.Sh.UprightCutCount.Small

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

/-- The convention for family data at integer reference sizes. -/
def sampleData (n : ℕ) (ζ a : ℝ) (l : Ordered.Offers) : Data :=
  ⟨n,((n:ℝ)^(1+ζ)).toNNReal,a,l⟩

lemma sampleAllowed (S : Scales) {ζ a : ℝ} (hz : ζ ∈ Ioo (0:ℝ) (1/2))
    (ha : a ∈ Icc 0 (eta S/4)) {n : ℕ} (hn : 1 ≤ (n:ℝ)) {l : Ordered.Offers}
    (hl : l.allowed n (S.W n) a) : (sampleData n ζ a l).Allowed S 4 (1/4) := by
  have ht : ((sampleData n ζ a l).H : ℝ) = (n:ℝ)^(1+ζ) :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨hn,?_,?_,ha,hl.1,fun i => ⟨(hl.2 i).1,?_,(hl.2 i).2.2⟩⟩
  · rw [ht]
    exact Real.self_le_rpow_of_one_le hn (by linarith [hz.1])
  · rw [ht]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hz.2])
  · change 1/4 * (n:ℝ)^(-a) * S.W n ≤ (l.j:ℝ) - l.site i
    rw [show 1/4 * (n:ℝ)^(-a) * S.W n = (n:ℝ)^(-a) * S.W n / 4 by ring]
    exact (hl.2 i).2.1

/-- Family X03 asks for the integral itself. Apply the sharp norm bound
with exponent ε/p before passing to the p-th moment. -/
theorem normalized {S : Scales} (hr : Readers) (hs : Sharp.{u} S) : FamilyCount.{u} S := by
  intro Ω _ P _ N hN ζ a G hz ha _ D p ε hD hp hε
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨C,n₀,hC,hn₀,h⟩ := hs 4 (1/4) D p (ε/p) (by norm_num) (by norm_num) hD hp
    (by positivity)
  refine ⟨C^p,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop n₀] with n hn l hl
  let d := sampleData n ζ a l
  have hd : d.Allowed S 4 (1/4) := sampleAllowed S hz ha (hn₀.trans hn) hl
  obtain ⟨hf,hh⟩ := h d hn hd Ω P N hN
  have hn' := zero_lt_one.trans_le hd.1
  have hi := moment_of_norm hp0 (by positivity) hf hh
  rw [Real.mul_rpow hC.le (by positivity),← Real.rpow_mul hn'.le,
    div_mul_cancel₀ ε hp0.ne'] at hi
  refine (lintegral_mono_ae ?_).trans hi
  filter_upwards [(Graphical.depth_and_good hN).2] with ω hm
  apply ENNReal.rpow_le_rpow _ hp0.le
  rw [Function.comp_apply,count_enorm hr hm]
  refine measure_mono ?_
  rintro ⟨i,x⟩ ⟨_,hq⟩
  have he : (d.H:ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by positivity)
  exact hr.2 d D hD _ hm i x (by rw [he]; exact hq)

end TetrominoDeposition.Sh.Upright.Cuts.B2
