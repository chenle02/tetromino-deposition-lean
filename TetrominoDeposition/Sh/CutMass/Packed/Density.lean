/- Le Chen. A4. Transfer one charge with a measurable success certificate and the unconditional law bound. Use the seed probability only on the passing input. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Mass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
  {out : Ω × Y → Counts} {E : Set (Ω × Y)}

lemma density (hn : Measurable N) (ho : Measurable out) (hD : 0 ≤ D)
    (hd : ∀ U : Set Counts, MeasurableSet U →
        (P.prod ν).real (out ⁻¹' U) ≤ D * P.real (N ⁻¹' U))
    {g : Counts → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w, g (out w) ∂P.prod ν) ≤ ENNReal.ofReal D * ∫⁻ ω, g (N ω) ∂P := by
  have hm : (P.prod ν).map out ≤ ENNReal.ofReal D • P.map N := by
    refine Measure.le_iff.mpr fun U hU => ?_
    have hh := ENNReal.ofReal_le_ofReal (hd U hU)
    rw [ENNReal.ofReal_mul hD,ofReal_measureReal,ofReal_measureReal] at hh
    rw [Measure.map_apply ho hU,smul_apply,Measure.map_apply hn hU]
    exact hh
  rw [← lintegral_map hg ho,← lintegral_map hg hn]
  exact (lintegral_mono' (f := g) (g := g) hm le_rfl).trans_eq (lintegral_smul_measure _ g)

lemma compare (hn : Measurable N) (ho : Measurable out) (hD : 0 ≤ D)
    (hd : ∀ U : Set Counts, MeasurableSet U →
        (P.prod ν).real (out ⁻¹' U) ≤ D * P.real (N ⁻¹' U))
    {G : Set Counts} {f g : Counts → ℝ≥0∞} (hg : Measurable g)
    (he : MeasurableSet E) (hf : ∀ n, n ∉ G → f n = 0)
    (hs : ∀ᵐ ω ∂P, N ω ∈ G → 1/2 ≤ ν.real {y | (ω,y) ∈ E})
    (hc : ∀ᵐ w ∂P.prod ν, w ∈ E → N w.1 ∈ G → f (N w.1) ≤ g (out w)) :
    (∫⁻ ω, f (N ω) ∂P) ≤ (2 * ENNReal.ofReal D) * ∫⁻ ω, g (N ω) ∂P := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (density hn ho hD hd hg) bot_le)
  rw [lintegral_prod (fun w => g (out w)) (hg.comp ho).aemeasurable,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono_ae
  filter_upwards [hs,Measure.ae_ae_of_ae_prod hc] with ω hw hv
  by_cases h : N ω ∈ G
  · exact Shells.Count.law_fiber (he.preimage (measurable_const.prodMk measurable_id))
      (hw h) (hv.mono fun _ hh hE => hh hE h)
  · rw [hf _ h]
    exact bot_le

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
