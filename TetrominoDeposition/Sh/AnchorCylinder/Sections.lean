/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Panel
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace LocalPrice

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {δ : ℝ} {A : Set Counts} {a b : ℝ}

/-- Integrate bounds on actual samples. Exceptional sets in the second
sample need only exist separately at each first sample. -/
lemma section_sum (hδ : 0 < δ) (hA : MeasurableSet A) (hn : Clocks P N)
    {M : Ω × Ω → Counts} (hm : Measurable M) (hl : (P.prod P).map M = P.map N)
    (hs : ∀ᵐ w ∂P.prod P, Splice (M w) (N w.1) (N w.2) a b)
    {U : Set Ω} (hu : MeasurableSet U) (hb : P.real U ≤ δ/2)
    (he : ∀ x ∉ U, good (N x) → ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ δ/2 ∧
      ∀ y ∉ E, ∀ n, Splice n (N x) (N y) a b → n ∉ A) :
    P.real {x | N x ∈ A} ≤ δ := by
  let V := M ⁻¹' A
  have hv : MeasurableSet V := hm hA
  have h₀ : P {x | N x ∈ A} = P.prod P V := by
    rw [show P.prod P V = _ from (Measure.map_apply hm hA).symm,hl,Measure.map_apply hn.1 hA]
    rfl
  have h₁ : P.prod P V ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply hv]
    let f := U.indicator (fun _ => (1:ℝ≥0∞))
    have hle : (fun x => P (Prod.mk x ⁻¹' V)) ≤ᵐ[P] (fun x => f x + ENNReal.ofReal (δ/2)) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hs,(depth_and_good hn).2] with x hx hg
      by_cases h : x ∈ U
      · exact (prob_le_one).trans ((show (1:ℝ≥0∞) = f x from
          (indicator_of_mem h (fun _ => (1:ℝ≥0∞))).symm).le.trans le_self_add)
      obtain ⟨E,_,hE,hc⟩ := he x h hg
      have hsub : (Prod.mk x ⁻¹' V) ≤ᵐ[P] E := by
        filter_upwards [hx] with y hy
        exact fun hmem => by_contra fun hne => hc y hne _ hy hmem
      have hbound := ENNReal.ofReal_le_ofReal hE
      rw [ofReal_measureReal] at hbound
      exact (measure_mono_ae hsub).trans (hbound.trans le_add_self)
    refine (lintegral_mono_ae hle).trans ?_
    rw [lintegral_add_left (measurable_const.indicator hu),lintegral_indicator hu,
      setLIntegral_const,one_mul,lintegral_const,measure_univ,mul_one]
    have hu' := ENNReal.ofReal_le_ofReal hb
    rw [ofReal_measureReal] at hu'
    refine (add_le_add_left hu' _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  rw [measureReal_def,h₀,← ENNReal.toReal_ofReal hδ.le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
