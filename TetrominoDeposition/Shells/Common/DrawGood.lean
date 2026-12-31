/-
Le Chen. The half-probability test is local on every regular input. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.BandDraw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Insertion

instance : IsProbabilityMeasure (uniforms Unit) := by unfold uniforms; infer_instance

def fraction (T : Set (AxisZ × Seeds Unit)) (X : AxisZ) :=
  (uniforms Unit).real {s | (X,s) ∈ T}

lemma fraction_meas {T : Set (AxisZ × Seeds Unit)} (ht : MeasurableSet T) :
    Measurable (fraction T) :=
  (measurable_measure_prodMk_left (ν := uniforms Unit) ht).ennreal_toReal

variable {μ : Measure AxisZ} [IsProbabilityMeasure μ] {ξ : ℝ} {T : Set (AxisZ × Seeds Unit)}

lemma small_fraction (ht : MeasurableSet T) (hp : (μ.prod (uniforms Unit)).real T ≤ ξ/2) :
    1-ξ ≤ μ.real {X | fraction T X < 1/2} := by
  have hi : Integrable (T.indicator (1 : AxisZ × Seeds Unit → ℝ)) (μ.prod (uniforms Unit)) :=
    (integrable_const _).indicator ht
  have he : fraction T = fun X => ∫ s, T.indicator 1 (X,s) ∂uniforms Unit := by
    funext X
    have hm : MeasurableSet {s | (X,s) ∈ T} := ht.preimage measurable_prodMk_left
    have heq : (fun s => T.indicator (1 : AxisZ × Seeds Unit → ℝ) (X,s)) =
        {s | (X,s) ∈ T}.indicator 1 := by
      funext s
      by_cases h : (X,s) ∈ T <;> simp [h]
    rw [heq,integral_indicator_one hm]
    rfl
  have hI : Integrable (fraction T) μ := by rw [he]; exact hi.integral_prod_left
  have hu := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[μ] fraction T from Eventually.of_forall fun _ => measureReal_nonneg) hI (1/2)
  have hh : (∫ X, fraction T X ∂μ) ≤ ξ/2 := by
    rw [he,← integral_prod _ hi,integral_indicator_one ht]
    exact hp
  have heq : {X | fraction T X < 1/2} = {X | 1/2 ≤ fraction T X}ᶜ :=
    Set.ext fun _ => by simp
  rw [heq,probReal_compl_eq_one_sub (measurableSet_le measurable_const (fraction_meas ht))]
  linarith only [hu,hh]

lemma good_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    {F : AxisZ × Seeds Unit → AxisZ} {H : Set AxisZ} {R : Diameter.Region}
    (ht : MeasurableSet T) (hp : (μ.prod (uniforms Unit)).real T ≤ ξ/2)
    (hl : ∀ s, R.Local (fun X => (X,s) ∈ T))
    (he : ∀ᵐ w ∂P.prod (uniforms Unit), (f w.1,w.2) ∈ T ↔ F (f w.1,w.2) ∉ H) :
    ∃ G : Set AxisZ, MeasurableSet G ∧ R.Local (fun X => X ∈ G) ∧ 1-ξ ≤ μ.real G ∧
      ∀ᵐ ω ∂P, f ω ∈ G → 1/2 ≤ (uniforms Unit).real {s | F (f ω,s) ∈ H} := by
  refine ⟨{X | fraction T X < 1/2},measurableSet_lt (fraction_meas ht) measurable_const,?_,
    small_fraction ht hp,?_⟩
  · intro X Y hx hy h
    have hxy : {s | (X,s) ∈ T} = {s | (Y,s) ∈ T} :=
      Set.ext fun s => Iff.of_eq (hl s X Y hx hy h)
    change (fraction T X < 1/2) = (fraction T Y < 1/2)
    rw [fraction,fraction,hxy]
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hω hgood
  have hm : MeasurableSet {s | (f ω,s) ∈ T} := ht.preimage measurable_prodMk_left
  have ha : {s | F (f ω,s) ∈ H} =ᵐ[uniforms Unit] {s | (f ω,s) ∈ T}ᶜ := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hω] with s h
    change F (f ω,s) ∈ H ↔ (f ω,s) ∉ T
    exact (h.not.trans not_not).symm
  rw [measureReal_congr ha,probReal_compl_eq_one_sub hm]
  change (uniforms Unit).real {s | (f ω,s) ∈ T} < 1/2 at hgood
  linarith only [hgood]

end TetrominoDeposition.Shells.Common
