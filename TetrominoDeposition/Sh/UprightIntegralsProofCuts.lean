/-
Le Chen. T:sh-order, I12a. Reversing age and integrating in sites. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsTarget
public import TetrominoDeposition.Bar.MeetingIdentityClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Integrals

open Graphical (Time Counts Clocks)
open Bar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Reflection interchanges age and clock time. Only the right endpoint
is present in the physical interval, and it has zero volume. -/
lemma reflect_time (H : ℝ) :
    MeasurePreserving (fun r => H-r) (volume.restrict (Ioc (0:ℝ) H))
      (volume.restrict (Ioo (0:ℝ) H)) := by
  have h := (volume.measurePreserving_sub_left H).restrict_preimage
    (measurableSet_Ioo (a := (0:ℝ)) (b := H))
  have he : (fun r => H-r) ⁻¹' Ioo (0:ℝ) H = Ioo (0:ℝ) H := by
    ext r
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he] at h
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

lemma reorder (P : Measure Ω) [IsProbabilityMeasure P] (H : ℝ) :
    MeasurePreserving (fun p : (ℝ × Ω) × ℤ => ((H-p.1.1,p.2),p.1.2))
      (((volume.restrict (Ioc (0:ℝ) H)).prod P).prod Measure.count)
      ((Exchange.cuts 1 H).prod P) := by
  unfold Exchange.cuts
  rw [ENNReal.ofReal_one,one_smul]
  have h₁ := measurePreserving_prodAssoc (volume.restrict (Ioc (0:ℝ) H)) P
    (Measure.count (α := ℤ))
  have h₂ := (reflect_time H).prod (Measure.measurePreserving_swap
    (μ := P) (ν := Measure.count (α := ℤ)))
  have h₃ := MeasurePreserving.symm _ (measurePreserving_prodAssoc
    (volume.restrict (Ioo (0:ℝ) H)) (Measure.count (α := ℤ)) P)
  exact h₃.comp (h₂.comp h₁)

lemma site_sum {F : ℤ → ℝ} (hf : Integrable F Measure.count) :
    Summable F ∧ ∫ z, F z ∂Measure.count = ∑' z, F z := by
  refine ⟨summable_norm_iff.mp (integrable_count_iff.mp hf),?_⟩
  rw [integral_countable hf]
  simp [measureReal_def]

theorem cut_integral {H : ℝ} {F : Exchange.Cut → Ω → ℝ}
    (hf : Integrable (Function.uncurry F) ((Exchange.cuts 1 H).prod P)) :
    let μ := (volume.restrict (Ioc (0:ℝ) H)).prod P
    let X := fun (w : ℝ × Ω) (z : ℤ) => F (H-w.1,z) w.2
    (∀ᵐ w ∂μ, Summable (X w)) ∧ Integrable (fun w => ∑' z, X w z) μ ∧
    (∫ r in Ioc (0:ℝ) H, ∫ ω, ∑' z, X (r,ω) z ∂P) = ∫ o, ∫ ω, F o ω ∂P ∂Exchange.cuts 1 H := by
  intro μ X
  let g := fun p : (ℝ × Ω) × ℤ => ((H-p.1.1,p.2),p.1.2)
  have hp := reorder P H
  have hi : Integrable (Function.uncurry X) (μ.prod Measure.count) :=
    hp.integrable_comp_of_integrable hf
  have hs := hi.prod_right_ae
  have he : (fun w => ∫ z, X w z ∂Measure.count) =ᵐ[μ] fun w => ∑' z, X w z :=
    hs.mono fun _ hw => (site_sum hw).2
  have hm : Integrable (fun w => ∑' z, X w z) μ := hi.integral_prod_left.congr he
  refine ⟨hs.mono fun _ hw => (site_sum hw).1,hm,?_⟩
  have hmap : (μ.prod Measure.count).map g = (Exchange.cuts 1 H).prod P := hp.map_eq
  have hmeas : AEStronglyMeasurable (Function.uncurry F) ((μ.prod Measure.count).map g) :=
    hmap.symm ▸ hf.aestronglyMeasurable
  rw [← integral_prod (fun w => ∑' z, X w z) hm,← integral_congr_ae he]
  refine (integral_prod _ hi).symm.trans (Eq.trans ?_ (integral_prod _ hf))
  have hmg : AEMeasurable g (μ.prod Measure.count) := hp.measurable.aemeasurable
  rw [← hmap,integral_map hmg hmeas]
  rfl

end TetrominoDeposition.Sh.Upright.Integrals
