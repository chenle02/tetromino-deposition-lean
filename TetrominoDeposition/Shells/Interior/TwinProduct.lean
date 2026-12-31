/-
Le Chen. Independence of localized events on a fixed subset of panels in two fields. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinSection
import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {J : Finset ℕ} {a t : ℝ}
  {E : ↥J → Set Cell.Copies}

lemma twin_sections (ht : 0 < t)
    (hl : ∀ j, PairLocal (a+j.val*t) (a+j.val*t+t) (E j))
    {X : AxisZ} (hX : RegularAxis X) :
    twinSection D (⋂ j, E j) X = ∏ j, twinSection D (E j) X := by
  let s (j : ↥J) := {Y : AxisZ | (X,Y) ∈ E j}
  have h (j) : LocalSet (a+j.val*t) (a+j.val*t+t) (s j) := (hl j _ hX).2
  let g (j) := (s j).indicator (1 : AxisZ → ℝ)
  have hi : iIndepFun g D.μ := twin_indep D ht
    (fun j => measurable_const.indicator (h j).1) (fun j => (h j).indicator)
  have hu := hi.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => {(1:ℝ)}) (fun _ _ => measurableSet_singleton _)
  have he (i) : g i ⁻¹' {1} = s i := by
    ext Y
    exact Set.indicator_eq_one_iff_mem ℝ
  simp only [he] at hu
  have hs : {Y : AxisZ | (X,Y) ∈ ⋂ j, E j} = ⋂ j ∈ Finset.univ, s j := by
    ext Y
    simp only [mem_ofPred_eq,mem_iInter,Finset.mem_univ,forall_const,s]
  unfold twinSection
  rw [hs,measureReal_def,hu,ENNReal.toReal_prod]
  rfl

lemma twin_product (ht : 0 < t) (hm : ∀ j, MeasurableSet (E j))
    (hl : ∀ j, PairLocal (a+j.val*t) (a+j.val*t+t) (E j)) :
    (D.μ.prod D.μ).real (⋂ j, E j) = ∏ j, (D.μ.prod D.μ).real (E j) := by
  let g j := twinSection D (E j)
  have hg (j) : Measurable (g j) := twinSection_meas D (hm j)
  have hi : iIndepFun g D.μ :=
    twin_indep D ht hg (fun j => twinSection_local D (hl j))
  have h₀ := MeasurableSet.iInter hm
  rw [← twinSection_integral D h₀]
  refine Eq.trans ?_ ((hi.integral_fun_prod_eq_prod_integral
    (fun j => (hg j).aestronglyMeasurable)).trans ?_)
  · apply integral_congr_ae
    apply (ae_map_iff D.meas.aemeasurable
      (measurableSet_eq_fun (twinSection_meas D h₀) (Finset.measurable_fun_prod Finset.univ (fun j _ => hg j)))).mpr
    filter_upwards [D.support] with ω hω using twin_sections D ht hl hω.1
  · exact Finset.prod_congr rfl fun j _ => twinSection_integral D (hm j)

end TetrominoDeposition.Shells.Interior
