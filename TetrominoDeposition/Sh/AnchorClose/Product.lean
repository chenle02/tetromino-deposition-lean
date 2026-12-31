/- Le Chen. V.3. Factor both coordinates on a fixed set of panels. Book, Chapters 16 and 20.
Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Independence
import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : World Ω) {J : Finset ℕ} {a t : ℝ}
  {E : ↥J → Set Cell.Copies}

lemma section_product (ht : 0 < t)
    (hl : ∀ j, PairLocal (a+j.val*t) (a+j.val*t+t) (E j))
    {X : AxisZ} (hX : RegularAxis X) :
    sectionMass D (⋂ j, E j) X = ∏ j, sectionMass D (E j) X := by
  let s (j : ↥J) := {Y : AxisZ | (X,Y) ∈ E j}
  have h (j) : LocalSet (a+j.val*t) (a+j.val*t+t) (s j) := (hl j _ hX).2
  let g (j) := (s j).indicator (1 : AxisZ → ℝ)
  have hi : iIndepFun g D.μ := panel_indep D ht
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
  unfold sectionMass
  rw [hs,measureReal_def,hu,ENNReal.toReal_prod]
  rfl

lemma panel_product (ht : 0 < t) (hm : ∀ j, MeasurableSet (E j))
    (hl : ∀ j, PairLocal (a+j.val*t) (a+j.val*t+t) (E j)) :
    (D.μ.prod D.μ).real (⋂ j, E j) = ∏ j, (D.μ.prod D.μ).real (E j) := by
  let g j := sectionMass D (E j)
  have hg (j) : Measurable (g j) := sectionMass_meas D (hm j)
  have hi : iIndepFun g D.μ :=
    panel_indep D ht hg (fun j => sectionMass_local D (hl j))
  have h₀ := MeasurableSet.iInter hm
  rw [← sectionMass_integral D h₀]
  refine Eq.trans ?_ ((hi.integral_fun_prod_eq_prod_integral
    (fun j => (hg j).aestronglyMeasurable)).trans ?_)
  · apply integral_congr_ae
    apply (ae_map_iff D.meas.aemeasurable
      (measurableSet_eq_fun (sectionMass_meas D h₀)
        (Finset.measurable_fun_prod Finset.univ (fun j _ => hg j)))).mpr
    filter_upwards [D.support] with ω hω using section_product D ht hl hω.1
  · exact Finset.prod_congr rfl fun j _ => sectionMass_integral D (hm j)

end TetrominoDeposition.Sh.SquareClose
