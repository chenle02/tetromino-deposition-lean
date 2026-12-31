/-
Le Chen. T:sh-order. Use the canonical full marking and identify the common
speed. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.SiteSupply
public import TetrominoDeposition.Sh.AnchorSecantsTarget
public import TetrominoDeposition.Cell.ExpectedScore

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open ProbabilityTheory
universe u

/-- The marking at parameter one is deterministic. Same argument as
Mix.PathSumCount.plain_clocks, here for the square's full marking. -/
lemma mark_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) : MarkedClocks 1 P N (fun _ => full) := by
  refine ⟨h,measurable_const,indepFun_const_right _ _,?_,fun j => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A _
    by_cases hA : ∀ i ∈ S, true ∈ A i
    · rw [Finset.prod_congr rfl fun i hi => show P ((fun _ => full i) ⁻¹' A i) = 1 by
        rw [show (fun _ : Ω => full i) ⁻¹' A i = univ from
          preimage_const_of_mem (hA i hi), measure_univ], Finset.prod_const_one]
      rw [show (⋂ i ∈ S, (fun _ : Ω => full i) ⁻¹' A i) = univ from
        eq_univ_of_forall fun ω => mem_iInter₂.mpr hA, measure_univ]
    · push Not at hA
      obtain ⟨i,hi,hA⟩ := hA
      have hz : (fun _ : Ω => full i) ⁻¹' A i = ∅ := preimage_const_of_notMem hA
      rw [Finset.prod_eq_zero hi (by rw [hz, measure_empty])]
      exact measure_mono_null (biInter_subset_of_mem hi) (by rw [hz, measure_empty])
  · rw [bernoulliMeasure_one]
    exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

lemma physical_speed (h : AnchorSecants.{u}) :
    ∃ v : ℝ, 0 ≤ v ∧ OnClocks.{u} v := by
  obtain ⟨g,_,hs,_⟩ := h
  refine ⟨max (g 0) 0, le_max_right _ _, ?_⟩
  intro Ω _ P _ N hc
  rw [← (hs Ω P N hc).1, max_eq_left]
  unfold anchorSpeed Cell.velocity Cell.lineSpeed
  apply div_nonneg _ (by norm_num)
  apply Real.sSup_nonneg
  rintro _ ⟨m,rfl⟩
  apply div_nonneg _ (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [Cell.search_event hc] with x hx
  exact Cell.lineScore_nonneg hx.1 hx.2

end TetrominoDeposition.Sh.Contacts
