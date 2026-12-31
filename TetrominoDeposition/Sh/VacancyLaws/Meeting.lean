/- Le Chen. X1b. The meeting mass identity for separated sources, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Fresh

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory Exchange Exchange.PriceIdentity Cell
open scoped ENNReal
namespace Count
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources}

lemma cuts_valid (T : Time) : ∀ᵐ o ∂cuts 1 T, o.1 ∈ Ioo 0 (T:ℝ) := by
  have h : ∀ᵐ t ∂(ENNReal.ofReal 1 • volume.restrict (Ioo 0 (T:ℝ))), t ∈ Ioo 0 (T:ℝ) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma cut_value (hN : Clocks P N) (ht : 0 < T) (hs : Separated A B) :
    AEStronglyMeasurable (fun z : Cut × Ω => Y (N z.2) T A B z.1) ((cuts 1 T).prod P) ∧
    (∫⁻ z, ENNReal.ofReal (Y (N z.2) T A B z.1) ∂(cuts 1 T).prod P) =
      P {ω | meets (N ω) T A B} := by
  obtain ⟨f,hf,ef⟩ := readY hN T A B
  have he : f =ᵐ[(cuts 1 T).prod P] (fun z => Y (N z.2) T A B z.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cuts_valid T),
      Measure.quasiMeasurePreserving_snd.ae (search_event hN)] with z ho hn
    exact ef z.2 hn.1 z.1 ho
  refine ⟨hf.aestronglyMeasurable.congr he,?_⟩
  have hF : Measurable (fun o : Cut => ∫⁻ ω, ENNReal.ofReal (f (o,ω)) ∂P) :=
    Measurable.lintegral_prod_right hf.ennreal_ofReal
  have heq : (fun z => ENNReal.ofReal (f z)) =ᵐ[(cuts 1 T).prod P]
      (fun z => ENNReal.ofReal (Y (N z.2) T A B z.1)) :=
    he.mono fun _ hz => congrArg ENNReal.ofReal hz
  rw [← lintegral_congr_ae heq,lintegral_prod _ hf.ennreal_ofReal.aemeasurable,
    (total_int hN ht hs).2]
  unfold cuts
  rw [lintegral_prod_symm _ hF.aemeasurable,lintegral_count]
  refine tsum_congr fun i => ?_
  rw [ENNReal.ofReal_one,one_smul]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
  refine Eq.trans ?_ (y_int hN i h)
  apply lintegral_congr_ae
  filter_upwards [search_event hN] with ω hω
  exact congrArg ENNReal.ofReal (ef ω hω.1 (s,i) h)

end Count

open TetrominoDeposition.Sh.Vacancy.Count
universe u

theorem meetingLaw (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (hN : Clocks P N)
    (T : Time) (ht : 0 < T) (A B : Sources) (hs : Separated A B) :
    MeetingLaw P N T A B := by
  obtain ⟨hm,he⟩ := cut_value hN ht hs
  let F : Cut × Ω → ℝ := fun z => Y (N z.2) T A B z.1
  have hn : 0 ≤ᵐ[(cuts 1 T).prod P] F := Filter.Eventually.of_forall fun z => y_pos _ _
  have hi : Integrable F ((cuts 1 T).prod P) :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt (measure_lt_top _ _))⟩
  refine ⟨(total_int hN ht hs).1,hi,?_⟩
  calc
    _ = ∫ z, F z ∂(cuts 1 T).prod P := (integral_prod F hi).symm
    _ = _ := by
      rw [integral_eq_lintegral_of_nonneg_ae hn hm]
      exact congrArg ENNReal.toReal he

end TetrominoDeposition.Sh.Vacancy
