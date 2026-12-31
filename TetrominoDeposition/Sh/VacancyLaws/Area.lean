/- Le Chen. X1b. Counting actual and inserted mergers in mean, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Hits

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

def extra (T : Time) (A B : Sources) (i j : ℤ) (n : Counts) (u : ℝ) :=
  flag T A B i (Ages.Insert.addRing j u.toNNReal n,u.toNNReal)

omit [IsProbabilityMeasure P] in
lemma extra_meas (hN : Clocks P N) (i j : ℤ) :
    Measurable (fun x : ℝ × Ω => extra T A B i j (N x.2) x.1) := by
  have ht : Measurable (fun z : ℝ × Ω => z.1.toNNReal) := continuous_real_toNNReal.measurable.comp measurable_fst
  exact (flag_meas T A B i).comp (((Observe.addRing_meas j).comp
    (ht.prodMk (hN.1.comp measurable_snd))).prodMk ht)

def area (T : Time) (A B : Sources) (P : Measure Ω) (N : Ω → Counts) (i j : ℤ) (s : ℝ) :=
  ∫⁻ ω, extra T A B i j (N ω) ((T:ℝ)-s) ∂P

lemma hits_meas (hN : Clocks P N) (i j : ℤ) :
    AEMeasurable (fun ω => hits T A B i j (N ω)) P :=
  (insert hN j T _ (flag_meas T A B i)).1

lemma hits_int (hN : Clocks P N) (i j : ℤ) :
    ∫⁻ ω, hits T A B i j (N ω) ∂P =
      ∫⁻ s in Ioo 0 (T:ℝ), area T A B P N i j s := by
  have hf : Measurable (fun u : ℝ => ∫⁻ ω, extra T A B i j (N ω) u ∂P) :=
    Measurable.lintegral_prod_right (extra_meas hN i j)
  exact (insert hN j T _ (flag_meas T A B i)).2.trans (lintegral_Ioo_reflect T hf).symm

lemma area_meas (hN : Clocks P N) (i j : ℤ) : Measurable (area T A B P N i j) := by
  have hf : Measurable (fun u : ℝ => ∫⁻ ω, extra T A B i j (N ω) u ∂P) :=
    Measurable.lintegral_prod_right (extra_meas hN i j)
  exact hf.comp (measurable_const.sub measurable_id)

lemma total_int (hN : Clocks P N) (ht : 0 < T) (hs : Separated A B) :
    NullMeasurableSet {ω | meets (N ω) T A B} P ∧
    P {ω | meets (N ω) T A B} =
      ∑' i : ℤ, ∫⁻ s in Ioo 0 (T:ℝ), area T A B P N i i s + area T A B P N i (i+1) s := by
  let E := {ω | meets (N ω) T A B}
  have he : (fun ω => total T A B (N ω)) =ᵐ[P] E.indicator (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [search_event hN] with ω hω
    simp only [total_eq hω.1 ht hs,E,indicator,mem_ofPred_eq]
  have hm (i : ℤ) : AEMeasurable
      (fun ω => hits T A B i i (N ω) + hits T A B i (i+1) (N ω)) P :=
    (hits_meas hN i i).add (hits_meas hN i (i+1))
  have hE : NullMeasurableSet E P :=
    (aemeasurable_indicator_const_iff (1:ℝ≥0∞)).mp ((AEMeasurable.tsum hm).congr he)
  refine ⟨hE,?_⟩
  change P E = _
  rw [← lintegral_indicator_fun_one₀ hE,← lintegral_congr_ae he]
  unfold total
  rw [lintegral_tsum hm]
  refine tsum_congr fun i => ?_
  rw [lintegral_add_left' (hits_meas hN i i),hits_int hN,hits_int hN,
    lintegral_add_left (area_meas hN i i)]

end Count

end TetrominoDeposition.Sh.Vacancy
