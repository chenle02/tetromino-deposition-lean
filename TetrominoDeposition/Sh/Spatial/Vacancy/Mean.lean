/- Le Chen. Product integrability at each prescribed integer price. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Time
public import TetrominoDeposition.Sh.Spatial.Vacancy.Endpoints
public import TetrominoDeposition.Sh.VacancyLaws.AgeTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.AnchorMoment.Hole

open Graphical
open Sh.Vacancy (atAge meanBase generator integralOn base)
open Cell (initialWindow)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : Time} {n : ℕ}


open Sh.Vacancy (Rows Joint absoluteCost Domination MeanChange Telescope last first)

lemma abs_sum (f : ℤ → ℝ) : |∑' j, f j| ≤ ∑' j, |f j| := by
  by_cases h : Summable f
  · simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h.norm
  rw [tsum_eq_zero_of_not_summable h,abs_zero]
  exact tsum_nonneg fun i => abs_nonneg _

lemma cost_bound (D : Rows) (b : ℝ) : |generator D b| ≤ absoluteCost D b := by
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_sum (fun i => first D b i - base D b)))
  exact (abs_sum (fun i => last D b i - base D b)).trans (le_add_of_nonneg_left (abs_nonneg _))

lemma generator_int (H : Inputs.{u}) (hd : Domination.{u}) (hN : Clocks P N)
    (ht : 0 < t) (hn : 1 ≤ n) (hj : Joint t (point 0) (point n)) (b : ℝ) :
    Integrable (fun z : ℝ × Ω => generator (atAge (N z.2) t (point 0) (point n) z.1) b)
      ((volume.restrict (Ioo 0 (t:ℝ))).prod P) := by
  obtain ⟨M,hm,he⟩ := hd anchorVacancy H.layer Ω P N hN t ht _ _ (separate hn)
  obtain ⟨g,hg,hv⟩ := hj.2.2.2.2.1
  let μ := (volume.restrict (Ioo 0 (t:ℝ))).prod P
  have hr : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 (t:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => ⟨h.1.le,h.2.le⟩)
  apply ((hm.mul_const (1+|b|)).comp_snd (volume.restrict (Ioo 0 (t:ℝ)))).mono'
  · apply AEMeasurable.aestronglyMeasurable
    have hmg : Measurable (fun z : ℝ × Ω => g (N z.2,z.1,b)) :=
      hg.comp ((hN.1.comp measurable_snd).prodMk (measurable_fst.prodMk measurable_const))
    refine hmg.aemeasurable.congr ?_
    filter_upwards [hr,Measure.quasiMeasurePreserving_snd.ae (H.layer.1.2 Ω P N hN)] with z hz hx
    exact hv _ hx.1 _ hz b
  filter_upwards [hr,Measure.quasiMeasurePreserving_snd.ae he] with z hz h
  rw [Real.norm_eq_abs]
  exact (cost_bound _ _).trans (h.2 _ hz b)

lemma expectation (H : Inputs.{u}) (htel : Telescope) (hd : Domination.{u}) (hc : MeanChange.{u})
    (hN : Clocks P N) (ht : 0 < t) (hn : 1 ≤ n) (hj : Joint t (point 0) (point n)) (a : ℤ) :
    ENNReal.ofReal (anchorPriceGain P N t n a) = ∫⁻ s in Ioc (0:ℝ) t, priceAt P N t n a s := by
  rw [← endpoints H hN ht hn,
    hc anchorVacancy H.layer htel hd Ω P N hN t ht _ _ (separate hn) hj
      0 t le_rfl t.2 le_rfl]
  exact physical H hN hn a (generator_int H hd hN ht hn hj a)

end TetrominoDeposition.Sh.AnchorMoment.Hole
