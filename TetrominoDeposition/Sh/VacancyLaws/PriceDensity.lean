/- Le Chen. X1b. Nonnegative price densities and the cut integral. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.PartsTarget
public import TetrominoDeposition.Sh.VacancyLaws.Meeting
public import TetrominoDeposition.Sh.VacancyLaws.MeanChange
public import TetrominoDeposition.Sh.Vacancy.Integral

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory ProbabilityTheory Exchange
open scoped ENNReal NNReal
namespace Prices
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources} {n : Counts}

open MeasureTheory.Measure

lemma gain_total {D : Rows} (h : Balance D) (b : ℝ) :
    (∑' i, ENNReal.ofReal (gain D i b)) = ENNReal.ofReal (gainSum D b) := by
  obtain ⟨J,hJ⟩ := h.1
  exact (ENNReal.ofReal_tsum_of_nonneg (fun i => gain_nn D i b)
    (summable_of_ne_finset_zero (s := J) fun i hi => (hJ b i hi).2.2)).symm

def Reads (N : Ω → Counts) (T : Time) (A B : Sources)
    (F : (Cut × Ω) × ℝ → ℝ≥0∞) :=
  Measurable F ∧ ∀ ω, good (N ω) → ∀ s ∈ Ioo 0 (T:ℝ), ∀ i b,
    F (((s,i),ω),b) = ENNReal.ofReal (gain (atAge (N ω) T A B s) i b)

omit [IsProbabilityMeasure P] in
lemma reader (hN : Clocks P N) (hj : Joint T A B) : ∃ F, Reads N T A B F := by
  choose g mg eg using fun i => (hj.1 i).2.2.2.2.2.2.1
  let H : (Counts × ℝ × ℝ) × ℤ → ℝ := fun z => g z.2 z.1
  have mh : Measurable H := measurable_from_prod_countable_left fun i => mg i
  let Y : (Cut × Ω) × ℝ → (Counts × ℝ × ℝ) × ℤ :=
    fun z => ((N z.1.2,z.1.1.1,z.2),z.1.1.2)
  have my : Measurable Y := ((hN.1.comp measurable_fst.snd).prodMk
    (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk measurable_fst.fst.snd
  exact ⟨_,(mh.comp my).ennreal_ofReal,fun ω h s hs i b =>
    congrArg ENNReal.ofReal (eg i (N ω) h s ⟨hs.1.le,hs.2.le⟩ b)⟩

variable {F : (Cut × Ω) × ℝ → ℝ≥0∞}

lemma price_fiber (hN : Clocks P N) (hv : AnchorVacancy) (ht : 0 < T) (hs : Separated A B)
    (hf : Reads N T A B F) (b : ℝ)
    (hi : Integrable (fun q : ℝ × Ω => gainSum (atAge (N q.2) T A B q.1) b)
      ((volume.restrict (Ioo 0 (T:ℝ))).prod P)) :
    (∫⁻ z, F (z,b) ∂(cuts 1 T).prod P) =
      ENNReal.ofReal (Vacancy.integralOn P N T A B gainSum 0 T b) := by
  have hm : Measurable (fun z => F (z,b)) :=
    hf.1.comp (measurable_id.prodMk measurable_const)
  have hp : 0 ≤ᵐ[(volume.restrict (Ioo 0 (T:ℝ))).prod P]
      (fun q : ℝ × Ω => gainSum (atAge (N q.2) T A B q.1) b) :=
    Filter.Eventually.of_forall fun _ => tsum_nonneg fun _ => gain_nn _ _ _
  unfold Vacancy.integralOn
  rw [← integral_prod _ hi,ofReal_integral_eq_lintegral_ofReal hi hp,
    lintegral_prod _ hi.1.aemeasurable.ennreal_ofReal,
    lintegral_prod _ hm.aemeasurable]
  have mc : Measurable (fun o : Cut => ∫⁻ ω, F ((o,ω),b) ∂P) :=
    Measurable.lintegral_prod_right hm
  unfold cuts
  rw [ENNReal.ofReal_one,one_smul,lintegral_prod _ mc.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s he
  have mi (i : ℤ) : Measurable (fun ω => F (((s,i),ω),b)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_count,← lintegral_tsum (fun i => (mi i).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [Cell.search_event hN] with ω h
  exact (tsum_congr fun i => hf.2 ω h.1 s he i b).trans
    (gain_total (Change.balance hv ht hs h.1 s).2 b)

lemma read_price (hN : Clocks P N) (hv : AnchorVacancy) (ht : 0 < T) (hs : Separated A B)
    (hf : Reads N T A B F) :
    let μ := (cuts 1 T).prod P
    let f := fun z : Cut × Ω => X (N z.2) T A B z.1
    AEStronglyMeasurable f μ ∧ 0 ≤ᵐ[μ] f ∧
      (∫⁻ z, ENNReal.ofReal (f z) ∂μ) = ∫⁻ b : ℝ, ∫⁻ z, F (z,b) ∂μ := by
  let μ := (cuts 1 T).prod P
  let f := fun z : Cut × Ω => X (N z.2) T A B z.1
  let G := fun z => ∫⁻ b : ℝ, F (z,b)
  have gm : Measurable G := Measurable.lintegral_prod_right hf.1
  have h : ∀ᵐ z ∂μ, 0 ≤ f z ∧ G z = ENNReal.ofReal (f z) := by
    unfold μ
    filter_upwards [quasiMeasurePreserving_fst.ae (Count.cuts_valid T),
      quasiMeasurePreserving_snd.ae (Cell.search_event hN)] with z he hn
    have hb := (Change.balance hv ht hs hn.1 z.1.1).2.2.2.1 z.1.2
    refine ⟨hb.2,?_⟩
    exact (lintegral_congr (fun b => hf.2 z.2 hn.1 _ he z.1.2 b)).trans
      (ofReal_integral_eq_lintegral_ofReal hb.1
        (Filter.Eventually.of_forall (gain_nn _ _))).symm
  refine ⟨gm.ennreal_toReal.aestronglyMeasurable.congr ?_,h.mono (fun _ hs' => hs'.1),?_⟩
  · filter_upwards [h] with z hz
    exact (congrArg ENNReal.toReal hz.2).trans (ENNReal.toReal_ofReal hz.1)
  exact (lintegral_congr_ae (show (fun z => ENNReal.ofReal (f z)) =ᵐ[μ] G from
    h.mono fun _ hz => hz.2.symm)).trans
      (lintegral_lintegral_swap (f := fun z b => F (z,b)) hf.1.aemeasurable)

end Prices

end TetrominoDeposition.Sh.Vacancy
