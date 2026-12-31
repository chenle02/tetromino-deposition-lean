/- Le Chen. Backward age, quiet cuts and reflection into physical time. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Reader
public import TetrominoDeposition.Sh.VacancyLawsTarget
import TetrominoDeposition.Cell.QuietCut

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


lemma gain_nonneg (p : ℤ → Pair) (f : ℤ → ℝ) : 0 ≤ gainAt p f := by
  unfold gainAt
  dsimp only
  split
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · exact le_rfl

lemma quiet_cut (H : Inputs.{u}) (hN : Clocks P N) {r : ℝ} (hr : r ∈ Ioo 0 (t:ℝ))
    (n : ℕ) : ∀ᵐ ω ∂P, atAge (N ω) t (point 0) (point n) r =
      field (N ω) t ((t:ℝ)-r).toNNReal n := by
  have hq : ∀ᵐ ω ∂P, ∀ i, ¬ring (N ω) i (t-r.toNNReal) :=
    ae_all_iff.mpr fun i => Cell.quiet_at hN i _
  have hs : r.toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hr.1.le]; exact hr.2.le
  have e : ((t:ℝ)-r).toNNReal = t-r.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le),NNReal.coe_sub hs,
      Real.coe_toNNReal _ hr.1.le]
  filter_upwards [H.layer.1.2 Ω P N hN,hq] with ω hx h
  simp only [atAge,Sh.Vacancy.face,ite_eq_right (Real.toNNReal_pos.mpr hr.1).ne',field,
    Sh.Vacancy.rows,e,Sh.Vacancy.silent_arrival hx.1 tsub_le_self h,
    Sh.Vacancy.silent_cont hx.1 h]

lemma reflect_integral (T : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioo 0 T, f (T-r)) = ∫⁻ s in Ioc 0 T, f s := by
  have hme : Measurable (fun r => T-r) := by fun_prop
  let e : ℝ ≃ᵐ ℝ := ⟨⟨fun r => T-r,fun r => T-r,sub_sub_cancel T,sub_sub_cancel T⟩,
    hme,hme⟩
  have hm := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
    (s := Ioo 0 T) measurableSet_Ioo
  have he : (fun r => T-r) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext r
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [he] at hm
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact hm.lintegral_comp_emb e.measurableEmbedding f

lemma physical (H : Inputs.{u}) (hN : Clocks P N) (hn : 1 ≤ n) (a : ℤ)
    (hg : Integrable (fun z : ℝ × Ω => generator (atAge (N z.2) t (point 0) (point n) z.1) a)
      ((volume.restrict (Ioo 0 (t:ℝ))).prod P)) :
    ENNReal.ofReal (integralOn P N t (point 0) (point n) generator 0 t a) =
    ∫⁻ s in Ioc (0:ℝ) t, priceAt P N t n a s := by
  have time_le (r : ℝ) (hr : r ∈ Ioo 0 (t:ℝ)) : ((t:ℝ)-r).toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le)]
    exact sub_le_self _ hr.1.le
  have hpos (r : ℝ) (hr : r ∈ Ioo 0 (t:ℝ)) :
      0 ≤ᵐ[P] (fun ω => generator (atAge (N ω) t (point 0) (point n) r) a) := by
    filter_upwards [H.layer.1.2 Ω P N hN,quiet_cut H hN hr n] with ω hx he
    change 0 ≤ generator _ _
    rw [he,generator_gain (bounded hx.1 (time_le r hr) n) (sorted hx.1 (time_le r hr) hn _)]
    exact gain_nonneg _ _
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 (t:ℝ))]
      (fun r => ∫ ω, generator (atAge (N ω) t (point 0) (point n) r) a ∂P) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact integral_nonneg_of_ae (hpos r hr)
  rw [integralOn,ofReal_integral_eq_lintegral_ofReal hg.integral_prod_left hp,
    ← reflect_integral]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hg.prod_right_ae] with r hr hi
  rw [ofReal_integral_eq_lintegral_ofReal hi (hpos r hr)]
  have e := shift_price H hN (time_le r hr) hn a
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le)] at e
  refine Eq.trans (lintegral_congr_ae ?_) e
  filter_upwards [quiet_cut H hN hr n] with ω he
  simp only [he]

end TetrominoDeposition.Sh.AnchorMoment.Hole
