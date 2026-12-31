/-
Le Chen. Width estimates for both launch counts. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.RangeRecursion
public import TetrominoDeposition.Ring.SpeedClosure
public import TetrominoDeposition.Ring.ResetClosure
public import TetrominoDeposition.Ring.PoissonBounds
public import TetrominoDeposition.Cell.RandomIndexSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

lemma measurable_peak : Measurable (peak (L := L)) := by
  apply measurable_of_Iic
  intro c
  have he : peak ⁻¹' Iic c = {h : Surface L | ∀ x, h x ≤ c} := by
    ext h
    simp [peak, Finset.sup'_le_iff]
  rw [he]
  exact test_forall fun x => measurableSet_le (measurable_pi_apply x) measurable_const

lemma measurable_low : Measurable (low (L := L)) := by
  apply measurable_of_Ici
  intro c
  have he : low ⁻¹' Ici c = {h : Surface L | ∀ x, c ≤ h x} := by
    ext h
    simp [low, Finset.le_inf'_iff]
  rw [he]
  exact test_forall fun x => measurableSet_le measurable_const (measurable_pi_apply x)

lemma measurable_halfRange : Measurable (halfRange (L := L)) :=
  (measurable_peak.sub measurable_low).div_const 2

lemma measurable_mean : Measurable (mean (L := L)) :=
  (Finset.measurable_fun_sum Finset.univ (f := fun x (h : Surface L) => h x)
    fun x _ => measurable_pi_apply x).div_const (L : ℝ)

lemma measurable_widthSq : Measurable (widthSq (L := L)) :=
  (Finset.measurable_fun_sum Finset.univ
    (f := fun x (h : Surface L) => (h x - mean h)^2)
    fun x _ => ((measurable_pi_apply x).sub measurable_mean).pow_const 2).div_const (L : ℝ)

lemma widthSq_nonneg (h : Surface L) : 0 ≤ widthSq h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure Mark}

/-- Transfer the range estimate to the width for any measurable random profile. -/
lemma spread_of_bound {H : Ω → Surface L} (hm : Measurable H)
    (hr : Integrable (fun ω => halfRange (H ω)^2) P)
    (hb : (∫ ω, halfRange (H ω)^2 ∂P) ≤ rangeBound L μ) :
    Spread μ P H := by
  have hw : Integrable (widthSq ∘ H) P := by
    refine hr.mono' (measurable_widthSq.comp hm).aestronglyMeasurable ?_
    filter_upwards with ω
    change ‖widthSq (H ω)‖ ≤ halfRange (H ω)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (widthSq_nonneg _)]
    exact width_le_halfRange _
  exact ⟨hw,hr,integral_mono hw hr (fun _ => width_le_halfRange _),hb⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

/-- The uniform estimate survives every independent count with a second moment. -/
lemma spread_index (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (h : IID P (letterLaw L μ) Z) {N : Ω → ℕ} (mn : Measurable N)
    (hi : IndepFun N Z P) (hn : MemLp (fun ω => (N ω : ℝ)) 2 P) :
    Spread μ P (fun ω => height (Z ω) (N ω)) := by
  let H := fun ω => height (Z ω) (N ω)
  have mh : Measurable H := (height_meas L).comp (mn.prodMk h.1)
  have hr : MemLp (halfRange ∘ H) 2 P := by
    refine (hn.const_mul 2).mono' (measurable_halfRange.comp mh).aestronglyMeasurable ?_
    filter_upwards [h.fits_ae ha] with ω hw
    have hlo : 0 ≤ low (H ω) :=
      Finset.le_inf' _ _ fun x _ => run_grows (hw (N ω)) 0 x
    obtain ⟨x,hx⟩ := peak_attained (H ω)
    have hhi : H ω x ≤ 4 * (N ω : ℝ) := by
      simpa only [H, height, List.length_map, List.length_range] using run_bound (hw (N ω)) x
    change ‖halfRange (H ω)‖ ≤ 2 * (N ω : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (halfRange_nonneg _), halfRange, hx]
    linarith only [hlo,hhi]
  refine spread_of_bound mh hr.integrable_sq ?_
  let Y (n : ℕ) (ω : Ω) := halfRange (height (Z ω) n)^2
  have hy (n : ℕ) : IndepFun N (Y n) P := by
    have hm : Measurable (fun z : ℕ → Letter L => height z n) :=
      (height_meas L).comp (measurable_const.prodMk measurable_id)
    exact hi.comp measurable_id ((measurable_halfRange.comp hm).pow_const 2)
  have he (n : ℕ) : (∫ ω, Y n ω ∂P) ≤ rangeBound L μ :=
    (prefix_integral h n (fun p => halfRange p ^ 2)).trans_le (count_range ha hp h n)
  have hb : 0 ≤ rangeBound L μ := by
    unfold rangeBound
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  refine (Cell.random_index_sum (Y := Y) (C := fun _ => rangeBound L μ)
    hr.integrable_sq (fun _ => sq_nonneg _) mn hy
    (fun n => prefix_integrable h n (fun p => halfRange p ^ 2))
    (fun _ _ => sq_nonneg _) (integrable_const _) (fun _ => hb) he
    (Eventually.of_forall fun _ => le_rfl)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

theorem ringSpread.{u} : RingSpread.{u} := by
  intro L _ μ _ ha hp
  refine ⟨width_le_halfRange,?_⟩
  intro S _ P _ Z h
  refine ⟨fun n => spread_index ha hp h (N := fun _ => n) measurable_const
    (indepFun_const_left n Z) (memLp_const (n : ℝ)),?_⟩
  intro N mn hi t ht
  exact spread_index ha hp h mn hi (poisson_memLp mn ht)

end TetrominoDeposition.Ring
