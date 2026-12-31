/-
Le Chen. Invariance of a slope limit under the dynamics: evolving ν on fresh clocks for time t
returns ν. For a cylinder test G, the evolved test F(P, ω) = G(repin(evolveAt t P ω)) is
continuous in P with a random finite window (`evolve_continuous`, `evolve_local`), so its
averages converge to its mean under ν ⊗ law (`slope_window`). By `restart_law` those averages
are the averages of E G(age s + t), which differ from those of E G(age s) by at most 2tM/T.
Equality of laws by `law_eq_of_cylinder`. Book, Chapter 14 (I4).
-/
module

public import TetrominoDeposition.Speed.SlopeUniform
public import TetrominoDeposition.Speed.RestartLaw
public import TetrominoDeposition.Speed.CylinderLaw
public import TetrominoDeposition.Speed.GradientSubadd
public import TetrominoDeposition.Ages.StationaryFreshLocal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma repin_continuous : Continuous repin :=
  continuous_pi fun i => (continuous_apply i).sub (continuous_apply 0)

lemma tilt_continuous (u : ℝ) : Continuous (fun P : Profile ℝ => fun i : ℤ => P i + u * i) :=
  continuous_pi fun i => (continuous_apply i).add continuous_const

lemma evolveAt_measurable (X : Diagram Ω) (u t : ℝ) :
    Measurable (fun z : Profile ℝ × Ω => evolveAt X u t z.1 z.2) := by
  refine Measurable.of_eval fun y => ?_
  have hs : Measurable (fun z : Profile ℝ × Ω => ((fun i : ℤ => z.1 i + u * i), z.2)) :=
    ((tilt_continuous u).measurable.comp measurable_fst).prodMk measurable_snd
  exact ((X.evolve_joint t y).comp hs).sub_const _

/-- The evolved test is continuous with a finite window on good clocks. -/
lemma evolved_test {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u t : ℝ)
    {G : Profile ℝ → ℝ} (hc : Continuous G)
    (hj : ∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → G P = G Q) :
    Continuous (fun P => G (repin (evolveAt X u t P ω))) ∧
      ∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) →
        G (repin (evolveAt X u t P ω)) = G (repin (evolveAt X u t Q ω)) := by
  refine ⟨hc.comp (repin_continuous.comp (continuous_pi fun y =>
    ((evolve_continuous lineInput hn hd t y).comp (tilt_continuous u)).sub continuous_const)), ?_⟩
  obtain ⟨J0, hJ0⟩ := hj
  choose J hJ using fun y => evolve_local (X := X) lineInput hn hd t y
  refine ⟨(insert 0 J0).biUnion J, fun P Q hPQ => hJ0 _ _ fun y hy => ?_⟩
  have he (x : ℤ) (hx : x ∈ insert 0 J0) : evolveAt X u t P ω x = evolveAt X u t Q ω x := by
    simp only [evolveAt]
    rw [hJ x (fun i : ℤ => P i + u * i) (fun i : ℤ => Q i + u * i) fun i hi => by
      simp only [hPQ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, hx, hi⟩))]]
  simp only [repin]
  rw [he y (Finset.mem_insert_of_mem hy), he 0 (Finset.mem_insert_self _ _)]

/-- A shift by t changes the average over [0, T] by at most 2tM. -/
lemma shift_close {h : ℝ → ℝ} {M T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hM : ∀ s, |h s| ≤ M)
    (hi : IntegrableOn h (Icc 0 (T + t))) :
    |(∫ s in Icc 0 T, h (s + t)) - ∫ s in Icc 0 T, h s| ≤ 2 * t * M := by
  have hI : IntervalIntegrable h volume 0 (T + t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 hi
  have sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T + t) :
      IntervalIntegrable h volume a b :=
    hI.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ha (hab.trans hb))
      (mem_uIcc_of_le (ha.trans hab) hb))
  have bd (a b : ℝ) (hab : a ≤ b) (hl : b - a ≤ t) : |∫ s in a..b, h s| ≤ t * M := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
      (f := h) fun x _ => by rw [Real.norm_eq_abs]; exact hM x
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    exact this.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hl hM0)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_right h t, zero_add]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (sub 0 t le_rfl (by linarith)
    (by linarith)) (sub t (T + t) ht (by linarith) le_rfl)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (sub 0 T le_rfl hT
    (by linarith)) (sub T (T + t) hT (by linarith) le_rfl)
  have b1 := abs_le.1 (bd 0 t ht (by linarith))
  have b2 := abs_le.1 (bd T (T + t) (by linarith) (by linarith))
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- Cylinder tests of the evolved slope limit. -/
theorem slope_dynamics_test (hl : SlopeLimit X u ν) {t : ℝ} (ht : 0 ≤ t)
    {G : Profile ℝ → ℝ} (hGc : Continuous G) (hGb : ∃ M : ℝ, ∀ P, |G P| ≤ M)
    (hGj : ∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → G P = G Q) :
    ∫ z, G (repin (evolveAt X u t z.1 z.2)) ∂(ν.prod X.law) = ∫ P, G P ∂ν := by
  haveI := hl.1
  haveI := X.prob
  obtain ⟨T, hT⟩ := slopeTimes_of hl
  obtain ⟨M, hM⟩ := hGb
  set F : Profile ℝ × Ω → ℝ := fun z => G (repin (evolveAt X u t z.1 z.2)) with hF_def
  have hF : Measurable F :=
    hGc.measurable.comp (repin_continuous.measurable.comp (evolveAt_measurable X u t))
  have hFM (z : Profile ℝ × Ω) : |F z| ≤ M := hM _
  have hg := search_event X.clocks.1
  have hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)) := by
    filter_upwards [hg] with ω hω
    exact (evolved_test hω.1 hω.2 u t hGc hGj).1
  have hlocal : ∀ᵐ ω ∂X.law, ∃ J : Finset ℤ,
      ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω) := by
    filter_upwards [hg] with ω hω
    exact (evolved_test hω.1 hω.2 u t hGc hGj).2
  have h1 := slope_window hT hF hFM hc hlocal
  have hint : Integrable F (ν.prod X.law) := Integrable.of_bound hF.aestronglyMeasurable M
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hFM z)
  rw [integral_prod F hint]
  set h : ℝ → ℝ := fun s => ∫ ω, G (slopeProfile X u s ω) ∂X.law with hh
  have hhM (s : ℝ) : |h s| ≤ M := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := X.law) (f := fun ω => G (slopeProfile X u s ω))
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM _)
  have key (s : ℝ) (hs : 0 ≤ s) :
      ∫ ω, (∫ ω', F (slopeProfile X u s ω, ω') ∂X.law) ∂X.law = h (s + t) := by
    have hm : AEMeasurable (fun z : Ω × Ω => F (slopeProfile X u s z.1, z.2))
        (X.law.prod X.law) :=
      hF.comp_aemeasurable (((slopeProfile_aemeasurable_at X u s).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable)
    have hi : Integrable (fun z : Ω × Ω => F (slopeProfile X u s z.1, z.2))
        (X.law.prod X.law) := Integrable.of_bound hm.aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hFM _)
    rw [← integral_prod _ hi]
    exact restart_law X u hGc.measurable hs ht
  have h2 : Tendsto (fun n => (∫ s in Icc 0 (T n), h (s + t)) / T n) atTop
      (𝓝 (∫ P, (∫ ω', F (P, ω') ∂X.law) ∂ν)) := by
    refine h1.congr fun n => ?_
    rw [setIntegral_congr_fun measurableSet_Icc fun s hs => key s hs.1]
  have h3 : Tendsto (fun n => (∫ s in Icc 0 (T n), h s) / T n) atTop (𝓝 (∫ P, G P ∂ν)) :=
    hT.2.2 G hGc ⟨M, hM⟩ hGj
  have h4 : Tendsto (fun n => (∫ s in Icc 0 (T n), h (s + t)) / T n -
      (∫ s in Icc 0 (T n), h s) / T n) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => 2 * t * M / T n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT.2.1
    refine squeeze_zero_norm (fun n => ?_) hd
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (hT.1 n)]
    exact div_le_div_of_nonneg_right (shift_close (hT.1 n).le ht hhM
      (avg_integrableOn (X := X) u _ hGc.measurable hM)) (hT.1 n).le
  have h5 := (h4.add h3).congr fun n => sub_add_cancel _ _
  rw [zero_add] at h5
  exact tendsto_nhds_unique h2 h5

/-- `SlopeInvariant` (ii), the law: a slope limit is invariant under the
dynamics on fresh clocks. -/
theorem slope_dynamics (hl : SlopeLimit X u ν) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun z : Profile ℝ × Ω => repin (evolveAt X u t z.1 z.2)) ν (ν.prod X.law) := by
  haveI := hl.1
  haveI := X.prob
  have hm : Measurable (fun z : Profile ℝ × Ω => repin (evolveAt X u t z.1 z.2)) :=
    repin_continuous.measurable.comp (evolveAt_measurable X u t)
  refine ⟨hm.aemeasurable, ?_⟩
  haveI : IsProbabilityMeasure ((ν.prod X.law).map
      (fun z : Profile ℝ × Ω => repin (evolveAt X u t z.1 z.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine law_eq_of_cylinder fun G hGc hGb hGj => ?_
  rw [integral_map hm.aemeasurable hGc.aestronglyMeasurable]
  exact slope_dynamics_test hl ht hGc hGb hGj

end TetrominoDeposition.Speed
