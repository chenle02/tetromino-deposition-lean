/-
Le Chen. Two-sided tests against a `SlopeLimit` along its time sequence. The convergence of
the averages passes to uniform limits of bounded continuous cylinder tests. A test F(P, ω)
with a random finite window gives such a limit once the fresh clocks are integrated out: on
the event that the window lies in [−n, n] it is a cylinder test, and under the product law
that event costs `M * law(Eₙᶜ)` uniformly in P. Book, Chapter 14 (I4 (b), (c)).
-/
module

public import TetrominoDeposition.Speed.SlopeTest
public import TetrominoDeposition.Speed.AveragedLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Ages Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

/-- A time sequence along which the averages of every bounded continuous
cylinder test converge to its mean under ν. -/
def SlopeTimes (X : Diagram Ω) (u : ℝ) (ν : Measure (Profile ℝ)) (T : ℕ → ℝ) : Prop :=
  (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
    ∀ F : Profile ℝ → ℝ, Continuous F → (∃ M : ℝ, ∀ P, |F P| ≤ M) →
      (∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → F P = F Q) →
      Tendsto (fun n => (∫ t in Icc 0 (T n), ∫ ω, F (slopeProfile X u t ω) ∂X.law) / T n)
        atTop (𝓝 (∫ P, F P ∂ν))

lemma slopeTimes_of (hl : SlopeLimit X u ν) : ∃ T, SlopeTimes X u ν T := by
  obtain ⟨T, h0, h1, h⟩ := hl.2.2
  exact ⟨T, h0, h1, fun F hc hb hj => (h F hc hb hj).2⟩

lemma tendsto_of_approx {a : ℕ → ℝ} {L : ℝ} {b : ℕ → ℕ → ℝ} {c δ : ℕ → ℝ}
    (hb : ∀ m, Tendsto (b m) atTop (𝓝 (c m)))
    (hab : ∀ m n, |a n - b m n| ≤ δ m) (hc : ∀ m, |L - c m| ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (hδ.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hb m) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hab m n)
  have h2 := abs_le.1 (hc m)
  have h3 := hN n hn
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma integral_const_Icc {T : ℝ} (hT : 0 ≤ T) (c : ℝ) : ∫ _ in Icc 0 T, c = c * T := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero, smul_eq_mul, mul_comm]

/-- Averages of two tests that are uniformly δ-close are δ-close. -/
lemma avg_close {T : ℝ} (hT : 0 < T) {G G' : Profile ℝ → ℝ} (hG : Measurable G)
    (hG' : Measurable G') {M M' δ : ℝ} (hM : ∀ P, |G P| ≤ M) (hM' : ∀ P, |G' P| ≤ M')
    (hd : ∀ P, |G P - G' P| ≤ δ) :
    |(∫ t in Icc 0 T, ∫ ω, G (slopeProfile X u t ω) ∂X.law) / T -
      (∫ t in Icc 0 T, ∫ ω, G' (slopeProfile X u t ω) ∂X.law) / T| ≤ δ := by
  haveI := X.prob
  have hi := avg_integrableOn (X := X) u T hG hM
  have hi' := avg_integrableOn (X := X) u T hG' hM'
  have hpt (t : ℝ) : |(∫ ω, G (slopeProfile X u t ω) ∂X.law) -
      ∫ ω, G' (slopeProfile X u t ω) ∂X.law| ≤ δ := by
    have a1 : Integrable (fun ω => G (slopeProfile X u t ω)) X.law :=
      Integrable.of_bound (hG.comp_aemeasurable (slopeProfile_aemeasurable_at X u t)).aestronglyMeasurable
        M (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM _)
    have a2 : Integrable (fun ω => G' (slopeProfile X u t ω)) X.law :=
      Integrable.of_bound (hG'.comp_aemeasurable (slopeProfile_aemeasurable_at X u t)).aestronglyMeasurable
        M' (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM' _)
    rw [← integral_sub a1 a2]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := X.law)
      (f := fun ω => G (slopeProfile X u t ω) - G' (slopeProfile X u t ω))
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hd _)
  have hup : ∫ t in Icc 0 T, ((∫ ω, G (slopeProfile X u t ω) ∂X.law) -
      ∫ ω, G' (slopeProfile X u t ω) ∂X.law) ≤ δ * T := by
    rw [← integral_const_Icc hT.le]
    exact setIntegral_mono_on (hi.sub hi') integrableOn_const measurableSet_Icc
      fun t _ => (abs_le.1 (hpt t)).2
  have hlow : (-δ) * T ≤ ∫ t in Icc 0 T, ((∫ ω, G (slopeProfile X u t ω) ∂X.law) -
      ∫ ω, G' (slopeProfile X u t ω) ∂X.law) := by
    rw [← integral_const_Icc hT.le]
    exact setIntegral_mono_on integrableOn_const (hi.sub hi') measurableSet_Icc
      fun t _ => (abs_le.1 (hpt t)).1
  rw [← sub_div, ← integral_sub hi hi', abs_div, abs_of_pos hT, div_le_iff₀ hT, abs_le]
  constructor <;> linarith

/-- The convergence passes to uniform limits of cylinder tests. -/
lemma slope_uniform {T : ℕ → ℝ} (hT : SlopeTimes X u ν T) [IsProbabilityMeasure ν]
    {G : Profile ℝ → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ P, |G P| ≤ M) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (happ : ∀ m : ℕ, ∃ G' : Profile ℝ → ℝ, Continuous G' ∧ (∃ M' : ℝ, ∀ P, |G' P| ≤ M') ∧
      (∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → G' P = G' Q) ∧
      ∀ P, |G P - G' P| ≤ δ m) :
    Tendsto (fun n => (∫ t in Icc 0 (T n), ∫ ω, G (slopeProfile X u t ω) ∂X.law) / T n)
      atTop (𝓝 (∫ P, G P ∂ν)) := by
  choose G' hc hb hj hd using happ
  choose M' hM' using hb
  refine tendsto_of_approx (fun m => hT.2.2 _ (hc m) ⟨M' m, hM' m⟩ (hj m))
    (fun m n => avg_close (hT.1 n) hG (hc m).measurable hM (hM' m) (hd m)) (fun m => ?_) hδ
  have a1 : Integrable G ν := Integrable.of_bound hG.aestronglyMeasurable M
    (Eventually.of_forall fun P => by rw [Real.norm_eq_abs]; exact hM _)
  have a2 : Integrable (G' m) ν := Integrable.of_bound (hc m).aestronglyMeasurable (M' m)
    (Eventually.of_forall fun P => by rw [Real.norm_eq_abs]; exact hM' m _)
  rw [← integral_sub a1 a2]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun P => G P - G' m P)
    (Eventually.of_forall fun P => by rw [Real.norm_eq_abs]; exact hd m P)

/-- Integrating out the fresh clocks of a test with a random finite window
gives a uniform limit of bounded continuous cylinder tests. -/
lemma window_approx {F : Profile ℝ × Ω → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ z, |F z| ≤ M)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)))
    (hlocal : ∀ᵐ ω ∂X.law, ∃ J : Finset ℤ,
      ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ m : ℕ, ∃ G' : Profile ℝ → ℝ, Continuous G' ∧
      (∃ M' : ℝ, ∀ P, |G' P| ≤ M') ∧
      (∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → G' P = G' Q) ∧
      ∀ P, |(∫ ω, F (P,ω) ∂X.law) - G' P| ≤ δ m := by
  haveI := X.prob
  have hFP (P : Profile ℝ) : Measurable (fun ω => F (P,ω)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  obtain ⟨E, hE, ha, hj⟩ := stationary_windows (fun P => (hFP P).aemeasurable) hc hlocal
  have hnorm (z : Profile ℝ × Ω) : ‖F z‖ ≤ M := by rw [Real.norm_eq_abs]; exact hM z
  refine ⟨fun m => ∫ ω, (E m)ᶜ.indicator (fun _ => M) ω ∂X.law, ?_, fun m => ?_⟩
  · have h := tendsto_integral_of_dominated_convergence (μ := X.law)
      (F := fun m ω => (E m)ᶜ.indicator (fun _ => M) ω) (f := fun _ => (0:ℝ)) (fun _ => |M|)
      (fun m => (measurable_const.indicator (hE m).compl).aestronglyMeasurable)
      (integrable_const _)
      (fun m => Eventually.of_forall fun ω =>
        (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_eq_abs M))
      (by
        filter_upwards [ha] with ω hω
        exact tendsto_nhds_of_eventually_eq (hω.mono fun m hm =>
          indicator_of_notMem (notMem_compl_iff.2 hm) _))
    simpa only [integral_zero] using h
  refine ⟨fun P => ∫ ω, (E m).indicator (fun ω => F (P,ω)) ω ∂X.law, ?_, ⟨M, fun P => ?_⟩,
    ?_, fun P => ?_⟩
  · refine continuous_of_dominated (F := fun P ω => (E m).indicator (fun ω => F (P,ω)) ω)
      (bound := fun _ => M)
      (fun P => ((hFP P).indicator (hE m)).aestronglyMeasurable)
      (fun P => Eventually.of_forall fun ω => (norm_indicator_le_norm_self _ _).trans (hnorm _))
      (integrable_const M) ?_
    filter_upwards [hc] with ω hω
    by_cases hw : ω ∈ E m
    · simp only [indicator_of_mem hw]; exact hω
    · simp only [indicator_of_notMem hw]; exact continuous_const
  · simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := X.law)
      (f := fun ω => (E m).indicator (fun ω => F (P,ω)) ω)
      (Eventually.of_forall fun ω => (norm_indicator_le_norm_self _ _).trans (hnorm _))
  · obtain ⟨J, hJ⟩ := hj m
    refine ⟨J, fun P Q h => integral_congr_ae (hJ.mono fun ω h' => ?_)⟩
    by_cases hw : ω ∈ E m
    · simp only [indicator_of_mem hw, h' hw P Q h]
    · simp only [indicator_of_notMem hw]
  · have a1 : Integrable (fun ω => F (P,ω)) X.law :=
      Integrable.of_bound (hFP P).aestronglyMeasurable M (Eventually.of_forall fun ω => hnorm _)
    have a2 : Integrable (fun ω => (E m).indicator (fun ω => F (P,ω)) ω) X.law :=
      a1.indicator (hE m)
    rw [← integral_sub a1 a2, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((integrable_const M).indicator (hE m).compl) (Eventually.of_forall fun ω => ?_)
    by_cases hw : ω ∈ E m
    · rw [indicator_of_mem hw, sub_self, norm_zero,
        indicator_of_notMem (notMem_compl_iff.2 hw)]
    · rw [indicator_of_notMem hw, sub_zero, indicator_of_mem (mem_compl hw)]
      exact hnorm _

/-- A test with a random finite window, its fresh clocks integrated out:
its averages converge to its mean under ν ⊗ law. -/
theorem slope_window {T : ℕ → ℝ} (hT : SlopeTimes X u ν T) [IsProbabilityMeasure ν]
    {F : Profile ℝ × Ω → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z, |F z| ≤ M)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)))
    (hlocal : ∀ᵐ ω ∂X.law, ∃ J : Finset ℤ,
      ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω)) :
    Tendsto (fun n => (∫ t in Icc 0 (T n),
        ∫ ω, (∫ ω', F (slopeProfile X u t ω, ω') ∂X.law) ∂X.law) / T n)
      atTop (𝓝 (∫ P, (∫ ω', F (P, ω') ∂X.law) ∂ν)) := by
  haveI := X.prob
  obtain ⟨δ, hδ, happ⟩ := window_approx hF hM hc hlocal
  refine slope_uniform hT (hF.stronglyMeasurable.integral_prod_right' (ν := X.law)).measurable
    (M := M) (fun P => ?_) hδ happ
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := X.law)
    (f := fun ω' => F (P,ω')) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM _)

end TetrominoDeposition.Speed
