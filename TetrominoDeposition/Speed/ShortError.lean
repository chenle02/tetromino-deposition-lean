/-
Le Chen. The multiple-ring part of one short window (I7, step (a)). On the
event that the three clocks around y ring at least twice within physical time
ρ, the height change at y is bounded by the gradient mass over the search
depth plus that depth (`flow_growth`); the profile part factors through the
independent clock index (`lintegral_indep_index_le`), and the clock part is
split at a level M: below M by the event's mass (≤ (3ρ)²), above M by the
exponential moment of the depth. This is a departure in proof route only
(the book bounds this term by the generator's domain).
-/
module

public import TetrominoDeposition.Speed.ShortSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma halo_card_le (y : ℤ) : (halo {y}).card ≤ 3 := by
  unfold halo
  refine (Finset.card_union_le _ _).trans ?_
  refine (add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans ?_
  refine (add_le_add (add_le_add le_rfl Finset.card_image_le) le_rfl).trans ?_
  simp

lemma gradMass_zero (h : Profile ℝ) (y : ℤ) : gradMass h y 0 = 0 := by simp [gradMass]

/-- The clock part: the depth on an event of mass at most q, split at level M. -/
lemma depth_on_event {e : Ω → ℕ → Prop} {a : ℝ} (h : DepthLaw X.law e a)
    {S : Set Ω} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M) :
    ∫ ω, S.indicator (fun ω => (extent (e ω) : ℝ)) ω ∂X.law ≤
      M * X.law.real S + Real.exp (-M) * Real.exp (Real.exp 2 * a) := by
  haveI := X.prob
  obtain ⟨-, -, hi, -, hexp⟩ := h
  obtain ⟨hi2, hb2⟩ := hexp 2
  have hpt (ω : Ω) : S.indicator (fun ω => (extent (e ω) : ℝ)) ω ≤
      M * S.indicator (fun _ => (1:ℝ)) ω + Real.exp (-M) * Real.exp (2 * extent (e ω)) := by
    have hx : (0:ℝ) ≤ extent (e ω) := Nat.cast_nonneg _
    have hE : 0 ≤ Real.exp (-M) * Real.exp (2 * extent (e ω)) := by positivity
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, indicator_of_mem hω, mul_one]
      rcases le_or_gt (extent (e ω) : ℝ) M with hle | hgt
      · linarith
      · have h1 := Real.add_one_le_exp (extent (e ω) : ℝ)
        have h2 : Real.exp (extent (e ω) : ℝ) ≤ Real.exp (-M) * Real.exp (2 * extent (e ω)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        nlinarith
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero, zero_add]
      exact hE
  have hint1 : Integrable (fun ω => M * S.indicator (fun _ => (1:ℝ)) ω) X.law :=
    ((integrable_const (1:ℝ)).indicator hS).const_mul M
  have hint2 : Integrable (fun ω => Real.exp (-M) * Real.exp (2 * extent (e ω))) X.law :=
    hi2.const_mul _
  calc ∫ ω, S.indicator (fun ω => (extent (e ω) : ℝ)) ω ∂X.law
      ≤ ∫ ω, (M * S.indicator (fun _ => (1:ℝ)) ω +
          Real.exp (-M) * Real.exp (2 * extent (e ω))) ∂X.law :=
        integral_mono (hi.indicator hS) (hint1.add hint2) hpt
    _ = M * X.law.real S + Real.exp (-M) * ∫ ω, Real.exp (2 * extent (e ω)) ∂X.law := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          integral_indicator hS]
        simp [Measure.real]
    _ ≤ _ := by gcongr

/-- The constant of the profile part. -/
def gradConst (X : Diagram Ω) (u : ℝ) (ν : Measure (Profile ℝ)) : ℝ :=
  2 * X.d * (2 * ((∫ P, |grad P 0| ∂ν + |u|) / X.d)) + X.d

lemma gradConst_nonneg (X : Diagram Ω) (u : ℝ) (ν : Measure (Profile ℝ)) :
    0 ≤ gradConst X u ν := by
  have hd0 := d_pos X
  have : 0 ≤ ∫ P, |grad P 0| ∂ν := integral_nonneg fun _ => abs_nonneg _
  unfold gradConst
  positivity

theorem mult_part_le (hl : SlopeLimit X u ν) (y : ℤ) (t : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    |∫ z in pattern0 X ⁻¹' multipleSet (halo {y}) (X.physical t), bump X u t y z
        ∂(ν.prod X.law)| ≤
      gradConst X u ν * (M * (3 * (X.physical t : ℝ)) ^ 2 +
        Real.exp (-M) * Real.exp (Real.exp 2 * (3 * (X.physical t : ℝ)))) := by
  haveI := hl.1
  haveI := X.prob
  have hd0 := d_pos X
  set ρ := X.physical t with hρ
  set K := halo {y}
  set S : Set Ω := afterRecord X.N (marks ∘ X.B) 0 ⁻¹' multipleSet K ρ with hSdef
  have hS : MeasurableSet S := (after_meas (cell_inputs X.clocks) 0) (multiple_meas K ρ)
  have hD := depth_law X.clocks.1 ρ y
  set R : Ω → ℕ := fun ω => depthAt (X.N ω) ρ y with hR
  have hRa : AEMeasurable R X.law := hD.2.1
  set Dm := hRa.mk R
  have hDm : Measurable Dm := hRa.measurable_mk
  have hDe : R =ᵐ[X.law] Dm := hRa.ae_eq_mk
  set J : Ω → ℕ := S.indicator Dm with hJ
  have hJm : Measurable J := hDm.indicator hS
  set c := 2 * ((∫ P, |grad P 0| ∂ν + |u|) / X.d) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∫ P, |grad P 0| ∂ν := integral_nonneg fun _ => abs_nonneg _
    positivity
  set F : ℕ → Profile ℝ → ℝ≥0∞ := fun m P =>
    ENNReal.ofReal (2 * X.d) * ENNReal.ofReal (gradMass (physProfile X u P) y m) +
      ENNReal.ofReal X.d * m with hF
  have hGm (m : ℕ) : Measurable fun P => ENNReal.ofReal (gradMass (physProfile X u P) y m) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold gradMass physProfile
    fun_prop
  have hFm (m : ℕ) : AEMeasurable (F m) ν :=
    ((measurable_const.mul (hGm m)).add measurable_const).aemeasurable
  have hFb (m : ℕ) : ∫⁻ P, F m P ∂ν ≤
      (ENNReal.ofReal (2 * X.d) * ENNReal.ofReal c + ENNReal.ofReal X.d) * m + 0 := by
    have hgm := lintegral_gradMass_le (X := X) hl y m
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hGm m)]
    simp only [lintegral_const, measure_univ, mul_one, add_zero]
    calc ENNReal.ofReal (2 * X.d) * ∫⁻ P, ENNReal.ofReal (gradMass (physProfile X u P) y m) ∂ν +
          ENNReal.ofReal X.d * m
        ≤ ENNReal.ofReal (2 * X.d) * (ENNReal.ofReal c * m) + ENNReal.ofReal X.d * m := by
          gcongr
      _ = _ := by ring
  set E' := pattern0 X ⁻¹' multipleSet K ρ
  have hpt : ∀ᵐ z ∂(ν.prod X.law),
      ENNReal.ofReal ‖E'.indicator (bump X u t y) z‖ ≤ F (J z.2) z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event X.clocks.1),
      Measure.quasiMeasurePreserving_snd.ae hDe] with z hg hz
    by_cases hzS : z.2 ∈ S
    · have hzE : z ∈ E' := hzS
      rw [indicator_of_mem hzE, Real.norm_eq_abs]
      have hJz : J z.2 = R z.2 := by rw [hJ, indicator_of_mem hzS]; exact hz.symm
      rw [hJz]
      have hgr := flow_growth (b := X.B z.2) hg.1 hg.2 (physProfile X u z.1) (le_refl ρ) y
      have hb : |bump X u t y z| ≤
          X.d * (2 * gradMass (physProfile X u z.1) y (R z.2) + R z.2) := by
        simp only [bump]
        rw [abs_mul, abs_of_pos hd0]
        exact mul_le_mul_of_nonneg_left hgr hd0.le
      have hgm := gradMass_nonneg (physProfile X u z.1) y (R z.2)
      refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
      simp only [F]
      have e1 : ENNReal.ofReal (X.d * (2 * gradMass (physProfile X u z.1) y (R z.2))) =
          ENNReal.ofReal (2 * X.d) * ENNReal.ofReal (gradMass (physProfile X u z.1) y (R z.2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      have e2 : ENNReal.ofReal (X.d * (R z.2 : ℝ)) = ENNReal.ofReal X.d * (R z.2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul hd0.le, ENNReal.ofReal_natCast]
      rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity), e1, e2]
    · have hzE : z ∉ E' := hzS
      rw [indicator_of_notMem hzE, norm_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hlin : ∫⁻ z, ENNReal.ofReal ‖E'.indicator (bump X u t y) z‖ ∂(ν.prod X.law) ≤
      (ENNReal.ofReal (2 * X.d) * ENNReal.ofReal c + ENNReal.ofReal X.d) *
        ∫⁻ ω, (J ω : ℝ≥0∞) ∂X.law + 0 :=
    (lintegral_mono_ae hpt).trans (lintegral_indep_index_le hJm hFm hFb)
  -- the clock part
  have hRi : Integrable (fun ω => (R ω : ℝ)) X.law := hD.2.2.1
  have hJl : ∫⁻ ω, (J ω : ℝ≥0∞) ∂X.law =
      ENNReal.ofReal (∫ ω, S.indicator (fun ω => (R ω : ℝ)) ω ∂X.law) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hRi.indicator hS)
      (Eventually.of_forall fun ω => indicator_nonneg (fun _ _ => Nat.cast_nonneg _) ω)]
    refine lintegral_congr_ae (hDe.mono fun ω h => ?_)
    by_cases hω : ω ∈ S
    · simp only [hJ, indicator_of_mem hω, ← h, ENNReal.ofReal_natCast]
    · simp only [hJ, indicator_of_notMem hω, Nat.cast_zero, ENNReal.ofReal_zero]
  have hclock := depth_on_event hD hS hM
  have hmass : X.law.real S ≤ (3 * (ρ : ℝ)) ^ 2 := by
    refine (multiple_bound (cell_inputs X.clocks) K ρ 0).trans ?_
    have h3 : (K.card : ℝ) ≤ 3 := by exact_mod_cast halo_card_le y
    have : (0:ℝ) ≤ ρ := ρ.2
    gcongr
  set B := M * (3 * (ρ : ℝ)) ^ 2 + Real.exp (-M) * Real.exp (Real.exp 2 * (3 * (ρ : ℝ)))
  have hB : 0 ≤ B := by positivity
  have hclock' : ∫ ω, S.indicator (fun ω => (R ω : ℝ)) ω ∂X.law ≤ B := by
    refine hclock.trans ?_
    simp only [B]
    gcongr
  have hκ : ENNReal.ofReal (2 * X.d) * ENNReal.ofReal c + ENNReal.ofReal X.d =
      ENNReal.ofReal (gradConst X u ν) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hd0.le]
    rfl
  rw [← integral_indicator ((pattern0_measurable X) (multiple_meas K ρ))]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hfin : ∫⁻ z, ENNReal.ofReal ‖E'.indicator (bump X u t y) z‖ ∂(ν.prod X.law) ≤
      ENNReal.ofReal (gradConst X u ν * B) := by
    refine hlin.trans ?_
    rw [add_zero, hκ, hJl, ENNReal.ofReal_mul (gradConst_nonneg X u ν)]
    gcongr
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity [gradConst_nonneg X u ν]) hfin)

end TetrominoDeposition.Speed
