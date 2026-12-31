/-
Le Chen. For the constants of T:goe-flat: the response to a slope depends only on the fraction
and on the step variance. All clock spaces at one fraction have the same law, and the
two-sided Gaussian walk has one law. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Goe.ConstantsTarget
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.StationaryPhysicalTransfer
public import TetrominoDeposition.Endgame.CurvatureTarget
public import TetrominoDeposition.Endgame.LocalSupplyTarget
public import TetrominoDeposition.Gaussian.WalkClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Graphical Cell Endgame

universe u

/-! ### The walk has one law -/

lemma pinSteps_stepRecord (X : Profile ℝ) (i : ℤ) :
    Gaussian.pinSteps (Gaussian.stepRecord X) i = X i - X 0 := by
  have s (i : ℤ) := Gaussian.pinSteps_step (Gaussian.stepRecord X) i
  simp only [Gaussian.stepRecord] at s ⊢
  induction i using Int.induction_on with
  | zero => rw [sub_self]; exact Gaussian.pinSteps_zero _
  | succ i ih => linarith [s i]
  | pred i ih =>
    have h := s (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    linarith

theorem walk_unique {ν μ : Gaussian.Law} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {D : ℝ≥0} (h : Gaussian.Walk ν D) (k : Gaussian.Walk μ D) : ν = μ := by
  have key {ρ : Gaussian.Law} [IsProbabilityMeasure ρ] (h : Gaussian.Walk ρ D) :
      ρ = (Measure.infinitePi fun _ : ℤ => gaussianReal 0 D).map Gaussian.pinSteps := by
    have hs : HasLaw Gaussian.stepRecord (Measure.infinitePi fun _ : ℤ => gaussianReal 0 D) ρ :=
      (iIndepFun_iff_hasLaw_Pi_infinitePi h.2.2 Gaussian.stepRecord_meas.aemeasurable).mp h.2.1
    rw [← hs.map_eq, Measure.map_map Gaussian.pinSteps_meas Gaussian.stepRecord_meas]
    conv_lhs => rw [← Measure.map_id (μ := ρ)]
    refine Measure.map_congr (h.1.mono fun X hX => ?_)
    funext i
    rw [comp_apply, pinSteps_stepRecord, hX, sub_zero, id]
  rw [key h, key k]

/-! ### The tilted mean on two clock spaces -/

variable {α : unitInterval} {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {N : S → Counts} {B : S → Bits} {M : T → Counts} {A : T → Bits}

theorem tiltedMean_eq (h : MarkedClocks α P N B) (k : MarkedClocks α Q M A) (ν : Gaussian.Law)
    [IsProbabilityMeasure ν] (m : ℕ) : tiltedMean P N B ν m = tiltedMean Q M A ν m := by
  funext z
  obtain ⟨R, hR, e⟩ := StationaryPhysicalProof.height_reader (m : ℝ≥0) 0
  have hZ : Measurable fun ω => (N ω, B ω) := h.1.1.prodMk h.2.1
  have hZ' : Measurable fun ω => (M ω, A ω) := k.1.1.prodMk k.2.1
  have hmap := StationaryPhysicalProof.record_map_eq hZ hZ' (input_law h k).map_eq ν
  have hF : Measurable fun w : (Counts × Bits) × Profile ℝ =>
      R (w.1, fun i => w.2 i + z * (i : ℝ)) :=
    hR.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd).add_const _))
  unfold tiltedMean
  simp only [e]
  exact (integral_map (hZ.prodMap measurable_id).aemeasurable hF.aestronglyMeasurable).symm.trans
    ((congrArg (fun ρ => ∫ w, R (w.1, fun i => w.2 i + z * (i : ℝ)) ∂ρ) hmap).trans
      (integral_map (hZ'.prodMap measurable_id).aemeasurable hF.aestronglyMeasurable))

/-! ### The response of the library is the response of the book -/

section Response

variable {v b : ℝ → ℝ} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}

/-- Near slope zero the centred mean of the library differs from the tilted mean by t v(0). -/
lemma response_near (hc : CurvatureBounds P (lineData v b N B) ν d) (t : ℕ) :
    ∀ᶠ z in 𝓝 (0 : ℝ), Integrable (fun w : S × Profile ℝ => Endgame.height (N w.1) (B w.1)
        (t : ℝ≥0) 0 (fun i => w.2 i + z * (i : ℝ))) (P.prod ν) ∧
      (lineData v b N B).slopeMean P ν t z = tiltedMean P N B ν t z - t * v 0 := by
  filter_upwards [(hc.1 t).1] with z hz
  have hi : Integrable (fun w : S × Profile ℝ => Endgame.height (N w.1) (B w.1)
      (t : ℝ≥0) 0 (fun i => w.2 i + z * (i : ℝ))) (P.prod ν) := by
    refine (hz.1.add (integrable_const ((t : ℝ) * v 0))).congr (.of_forall fun w => ?_)
    exact sub_add_cancel _ _
  refine ⟨hi, ?_⟩
  refine (integral_sub hi (integrable_const ((t : ℝ) * v 0))).trans ?_
  rw [integral_const, probReal_univ, one_smul]
  rfl

lemma response_book (hc : CurvatureBounds P (lineData v b N B) ν d) (t : ℕ) :
    (∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (tiltedMean P N B ν t) z) ∧
    DifferentiableAt ℝ (deriv (tiltedMean P N B ν t)) 0 ∧
    slopeResponse P N B ν t = (lineData v b N B).response P ν t := by
  have e : tiltedMean P N B ν t =ᶠ[𝓝 0]
      fun z => (lineData v b N B).slopeMean P ν t z + t * v 0 :=
    (response_near hc t).mono fun z hz => eq_add_of_sub_eq hz.2.symm
  have e' : deriv (tiltedMean P N B ν t) =ᶠ[𝓝 0] deriv ((lineData v b N B).slopeMean P ν t) :=
    e.deriv.trans (.of_forall fun z => deriv_add_const _)
  refine ⟨?_, e'.differentiableAt_iff.2 (hc.1 t).2.differentiableAt, e'.deriv_eq⟩
  filter_upwards [e.eventuallyEq_nhds, (hc.1 t).1] with z hz h
  exact hz.differentiableAt_iff.2 (h.2.add_const _)

end Response

/-- One limit on one clock space, with the curvature on every clock space, gives Λ. -/
theorem responseAt_of {v b : ℝ → ℝ} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {D : ℝ≥0} {l : ℝ}
    (wk : Gaussian.Walk ν D)
    (hc : ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      CurvatureBounds P (lineData v b N B) ν D)
    (hm : MarkedClocks α Q M A)
    (hl : Tendsto (fun j : ℕ => slopeResponse Q M A ν (2 ^ j) / (2 : ℝ) ^ j) atTop (𝓝 l)) :
    ResponseAt.{u} α D l := by
  intro S _ P _ N B h μ _ hμ
  obtain rfl := walk_unique wk hμ
  have c := hc S P N B h
  refine ⟨.of_forall fun m => ⟨?_, (response_book c m).2.1⟩, ?_⟩
  · filter_upwards [response_near c m, (response_book c m).1] with z a b using ⟨a.1, b⟩
  · refine hl.congr fun j => ?_
    unfold slopeResponse
    rw [tiltedMean_eq h hm]

theorem responseAt_unique {D : ℝ≥0} (hD : 0 < D) {l l' : ℝ} (h : ResponseAt.{u} α D l)
    (k : ResponseAt.{u} α D l') : l' = l := by
  obtain ⟨S, _, P, _, N, B, hm⟩ := bits_exist.{u} α
  obtain ⟨ν, _, hν⟩ := Gaussian.walkExists D hD
  exact tendsto_nhds_unique (k S P N B hm ν hν).2 (h S P N B hm ν hν).2

end TetrominoDeposition.Goe
