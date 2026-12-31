/-
Le Chen. Change of sample universe for the flat limit and its variance.
Transfer all three parameter predicates between any two universes, then
transfer the conclusions by the law of the flat solution.
-/
module

public import TetrominoDeposition.Goe.UniverseTarget
import TetrominoDeposition.Cell.FlatClosure
import TetrominoDeposition.Cell.LawClosure
import TetrominoDeposition.Cell.StationaryPhysicalTransfer
import TetrominoDeposition.Cell.RealRow
import TetrominoDeposition.Graphical.Space
import TetrominoDeposition.Graphical.Depth
import TetrominoDeposition.Mix.SpeedBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Cell Graphical

universe u w

variable {α : unitInterval} {v : ℝ → ℝ} {D : ℝ≥0} {Λ : ℝ}

/-- Both the clocks and a solution exist even at the endpoint fractions. -/
public theorem flatRealizationAt (α : unitInterval) :
    ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
      (N : S → Counts) (B : S → Bits) (H : S → Heights),
      MarkedClocks α P N B ∧ FlatSolution P N B H := by
  obtain ⟨S, _, P, hP, N, B, hm⟩ := bits_exist.{u} α
  obtain ⟨U, hu⟩ := reader_exists
  exact ⟨S, _, P, hP, N, B, _, hm, reader_solution hu hm⟩

/-- The height from a line is the same measurable function of the record
on every space, up to a null set. -/
private theorem line_eq {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits} {H : S → ℤ → Time → ℝ}
    {z : ℝ} (hm : MarkedClocks α P N B) (hs : Mix.LineHeights P N B z H) (t : Time) :
    (fun ω => H ω 0 t) =ᵐ[P]
      fun ω => Endgame.height (N ω) (B ω) t 0 (fun i => z * (i : ℝ)) := by
  filter_upwards [hs.2, (depth_and_good (N := N) (P := P) hm.1).2] with ω hω hg
  have eq := ((flow_evolves reads_real hg (marks (B ω))).1 0 (fun i => z * (i : ℝ))).2 _
    ((Mix.SpeedBridge.line_solution hg.1 z _).mp hω)
  exact congrFun (congrFun eq t) 0

private theorem speed_transfer (hv : Mix.PhysicalSpeed.{w} α v) :
    Mix.PhysicalSpeed.{u} α v := by
  intro z S _ P _ N B hm H hH
  obtain ⟨T, _, Q, _, M, A, ht⟩ := bits_exist.{w} α
  obtain ⟨G, hg, -⟩ := Mix.SpeedBridge.line_heights ht z
  have law (t : Time) : IdentDistrib (fun ω => G ω 0 t) (fun ω => H ω 0 t) Q P := by
    obtain ⟨R, hR, e⟩ := StationaryPhysicalProof.height_reader t 0
    have m : Measurable fun p : Counts × Bits => R (p, fun i => z * (i : ℝ)) :=
      hR.comp (measurable_id.prodMk measurable_const)
    refine (IdentDistrib.of_ae_eq (hg.1 0 t).aemeasurable (line_eq ht hg t)).trans
      (IdentDistrib.trans ?_ (IdentDistrib.of_ae_eq (hH.1 0 t).aemeasurable (line_eq hm hH t)).symm)
    simp only [e]
    exact (input_law ht hm).comp m
  obtain ⟨hi, lim⟩ := hv z T Q M A ht G hg
  exact ⟨fun t => (law t).integrable_iff.mp (hi t),
    lim.congr fun t => congrArg (· / (t : ℝ)) (law t).integral_eq⟩

/-- Pointwise equality of the laws is enough even for different source universes. -/
private theorem transfer_dist {S T A E : Type*}
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace A]
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    {P : Measure S} {Q : Measure T} {ν : Measure A}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    {X : ℝ≥0 → S → E} {Y : ℝ≥0 → T → E} {W : A → E}
    (h : TendstoInDistribution X atTop W (fun _ => P) ν)
    (hl : ∀ t, IdentDistrib (X t) (Y t) P Q) :
    TendstoInDistribution Y atTop W (fun _ => Q) ν := by
  refine ⟨fun t => (hl t).aemeasurable_snd, h.aemeasurable_limit, h.tendsto.congr ?_⟩
  intro t
  exact ProbabilityMeasure.toMeasure_injective (hl t).map_eq

/-- Keep the very same pinned profile and hence the same step variance. -/
private theorem steps_transfer (hd : StepVarianceAt.{w} α D) : StepVarianceAt.{u} α D := by
  obtain ⟨σ, hσ, ⟨pin, lim⟩, step⟩ := hd
  refine ⟨σ, hσ, ⟨pin, ?_⟩, step⟩
  intro S _ P _ N B hm H hH J
  obtain ⟨T, _, Q, _, M, A, G, ht, hg⟩ := flatRealizationAt.{w} α
  refine transfer_dist (lim T Q M A ht G hg J) ?_
  intro t
  have joint := ((lawTransfer α T Q M A ht S P N B hm 0).2 G H hg hH).1
  have ev (i : ℤ) : Measurable (fun z : (Counts × Bits) × Heights => (z.2 i t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd.eval.eval
  have mf : Measurable (fun z : (Counts × Bits) × Heights =>
      fun i : J => (z.2 i t : ℝ) - (z.2 0 t : ℝ)) :=
    Measurable.of_eval fun i => (ev i).sub (ev 0)
  simpa only [comp_def, shift, add_zero] using joint.comp mf

/-- On the product with the same independent walk, the tilted height has
the same law for each slope. This transports integrability as well as the
entire mean function, so that both derivatives agree. -/
private theorem response_transfer (hl : ResponseAt.{w} α D Λ) : ResponseAt.{u} α D Λ := by
  intro S _ P _ N B hm ν _ walk
  obtain ⟨T, _, Q, _, M, A, ht⟩ := bits_exist.{w} α
  have hZ : Measurable fun ω => (N ω, B ω) := hm.1.1.prodMk hm.2.1
  have hY : Measurable fun ω => (M ω, A ω) := ht.1.1.prodMk ht.2.1
  have joint : IdentDistrib (Prod.map (fun ω => (M ω, A ω)) (id : Profile ℝ → Profile ℝ))
      (Prod.map (fun ω => (N ω, B ω)) id) (Q.prod ν) (P.prod ν) :=
    ⟨(hY.prodMap measurable_id).aemeasurable, (hZ.prodMap measurable_id).aemeasurable,
      StationaryPhysicalProof.record_map_eq hY hZ (input_law ht hm).map_eq ν⟩
  have law (m : ℕ) (z : ℝ) : IdentDistrib
      (fun p : T × Profile ℝ => Endgame.height (M p.1) (A p.1) (m : Time) 0
        (fun i => p.2 i + z * (i : ℝ)))
      (fun p : S × Profile ℝ => Endgame.height (N p.1) (B p.1) (m : Time) 0
        (fun i => p.2 i + z * (i : ℝ))) (Q.prod ν) (P.prod ν) := by
    obtain ⟨R, hR, e⟩ := StationaryPhysicalProof.height_reader (m : Time) 0
    have mf : Measurable fun p : (Counts × Bits) × Profile ℝ =>
        R (p.1, fun i => p.2 i + z * (i : ℝ)) :=
      hR.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
        ((measurable_pi_apply i).comp measurable_snd).add_const _))
    simp only [e]
    exact joint.comp mf
  have eq (m : ℕ) : tiltedMean Q M A ν m = tiltedMean P N B ν m :=
    funext fun z => (law m z).integral_eq
  obtain ⟨near, lim⟩ := hl T Q M A ht ν walk
  simp only [slopeResponse, eq] at near lim
  refine ⟨?_, lim⟩
  filter_upwards [near] with m hm'
  refine ⟨?_, hm'.2⟩
  filter_upwards [hm'.1] with z hz
  exact ⟨(law m z).integrable_iff.mp hz.1, hz.2⟩

/-- The same three parameters work in any other sample universe. -/
public theorem flatParametersTransfer (hv : Mix.PhysicalSpeed.{w} α v)
    (hd : StepVarianceAt.{w} α D) (hl : ResponseAt.{w} α D Λ) :
    Mix.PhysicalSpeed.{u} α v ∧ StepVarianceAt.{u} α D ∧ ResponseAt.{u} α D Λ :=
  ⟨speed_transfer hv, steps_transfer hd, response_transfer hl⟩

/-- The same small realization works at all times. The observable here is
the unscaled real height, before centering and before taking variances. -/
private theorem reference_height {S : Type u} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits} {H : S → Heights}
    (hm : MarkedClocks α P N B) (hs : FlatSolution P N B H) :
    ∃ (T : Type) (_ : MeasurableSpace T) (Q : Measure T) (_ : IsProbabilityMeasure Q)
      (M : T → Counts) (A : T → Bits) (G : T → Heights),
      MarkedClocks α Q M A ∧ FlatSolution Q M A G ∧
      ∀ t : Time, IdentDistrib (fun ω => (G ω 0 t : ℝ)) (fun ω => (H ω 0 t : ℝ)) Q P := by
  obtain ⟨T, _, Q, hQ, M, A, G, ht, hg⟩ := flatRealizationAt.{0} α
  refine ⟨T, _, Q, hQ, M, A, _, ht, hg, fun t => ?_⟩
  have joint := ((lawTransfer α T Q M A ht S P N B hm 0).2 _ H hg hs).1
  have ev : Measurable (fun z : (Counts × Bits) × Heights => (z.2 0 t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd.eval.eval
  simpa only [comp_def, shift, add_zero] using joint.comp ev

/-- From the joint result in Type, keep its GOE witness and transfer each law. -/
public theorem flatLawAndVarianceTransfer (h : FlatLawAndVarianceTarget.{0}) :
    FlatLawAndVarianceTarget.{u} := by
  obtain ⟨ρ, hρ, goe, flat₀, var₀⟩ := h
  refine ⟨ρ, hρ, goe, ?_, ?_⟩
  · intro α hα v D Λ hv hd hl S _ P _ N B hm H hs
    obtain ⟨T, _, Q, _, M, A, G, ht, hg, law⟩ := reference_height hm hs
    have lim := flat₀ α hα v D Λ (speed_transfer hv) (steps_transfer hd) (response_transfer hl)
      T Q M A ht G hg
    refine transfer_dist lim ?_
    intro t
    exact (law t).comp (show Measurable fun x : ℝ =>
      (x - v 0 * (t : ℝ)) / (flatScale D Λ * (t : ℝ) ^ (1 / 3 : ℝ)) by fun_prop)
  · intro α hα v D Λ hv hd hl S _ P _ N B hm H hs
    obtain ⟨T, _, Q, _, M, A, G, ht, hg, law⟩ := reference_height hm hs
    obtain ⟨id₂, height₂, lim, scale, pos⟩ :=
      var₀ α hα v D Λ (speed_transfer hv) (steps_transfer hd) (response_transfer hl) T Q M A ht G hg
    exact ⟨id₂, fun t => (law t).memLp_snd (height₂ t),
      lim.congr (fun t => congrArg ((t : ℝ) ^ (-(2 / 3) : ℝ) * ·) (law t).variance_eq),
      scale, pos⟩

end TetrominoDeposition.Goe
