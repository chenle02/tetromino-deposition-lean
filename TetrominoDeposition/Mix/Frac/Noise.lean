/-
Le Chen. Proof of `FractionLimits`, step 2: the noises of both kinds of fraction have the
characteristic exponent of step 1.
-/
module

public import TetrominoDeposition.Mix.Frac.Exponent
public import TetrominoDeposition.Mix.BridgeNoise
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Complex
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical (Counts Time regular ring)
open Ages (Diagram)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The noise at fraction a, both kinds: a centred noise of variance rate 1 - a whose increments
have the exponent of step 1. -/
structure MixNoise (a : ℝ) (P : Measure Ω) (N : Ω → Counts) (W : Ω → Noise) : Prop
    extends CentredNoise (1 - a) P N W where
  char : ∀ i s t, s ≤ t → ∀ θ : ℝ,
    charFun (P.map fun ω => W ω i t - W ω i s) θ = cexp (((t : ℝ) - s : ℝ) * exponent a θ)

/-- Fraction zero: the hypotheses are those of `BrownianClocks` in Mix/OrderTarget. -/
theorem brownian_noise {N : Ω → Counts} {W : Ω → ℤ → Time → ℝ} (hN : RateOne P N)
    (hW : Measurable W) (hi : IndepFun N W P) (hs : iIndepFun (fun i ω => W ω i) P)
    (hB : ∀ i, IsBrownianReal (fun t ω => W ω i t) P) : StickyNoise P N W where
  clocks := hN
  measurable := hW
  indep := hi
  sites := hs
  cadlag := ae_all_iff.mpr fun i => (hB i).cont.mono fun _ h => h.isCadlag
  increments i := (hB i).hasIndepIncrements
  exponential i s t hst θ _ := by
    have hl : HasLaw (fun ω => W ω i t - W ω i s) (gaussianReal 0 (nnDist t s)) P :=
      (hB i).hasLaw_sub t s
    have hd : ((nnDist t s : ℝ≥0) : ℝ) = t - s := by
      rw [coe_nnDist, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    constructor
    · have := integrable_exp_mul_gaussianReal (μ := 0) (v := nnDist t s) θ
      rw [← hl.map_eq] at this
      exact this.comp_aemeasurable hl.aemeasurable
    · have := mgf_gaussianReal hl θ
      rw [mgf, hd] at this
      rw [this]
      apply Real.exp_le_exp.mpr
      have h₀ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
      have := mul_nonneg h₀ (sq_nonneg θ)
      nlinarith [Real.add_one_le_exp 1]

/-- Fraction zero, variance rate one. The hypothesis `StickyNoise` is proved in `brownian_noise`. -/
theorem brownian_centred {N : Ω → Counts} {W : Ω → Noise} (h : StickyNoise P N W)
    (hB : ∀ i, IsBrownianReal (fun t ω => W ω i t) P) : CentredNoise 1 P N W := by
  have hl (i : ℤ) (s t : Time) : HasLaw (fun ω => W ω i t - W ω i s)
      (gaussianReal 0 (nnDist t s)) P := (hB i).hasLaw_sub t s
  have hd {s t : Time} (hst : s ≤ t) : ((nnDist t s : ℝ≥0) : ℝ) = t - s := by
    rw [coe_nnDist, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  have h2 (i : ℤ) (s t : Time) : MemLp (fun ω => W ω i t - W ω i s) 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := nnDist t s) 2
    rw [← (hl i s t).map_eq] at this
    exact this.comp_of_map (hl i s t).aemeasurable
  have h0 (i : ℤ) (s t : Time) : (∫ ω, (W ω i t - W ω i s) ∂P) = 0 := by
    rw [(hl i s t).integral_eq, integral_id_gaussianReal]
  refine { h with
    square := fun i s t _ => h2 i s t
    mean := fun i s t _ => h0 i s t
    second := ?_
    moments := ?_ }
  · intro i s t hst
    have := (hl i s t).variance_eq
    rw [variance_id_gaussianReal, variance_of_integral_eq_zero (hl i s t).aemeasurable (h0 i s t),
      hd hst] at this
    rw [one_mul, ← this]
  · intro i s t hst θ
    constructor
    · have := integrable_exp_mul_gaussianReal (μ := 0) (v := nnDist t s) θ
      rw [← (hl i s t).map_eq] at this
      exact this.comp_aemeasurable (hl i s t).aemeasurable
    · have := mgf_gaussianReal (hl i s t) θ
      rw [mgf, hd hst] at this
      rw [this]
      apply Real.exp_le_exp.mpr
      have h₀ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
      have := mul_nonneg h₀ (sq_nonneg θ)
      nlinarith [Real.one_le_exp (abs_nonneg θ)]

/-- The Brownian noise, at fraction zero. -/
theorem brownian_mix {N : Ω → Counts} {W : Ω → ℤ → Time → ℝ} (h : BrownianClocks P N W) :
    MixNoise 0 P N W := by
  obtain ⟨hN,hW,hi,hs,hB⟩ := h
  refine { toCentredNoise := ?_, char := fun i s t hst θ => ?_ }
  · rw [sub_zero]
    exact brownian_centred (brownian_noise hN hW hi hs hB) hB
  · have hl : HasLaw (fun ω => W ω i t - W ω i s) (gaussianReal 0 (nnDist t s)) P :=
      (hB i).hasLaw_sub t s
    have hd : ((nnDist t s : ℝ≥0) : ℝ) = t - s := by
      rw [coe_nnDist, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    rw [hl.map_eq, charFun_gaussianReal, exponent, ite_eq_left rfl]
    have hd' : ((nnDist t s : ℝ≥0) : ℂ) = ((t : ℝ) - s : ℝ) := by rw [← hd]
    rw [hd']
    congr 1
    push_cast
    ring

/-- The number of S marks on a sticky time interval has the Poisson law. -/
lemma tick_law (X : Diagram Ω) (i : ℤ) {s t : Time} (hst : s ≤ t) :
    HasLaw (fun ω => Bridge.tick X false ω i t - Bridge.tick X false ω i s)
      (poissonMeasure (Bridge.rate X * (t - s))) X.law := by
  obtain ⟨-,-,-,hl,-,-⟩ := Cell.independentStreams.2 X.α Ω X.law X.N X.B X.clocks
  have h : HasLaw (fun ω => Bridge.tick X false ω i t - Bridge.tick X false ω i s)
      (poissonMeasure (Cell.intensity X.α false * (Bridge.clock X t - Bridge.clock X s))) X.law :=
    hl (i,false) _ _ ((Bridge.clock X).monotone hst)
  rwa [Bridge.clock_sub X s t, show Cell.intensity X.α false = 1 - Cell.fraction X.α from rfl,
    mul_comm (t-s), ← mul_assoc] at h

/-- The noise of a diagram, at its positive fraction. -/
theorem sticky_mix (X : Diagram Ω) : MixNoise X.α X.law (eClocks X) (sNoise X) := by
  refine { toCentredNoise := Bridge.noise_law X, char := fun i s t hst θ => ?_ }
  have hl := tick_law X i hst
  set r := Bridge.rate X * (t - s) with hr
  set K := fun ω => Bridge.tick X false ω i t - Bridge.tick X false ω i s with hK
  set c : ℝ := -(√X.α * r) with hc
  have hrr : (r : ℝ) = (1 - X.α) / X.α * ((t : ℝ) - s) := by
    rw [hr, NNReal.coe_mul, NNReal.coe_sub hst, Bridge.rate_coe]
  have he : (fun ω => sNoise X ω i t - sNoise X ω i s) =ᵐ[X.law]
      fun ω => √X.α * (K ω : ℝ) + c := by
    filter_upwards [Bridge.tick_paths X] with ω h
    have hm := (h false i).2.1 hst
    rw [hK]
    dsimp only
    rw [Nat.cast_sub hm, hc, hrr]
    simp only [sNoise, Bridge.clock_eq]
    unfold Diagram.drift Diagram.d Bridge.tick
    ring
  have hm : X.law.map (fun ω => √X.α * (K ω : ℝ) + c) =
      (((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).map (√X.α * ·)).map (· + c) := by
    rw [← hl.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hl.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (measurable_from_nat.comp_aemeasurable hl.aemeasurable),
      AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        ((measurable_const_mul _).comp_aemeasurable
          (measurable_from_nat.comp_aemeasurable hl.aemeasurable))]
    rfl
  rw [Measure.map_congr he, hm, charFun_map_add_const, charFun_map_mul,
    charFun_map_cast_poissonMeasure, ← Complex.exp_add, exponent, ite_eq_right X.pos.ne']
  congr 1
  rw [Real.inner_apply, hc, hrr]
  push_cast
  ring

end TetrominoDeposition.Mix.Frac
