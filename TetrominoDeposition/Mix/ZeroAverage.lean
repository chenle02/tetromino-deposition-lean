/-
Le Chen. The local limits at fraction zero have integrable gradients, with the bound of
E:power-gradient, and a spatial average. The average is the same from both sides, invariant
under the shift, and its mean is the mean gradient. Book, Chapter 14, proof of
L:power-invariant, Step 3.
-/
module

public import TetrominoDeposition.Mix.ZeroInvariance
public import TetrominoDeposition.Mix.ZeroGradient
public import TetrominoDeposition.Speed.SpatialAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed Ages ZeroScore

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {v : ℝ} {μ : Measure (Profile ℝ)} {g : ℝ → ℝ}

/-- The gradient bound passes to the local limits. -/
theorem limit_gradient (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (i : ℤ) : Integrable (fun p => grad p i) μ ∧ ∫ p, |grad p i| ∂μ ≤ 4 * g v + 2 * |v| := by
  have hμ := hl.1
  obtain ⟨T,hT,-,lim⟩ := hl.2.2
  set B := 4 * g v + 2 * |v|
  have bound (t : ℝ) := zero_gradient h hg v t i
  have hB : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans (bound 0).2
  have cg : Continuous fun p : Profile ℝ => |grad p i| :=
    ((continuous_apply (i+1)).sub (continuous_apply i)).abs
  -- the truncated gradient is a local test
  have cut (k : ℕ) : ∫ p, min |grad p i| k ∂μ ≤ B := by
    have c : Continuous fun p : Profile ℝ => min |grad p i| k := cg.min continuous_const
    have b (p : Profile ℝ) : |min |grad p i| k| ≤ k := by
      rw [abs_of_nonneg (le_min (abs_nonneg _) k.cast_nonneg)]
      exact min_le_right _ _
    have loc : ∃ J : Finset ℤ, ∀ p q, EqOn p q (J : Set ℤ) →
        min |grad p i| (k : ℝ) = min |grad q i| k := by
      refine ⟨{i,i+1},fun p q e => ?_⟩
      simp only [grad]
      rw [e (by simp : i ∈ (({i,i+1} : Finset ℤ) : Set ℤ)),
        e (by simp : i+1 ∈ (({i,i+1} : Finset ℤ) : Set ℤ))]
    obtain ⟨int,conv⟩ := lim _ c ⟨k,b⟩ loc
    refine le_of_tendsto' conv fun m => ?_
    rw [div_le_iff₀ (hT m)]
    have each (t : ℝ) : ∫ ω, min |grad (lineProfile N W v t ω) i| k ∂P ≤ B := by
      refine le_trans (integral_mono_of_nonneg
        (Eventually.of_forall fun ω => le_min (abs_nonneg _) k.cast_nonneg) (bound t).1.abs
        (Eventually.of_forall fun ω => ?_)) (bound t).2
      refine (min_le_left _ _).trans (le_of_eq ?_)
      simp only [grad, repin]
      congr 1
      ring
    calc _ ≤ ∫ _ in Icc 0 (T m), B := by
          exact setIntegral_mono_on (int m) (integrableOn_const (by simp)) measurableSet_Icc
            fun t _ => each t
      _ = B * T m := by simp [(hT m).le, mul_comm]
  -- monotone limit
  have low : ∫⁻ p, ENNReal.ofReal |grad p i| ∂μ ≤ ENNReal.ofReal B := by
    have m (k : ℕ) : Measurable fun p : Profile ℝ => ENNReal.ofReal (min |grad p i| k) :=
      ENNReal.measurable_ofReal.comp (cg.min continuous_const).measurable
    have t := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (F := fun p : Profile ℝ => ENNReal.ofReal |grad p i|) (fun k => (m k).aemeasurable)
      (Eventually.of_forall fun p a b hab => ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.2 hab)))
      (Eventually.of_forall fun p => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop ⌈|grad p i|⌉₊] with k hk
        rw [min_eq_left (Nat.ceil_le.1 hk)]))
    refine le_of_tendsto' t fun k => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      (bounded_integrable (cg.min continuous_const).measurable.aemeasurable (M := k) fun p => by
        rw [abs_of_nonneg (le_min (abs_nonneg _) k.cast_nonneg)]
        exact min_le_right _ _)
      (Eventually.of_forall fun p => le_min (abs_nonneg _) k.cast_nonneg)]
    exact ENNReal.ofReal_le_ofReal (cut k)
  have hm : AEStronglyMeasurable (fun p : Profile ℝ => grad p i) μ :=
    ((continuous_apply (i+1)).sub (continuous_apply i)).aestronglyMeasurable
  have int : Integrable (fun p : Profile ℝ => grad p i) μ := by
    refine ⟨hm,?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
    exact low.trans_lt ENNReal.ofReal_lt_top
  refine ⟨int,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => abs_nonneg _)
    cg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB low

/-- The coordinates of a local limit are integrable. -/
theorem limit_coord (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (i : ℤ) : Integrable (fun p => p i) μ := by
  have G (j : ℤ) := (limit_gradient h hg hl j).1
  induction i using Int.induction_on with
  | zero => exact (integrable_zero _ _ _).congr (hl.2.1.mono fun p e => e.symm)
  | succ i ih =>
    refine (ih.add (G i)).congr (Eventually.of_forall fun p => ?_)
    simp [grad]
  | pred i ih =>
    refine (ih.sub (G (-(i:ℤ) - 1))).congr (Eventually.of_forall fun p => ?_)
    simp [grad]

lemma limit_preserving (h : BrownianClocks P N W) (hl : SlopeLimit P N W v μ) (i : ℤ) :
    MeasurePreserving (fun p => repin (Graphical.shift i p)) μ μ :=
  ⟨(repinShift_continuous i).measurable,(limit_shift h hl i).map_eq⟩

/-- **The spatial average.** Both one-sided averages of the gradient converge in mean to one
function A, invariant under the shift, with the mean of the gradient. -/
theorem limit_average (h : BrownianClocks P N W) (hg : IsSpeed 0 g)
    (hl : SlopeLimit P N W v μ) :
    ∃ A : Profile ℝ → ℝ, Integrable A μ ∧ ∫ p, A p ∂μ = ∫ p, grad p 0 ∂μ ∧
      (A ∘ shiftMap) =ᵐ[μ] A ∧
      Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p n - p 0) - A p| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p| ∂μ) atTop (𝓝 0) := by
  have hμ := hl.1
  have hσ : MeasurePreserving shiftMap μ μ := limit_preserving h hl 1
  have hG := (limit_gradient h hg hl 0).1
  obtain ⟨A,hA,mean,hT⟩ := l1_meanErgodic hσ hG
  have inv := l1_limit_invariant hσ hG hA hT
  have fwd : Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p n - p 0) - A p| ∂μ) atTop (𝓝 0) := by
    refine hT.congr fun n => integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [birkhoffAverage, birkhoffSum_grad, smul_eq_mul]
  refine ⟨A,hA,mean,inv,fwd,fwd.congr fun n => ?_⟩
  -- the shift by -n carries the forward average to the backward one
  set ψ : Profile ℝ → Profile ℝ := fun p => repin (Graphical.shift (-(n:ℤ)) p) with hψ_def
  have hψ : MeasurePreserving ψ μ μ := limit_preserving h hl (-(n:ℤ))
  have iter := iterate_invariant hσ inv n
  have Aψ : ∀ᵐ p ∂μ, A (ψ p) = A p := by
    filter_upwards [hψ.quasiMeasurePreserving.ae_eq_comp iter,hl.2.1] with p e h0
    have back : shiftMap^[n] (ψ p) = p := by
      rw [hψ_def,iterate_repin]
      funext j
      simp only [repin, Graphical.shift]
      ring_nf
      rw [h0,sub_zero]
    have e' : A (shiftMap^[n] (ψ p)) = A (ψ p) := e
    rw [back] at e'
    exact e'.symm
  have hm : Measurable fun q : Profile ℝ => (n:ℝ)⁻¹ * (q n - q 0) := by fun_prop
  have hF : AEStronglyMeasurable (fun q : Profile ℝ => |(n:ℝ)⁻¹ * (q n - q 0) - A q|) μ :=
    continuous_abs.comp_aestronglyMeasurable (hm.aestronglyMeasurable.sub hA.aestronglyMeasurable)
  rw [← integral_comp_preserving hψ hF]
  refine integral_congr_ae ?_
  filter_upwards [Aψ] with p e
  rw [e]
  simp only [hψ_def, repin, Graphical.shift]
  ring_nf

end TetrominoDeposition.Mix.ZeroRays
