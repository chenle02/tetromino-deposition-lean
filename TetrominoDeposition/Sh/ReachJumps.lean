/-
Le Chen. P:sh-chord, U1: the compound Poisson law of the statement, its generating function
and its mean. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ReachSmall
public import TetrominoDeposition.Cell.PoissonAverage
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Reach

open Graphical Cell Landing

variable {μ : Measure Mark} {ζ : ℂ} {s : ℝ}

/-- The number of offsets with an outward jump d. -/
def hits (g : Mark) (d : ℕ) : ℕ :=
  ((Finset.range (width g)).filter fun j => width g - 1 - j + chordEdge g = d).card

lemma hits_near : ∀ (e : Bool) (g : Mark), ∀ d ∈ Finset.range 4,
    ((near 0).filter fun a => jump e g (0-a) = d+1).card = hits g (d+1) := by
  unfold hits chordEdge near jump chordEdge; decide +kernel

lemma jump_small : ∀ (e : Bool) (g : Mark), ∀ a ∈ near 0, jump e g (0-a) < 5 := by
  unfold near jump chordEdge; decide +kernel

/-- Sum over the anchors, grouped by the jump. -/
lemma group_jumps (e : Bool) (g : Mark) (ζ : ℂ) :
    ∑ a ∈ near 0, (ζ ^ jump e g (0-a) - 1) =
      ∑ d ∈ Finset.range 4, (hits g (d+1) : ℂ) * (ζ ^ (d+1) - 1) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range 5) (g := fun a => jump e g (0-a))
    fun a ha => Finset.mem_range.2 (jump_small e g a ha)]
  rw [Finset.sum_range_succ']
  have z : ∑ a ∈ (near 0).filter (fun a => jump e g (0-a) = 0), (ζ ^ jump e g (0-a) - 1) = 0 :=
    Finset.sum_eq_zero fun a ha => by rw [(Finset.mem_filter.1 ha).2]; simp
  rw [z,add_zero]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hits_near e g d hd,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

lemma clock_jump (h : 0 < chordClock μ) (d : ℕ) :
    chordClock μ * chordJump μ d = ∑ g : Mark, μ.real {g} * hits g d := by
  rw [chordJump,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]; rfl

lemma jump_nonneg (h : 0 < chordClock μ) (d : ℕ) : 0 ≤ chordJump μ d :=
  mul_nonneg (inv_nonneg.2 h.le) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))

/-- The rate tested by ζ, for the law μ of the marks. -/
lemma rate_sum [IsProbabilityMeasure μ] (h : 0 < chordClock μ) (e : Bool) (ζ : ℂ) :
    ∑ a ∈ near 0, ∫ g, (ζ ^ jump e g (0-a) - 1) ∂μ =
      chordClock μ * ∑ d ∈ Finset.range 4, (chordJump μ (d+1) : ℂ) * (ζ ^ (d+1) - 1) := by
  have i (a : ℤ) : ∫ g, (ζ ^ jump e g (0-a) - 1) ∂μ =
      ∑ g : Mark, (μ.real {g} : ℂ) * (ζ ^ jump e g (0-a) - 1) := by
    rw [integral_fintype .of_finite]
    exact Finset.sum_congr rfl fun g _ => by rw [Complex.real_smul]
  simp only [i]
  rw [Finset.sum_comm,Finset.mul_sum]
  simp only [← Finset.mul_sum,group_jumps]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_assoc,← Complex.ofReal_mul,clock_jump h]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by ring

lemma mean_one (h : 0 < chordClock μ) :
    ∑ d ∈ Finset.range 4, ((d:ℝ)+1) * chordJump μ (d+1) = 1 := by
  have key : ∀ g : Mark, ∑ d ∈ Finset.range 4, ((d:ℝ)+1) * hits g (d+1) =
      width g * (((width g : ℝ) - 1) / 2 + chordEdge g) := by
    intro g
    have n : 2 * ∑ d ∈ Finset.range 4, (d+1) * hits g (d+1) + width g =
        width g * (width g + 2 * chordEdge g) := by
      revert g; unfold hits chordEdge; decide +kernel
    have r := congrArg (Nat.cast : ℕ → ℝ) n
    push_cast at r ⊢
    linarith
  have m : chordClock μ * ∑ d ∈ Finset.range 4, ((d:ℝ)+1) * chordJump μ (d+1) = chordClock μ := by
    rw [Finset.mul_sum]
    calc _ = ∑ d ∈ Finset.range 4, ∑ g : Mark, μ.real {g} * (((d:ℝ)+1) * hits g (d+1)) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [mul_left_comm,clock_jump h,Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ => by ring
      _ = chordClock μ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun g _ => by rw [← Finset.mul_sum,key]
  exact mul_left_cancel₀ h.ne' (m.trans (mul_one _).symm)

/-- E ζ^K for a Poisson variable K. -/
lemma poisson_power (r : ℝ≥0) (ζ : ℂ) :
    ∫ k, ζ ^ k ∂poissonMeasure r = Complex.exp (r * (ζ - 1)) := by
  rw [integral_poissonMeasure]
  have e (k : ℕ) : (Real.exp (-r) * (r:ℝ) ^ k / k.factorial) • ζ ^ k =
      Complex.exp (-r) * ((r * ζ) ^ k / k.factorial) := by
    rw [Complex.real_smul]; push_cast; ring
  simp only [e]
  rw [tsum_mul_left,← (NormedSpace.expSeries_div_hasSum_exp (r * ζ : ℂ)).tsum_eq.symm,
    ← Complex.exp_eq_exp_ℂ,← Complex.exp_add]
  congr 1; ring

instance : IsProbabilityMeasure (chordJumpLaw μ s) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

lemma law_power (h : 0 < chordClock μ) (hs : 0 ≤ s) (ζ : ℂ) :
    ∫ k, ζ ^ k ∂chordJumpLaw μ s =
      Complex.exp (s * ∑ d ∈ Finset.range 4, (chordJump μ (d+1) : ℂ) * (ζ ^ (d+1) - 1)) := by
  rw [chordJumpLaw,integral_map (Measurable.of_discrete).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable]
  have split (k : Fin 4 → ℕ) : ζ ^ (∑ d : Fin 4, (d.val+1) * k d) =
      ∏ d : Fin 4, (ζ ^ (d.val+1)) ^ k d := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun d _ => pow_mul _ _ _
  simp only [split]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun (d : Fin 4) (k : ℕ) => (ζ ^ (d.val+1)) ^ k)]
  simp only [poisson_power]
  rw [← Complex.exp_sum,Finset.sum_range,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hs (jump_nonneg h _))]
  push_cast; ring

lemma law_mean (h : 0 < chordClock μ) (hs : 0 ≤ s) :
    Integrable (fun k : ℕ => (k:ℝ)) (chordJumpLaw μ s) ∧ ∫ k, (k:ℝ) ∂chordJumpLaw μ s = s := by
  let Q := Measure.pi fun d : Fin 4 => poissonMeasure (s * chordJump μ (d + 1)).toNNReal
  have co (d : Fin 4) := poisson_average (P := Q) (X := fun k : Fin 4 → ℕ => k d)
    (measurePreserving_eval
      (fun d : Fin 4 => poissonMeasure (s * chordJump μ (d + 1)).toNNReal) d).hasLaw
  have e : (fun k : Fin 4 → ℕ => ((∑ d : Fin 4, (d.val+1) * k d : ℕ) : ℝ)) =
      fun k => ∑ d : Fin 4, ((d.val:ℝ)+1) * (k d : ℝ) := by funext k; push_cast; rfl
  have i : Integrable (fun k : Fin 4 → ℕ => ∑ d : Fin 4, ((d.val:ℝ)+1) * (k d : ℝ)) Q :=
    integrable_finsetSum _ fun d _ => (co d).1.const_mul _
  rw [chordJumpLaw]
  constructor
  · rw [integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
      (Measurable.of_discrete).aemeasurable]
    change Integrable (fun k : Fin 4 → ℕ => ((∑ d : Fin 4, (d.val+1) * k d : ℕ) : ℝ)) Q
    rwa [e]
  · rw [integral_map (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
    change ∫ k : Fin 4 → ℕ, ((∑ d : Fin 4, (d.val+1) * k d : ℕ) : ℝ) ∂Q = s
    rw [e,integral_finsetSum _ fun d _ => (co d).1.const_mul _]
    simp only [integral_const_mul,(co _).2,Real.coe_toNNReal _ (mul_nonneg hs (jump_nonneg h _))]
    have m := congrArg (s * ·) (mean_one h)
    simp only [mul_one,Finset.sum_range,Finset.mul_sum] at m
    refine Eq.trans ?_ m
    exact Finset.sum_congr rfl fun d _ => by ring

/-- Laws on ℕ with the same E ζ^K on the unit circle agree. -/
lemma law_ext {ν ν' : Measure ℕ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∫ k, ζ ^ k ∂ν = ∫ k, ζ ^ k ∂ν') : ν = ν' := by
  have mc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have e : ν.map (Nat.cast : ℕ → ℝ) = ν'.map Nat.cast := by
    refine Measure.ext_of_charFun ?_
    funext ξ
    have k (ρ : Measure ℕ) : charFun (ρ.map (Nat.cast : ℕ → ℝ)) ξ =
        ∫ k, Complex.exp (ξ * Complex.I) ^ k ∂ρ := by
      rw [charFun_apply_real,integral_map mc.aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun k => ?_)
      simp only
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [k,k]
    exact h _ (Complex.norm_exp_ofReal_mul_I ξ)
  refine Measure.ext_of_singleton fun k => ?_
  have p := congrArg (fun ρ : Measure ℝ => ρ {(k:ℝ)}) e
  simp only [Measure.map_apply mc (measurableSet_singleton _)] at p
  have q : (Nat.cast : ℕ → ℝ) ⁻¹' {(k:ℝ)} = {k} := by ext j; simp
  rwa [q] at p

end TetrominoDeposition.Sh.Reach
