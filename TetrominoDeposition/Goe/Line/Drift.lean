/-
Le Chen. Two-sided Brownian motion for the proof of T:goe-flat: the change of drift on an
interval, for every positive rate, from the shift of the path at rate two; and the five facts.
Book, Chapter 18. Statement: Goe/BrownianLineTarget.lean.
-/
module

public import TetrominoDeposition.Goe.BrownianLineTarget
import TetrominoDeposition.Goe.DefinitionsAgree
import TetrominoDeposition.Goe.Line.Small
import TetrominoDeposition.Goe.Jump.Brownian

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Line

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {V W : ℝ≥0} {B : S → ℝ → ℝ}

/-- A multiple of the motion is a motion, with the rate times the square. -/
lemma line_scale (hB : LineBrownian Q V B) {c : ℝ} (hc : c ^ 2 * V = W) :
    LineBrownian Q W fun s x => c * B s x where
  measurable := measurable_pi_iff.2 fun x => (value_meas hB x).const_mul c
  continuous s := continuous_const.mul (hB.continuous s)
  pinned s := by simp [hB.pinned]
  independent n t ht := by
    have := (hB.independent n t ht).comp (fun _ x => c * x) fun _ => measurable_const_mul c
    convert this using 2 with i
    ext s
    simp only [Function.comp_apply]
    ring
  gaussian x y h := by
    have := gaussianReal_const_mul (hB.gaussian x y h) c
    rw [mul_zero] at this
    have e : (NNReal.mk (c ^ 2) (sq_nonneg c)) * (V * (y - x).toNNReal) = W * (y - x).toNNReal := by
      rw [← mul_assoc]
      congr 1
      exact NNReal.eq hc
    rw [e] at this
    refine this.congr (.of_forall fun s => ?_)
    change c * B s y - c * B s x = c * (B s y - B s x)
    ring

/-- The point of [a,b] nearest to x, by distances. -/
lemma clampTo_eq {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    clampTo a b x = (|x - a| - |x - b| + a + b) / 2 := by
  unfold clampTo
  rcases le_total x a with h1 | h1
  · rw [min_eq_right (h1.trans h), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rcases le_total x b with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_left h2, max_eq_right h, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      ring

/-- **The change of drift on an interval.** -/
theorem lineDrift : LineDrift := by
  intro S _ Q _ V B hV hB p a b hab
  have V0 : (0 : ℝ) < V := by exact_mod_cast hV
  set c : ℝ := √(2 / V) with hcd
  have c0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have c2 : c ^ 2 = 2 / V := Real.sq_sqrt (by positivity)
  have hB' : TwoSidedMotion Q fun s x => c * B s x :=
    twoSidedMotion_iff.2 (line_scale hB (by rw [c2]; push_cast; field_simp))
  have key := Jump.path_shift hB' (n := 1) (fun _ => p / (V * c)) (fun _ => a) fun _ => b
  simp only [Fin.sum_univ_one] at key
  have var : variance (fun s => p / (V * c) * (c * B s b - c * B s a)) Q =
      (b - a) * p ^ 2 / V := by
    rw [variance_const_mul, Jump.increment_variance hB', abs_of_nonneg (by linarith), div_pow,
      mul_pow, c2]
    field_simp
  rw [var] at key
  have dens : (fun s => ENNReal.ofReal (Real.exp
      (p / (V * c) * (c * B s b - c * B s a) - (b - a) * p ^ 2 / V / 2))) =
        fun s => ENNReal.ofReal (driftWeight V p a b (B s)) := by
    funext s
    rw [driftWeight]
    congr 3
    · field_simp
    · field_simp
  rw [dens] at key
  -- back to rate V
  have mD : Measurable fun (H : ℝ → ℝ) x => c⁻¹ * H x := by fun_prop
  have m := hB'.measurable
  have back := congrArg (Measure.map fun (H : ℝ → ℝ) x => c⁻¹ * H x) key
  have mR : Measurable fun s x =>
      c * B s x + p / (V * c) * (|x - a| + |b| - |x - b| - |a|) :=
    measurable_pi_iff.2 fun x => ((value_meas hB x).const_mul c).add_const _
  rw [Measure.map_map mD m, Measure.map_map mD mR] at back
  convert back using 2
  · funext s x
    exact (inv_mul_cancel_left₀ c0.ne' _).symm
  · funext s x
    change _ = c⁻¹ * (c * B s x + p / (V * c) * (|x - a| + |b| - |x - b| - |a|))
    rw [mul_add, inv_mul_cancel_left₀ c0.ne', clampTo_eq hab, clampTo_eq hab, zero_sub, zero_sub,
      abs_neg, abs_neg]
    congr 1
    have : c⁻¹ * (p / (V * c)) = p / 2 := by
      have : c⁻¹ * (p / (V * c)) = p / (V * c ^ 2) := by field_simp
      rw [this, c2]
      field_simp
    rw [← mul_assoc, this]
    ring

/-- **The five facts** on two-sided Brownian motion. -/
theorem lineFacts : LineFacts := ⟨lineExistence, lineMaximal, lineGrowth, lineDrift, lineSmall⟩

end TetrominoDeposition.Goe.Line
