/-
Le Chen. Variance of the mean cost as a function of the Poisson count. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonMoments
public import TetrominoDeposition.Ring.StepDistance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter

namespace TetrominoDeposition.Ring

open Graphical

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

private lemma copy_l2 {X : S → ℝ} (h : MemLp X 2 P) :
    MemLp (fun w : S × S => X w.1 - X w.2) 2 (P.prod P) :=
  (h.comp_fst P).sub (h.comp_snd P)

private lemma copy_square {X : S → ℝ} (h : MemLp X 2 P) :
    (∫ w : S × S, (X w.1 - X w.2)^2 ∂P.prod P) = 2 * variance X P := by
  have hz : (∫ w : S × S, X w.1 - X w.2 ∂P.prod P) = 0 := by
    rw [integral_sub ((h.comp_fst P).integrable one_le_two)
      ((h.comp_snd P).integrable one_le_two), integral_fun_fst, integral_fun_snd, sub_self]
  rw [← variance_of_integral_eq_zero (copy_l2 h).aemeasurable hz, two_mul]
  simpa only [sub_eq_add_neg, Pi.neg_apply, variance_neg] using variance_add_prod h h.neg

/-- Compare two variables by evaluating their changes on two independent
copies of the sample point. -/
private lemma variance_le_of_dist {X Y : S → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (h : ∀ i j, |X i - X j| ≤ |Y i - Y j|) :
    variance X P ≤ variance Y P := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 from zero_lt_two)
  rw [← copy_square hx, ← copy_square hy]
  refine integral_mono (copy_l2 hx).integrable_sq (copy_l2 hy).integrable_sq fun w => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h w.1 w.2) 2

lemma cost_variance {L : ℕ} [NeZero L] {C : ℝ} (hC : 0 < C) {f : ℕ → ℝ}
    (hf : ∀ j, 1 / (L : ℝ) ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ C / (L : ℝ))
    (t : Time) (N : S → ℕ) (hm : Measurable N) (hn : HasLaw N (poissonMeasure (L*t)) P) :
    MemLp (f ∘ N) 2 P ∧ (t : ℝ) / L ≤ variance (f ∘ N) P ∧
      variance (f ∘ N) P ≤ C^2 * (t : ℝ) / L := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hN := poisson_memLp hm hn
  have hF : MemLp (f ∘ N) 2 P := by
    have hb : MemLp (fun ω => C / (L : ℝ) * (N ω : ℝ) + |f 0|) 2 P :=
      (hN.const_mul (C / (L : ℝ))).add (memLp_const |f 0|)
    refine hb.mono' ((measurable_of_countable f).comp hm).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, comp_apply]
    have hh := (step_dist hf (N ω) 0).2
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (N ω) : (0:ℝ) ≤ N ω)] at hh
    calc
      |f (N ω)| = |(f (N ω) - f 0) + f 0| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hh le_rfl)
  have hval (c : ℝ) :
      variance (fun ω => c / (L : ℝ) * (N ω : ℝ)) P = c^2 * (t : ℝ) / L := by
    rw [variance_const_mul, poisson_variance hm hn, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp
  refine ⟨hF, ?_, ?_⟩
  · have hv := hval 1
    rw [one_pow, one_mul] at hv
    rw [← hv]
    refine variance_le_of_dist (hN.const_mul (1 / (L : ℝ))) hF fun i j => ?_
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos zero_lt_one hL), one_div, inv_mul_eq_div]
    exact (step_dist hf (N i) (N j)).1
  · rw [← hval C]
    refine variance_le_of_dist hF (hN.const_mul (C / (L : ℝ))) fun i j => ?_
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos hC hL)]
    exact (step_dist hf (N i) (N j)).2

end TetrominoDeposition.Ring
