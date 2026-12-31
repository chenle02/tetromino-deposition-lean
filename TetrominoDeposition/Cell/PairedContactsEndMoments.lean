/-
Le Chen. Normalizing the price by the moment of the flat increment. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsEndPrices
public import TetrominoDeposition.Cell.FlatIncrementsMoments

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PairedEnd

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {m : Counts} {s t : Time} {y a i : ℤ} {h : ℝ}

lemma mixed_power (p m : ℕ) {Y : ℝ} (hy : 0 ≤ Y) :
    Y^p * m ≤ Y^(p+2) + (m:ℝ)^(p+2) := by
  by_cases h : m = 0
  · subst m
    simp only [Nat.cast_zero, mul_zero]
    positivity
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  rcases le_total Y (m:ℝ) with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h p) (by positivity)).trans
      ((pow_succ _ p).symm.le.trans (pow_le_pow_right₀ hm (by omega)))
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Y^p)).trans
      ((pow_succ _ p).symm.le.trans (pow_le_pow_right₀ (hm.trans h) (by omega)))

lemma shifted_int (hc : MarkedClocks α μ N M) (t : Time) (n q : ℕ) :
    Integrable (fun w => (1 + |diff N M t n w|)^q) μ := by
  have eq : diff N M t n = diffScore N M t n 0 := rfl
  have hq : Integrable (fun w => |diff N M t n w|^q) μ := by
    simpa only [eq, ← abs_pow] using (diff_power hc t n q).abs
  have hm : Integrable (diff N M t n) μ := by
    simpa only [eq, pow_one] using diff_power hc t n 1
  refine Integrable.mono' (((integrable_const (1:ℝ)).add hq).const_mul (2^q))
    ((by fun_prop : Continuous fun x : ℝ => (1 + |x|)^q).measurable.comp_aemeasurable
      hm.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_add_pow_le q _

/-- Divide 1+|X| by its L^(p+2) norm. The normalized power integrates
to one, and its use costs exactly the scale T_p, including at p=0. -/
lemma normalize (hc : MarkedClocks α μ N M) (t : Time) (n p : ℕ) :
    ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z μ ∧ (∫⁻ w, Z w ∂μ) = 1 ∧
      ∀ (w : Ω) (k : ℕ), ENNReal.ofReal ((1 + |diff N M t n w|)^p) * k ≤
        ENNReal.ofReal (scale μ N M t n p) * (Z w + (k:ℝ≥0∞)^(p+2)) := by
  let X := fun w => 1 + |diff N M t n w|
  have hx : ∀ w, 1 ≤ X w := fun w => le_add_of_nonneg_right (abs_nonneg _)
  let q := p+2
  let U := ∫ w, X w^q ∂μ
  have hi : Integrable (fun w => X w^q) μ := shifted_int hc t n q
  have hU : 1 ≤ U := by
    have h := integral_mono (integrable_const (1:ℝ)) hi (fun w => one_le_pow₀ (hx w))
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hp : 0 < U := by linarith
  let d := U ^ (q:ℝ)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hdq : d ^ q = U := Real.rpow_inv_natCast_pow hp.le (by unfold q; omega)
  have hdp : d ^ p = scale μ N M t n p := by
    unfold d
    rw [← Real.rpow_mul_natCast hp.le, mul_comm, ← div_eq_mul_inv]
    simp only [q, Nat.cast_add, Nat.cast_ofNat]
    rfl
  let Y := fun w => (X w / d)^q
  have hy w : 0 ≤ Y w := pow_nonneg (div_nonneg (zero_le_one.trans (hx w)) hd.le) _
  have eq : Y = fun w => X w ^ q / U := by funext w; rw [← hdq, ← div_pow]
  have hyi : Integrable Y μ := eq.symm ▸ hi.div_const U
  refine ⟨fun w => ENNReal.ofReal (Y w), hyi.aemeasurable.ennreal_ofReal, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hyi (Eventually.of_forall hy), eq,
      integral_div, show (∫ w, X w ^ q ∂μ) = U from rfl, div_self hp.ne', ENNReal.ofReal_one]
  intro w k
  have hxw : 0 ≤ X w := zero_le_one.trans (hx w)
  rw [← hdp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (hy w) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_power p k (div_nonneg hxw hd.le))
    (pow_nonneg hd.le p))
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hd.ne']

end PairedEnd

end TetrominoDeposition.Cell
