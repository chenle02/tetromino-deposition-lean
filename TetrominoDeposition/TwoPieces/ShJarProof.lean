/-
T:sh-order U1. Physical height in the variance test of E:sh-chord-3. Book, Chapter 20.
-/
module

public import TetrominoDeposition.TwoPieces.ShJarProofFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.TwoPieces
open Graphical LineVariance

namespace ShJar

/-- A logarithm to any fixed power costs at most a quarter power eventually. -/
lemma log_factor (q : ℝ) : ∀ᶠ t : ℝ in atTop,
    Real.log (2 + t) ^ q ≤ t ^ (1 / 4 : ℝ) := by
  have shift : Tendsto (fun t : ℝ => 2 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 tendsto_id
  have small := ((isLittleO_log_rpow_rpow_atTop q
    (show (0 : ℝ) < 1 / 8 by norm_num)).comp_tendsto shift).bound one_pos
  filter_upwards [small, eventually_ge_atTop (2 : ℝ)] with t h ht
  have hp : 0 < t := by linarith
  have hl : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
  simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 + t) _), one_mul] at h
  calc
    _ ≤ (2 + t) ^ (1 / 8 : ℝ) := h
    _ ≤ (t ^ 2) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
    _ = t ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num

/-- At large times the square root in the all-time bound is at most twice
the square root of time. The same half-constant works at every time. -/
lemma estimate {a : ℝ} (ha : 0 < a) (q : ℝ) {V : ℝ → ℝ}
    (lower : ∀ t : ℝ, 0 ≤ t →
      a * (t / (√(1 + t) * Real.log (2 + t) ^ q)) ≤ V t) :
    PieceJarEstimate (a / 2) (fun t => Real.log (2 + t) ^ q) V := by
  have scaled (t : ℝ) (ht : 2 ≤ t) :
      a / 2 * (t ^ (3 / 8 : ℝ) / Real.log (2 + t) ^ q) ≤ t ^ (-(1 / 8) : ℝ) * V t := by
    have hp : 0 < t := by linarith
    have hl : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
    have root : √(1 + t) ≤ 2 * t ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt (show 0 ≤ 1 + t by linarith),
        Real.sqrt_nonneg t]
    calc
      _ = t ^ (-(1 / 8) : ℝ) *
          (a * (t / ((2 * t ^ (1 / 2 : ℝ)) * Real.log (2 + t) ^ q))) := by
        have e : t ^ (3 / 8 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (-(1 / 8) : ℝ) * t := by
          rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne']
          norm_num
        field_simp
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) (lower t hp.le)
        exact div_le_div_of_nonneg_left hp.le (by positivity)
          (mul_le_mul_of_nonneg_right root (by positivity))
  refine ⟨?_, scaled, ?_⟩
  · intro t ht
    have hl : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
    exact (mul_le_mul_of_nonneg_right (half_le_self ha.le) (by positivity)).trans (lower t ht)
  · have growth : Tendsto (fun t : ℝ => a / 2 * t ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' _ ?_ growth
    filter_upwards [log_factor q, eventually_ge_atTop (2 : ℝ)] with t h ht
    have hp : 0 < t := by linarith
    have hl : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (half_pos ha).le) (scaled t ht)
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t ^ (1 / 8 : ℝ))).trans_eq ?_
    rw [← Real.rpow_add hp]
    norm_num

end ShJar

/-- U1 of T:sh-order. The constant is fixed before both choices of mark
and before the probability spaces carrying the clocks. -/
theorem shJarTarget.{u} : ShJarTarget.{u} := by
  rintro ⟨a, ha, lower⟩
  have piece (g : Mark) (rule : Rule ℕ)
      (hr : ∀ j ∈ footprint g, ∀ v, rule g j v = raise g j v)
      (hm : leastMass (Measure.dirac g) = 1) :
      PieceJarLower.{u} rule g (a / 2)
        (fun t => Real.log (2 + t) ^ ((logPower (Measure.dirac g) : ℝ) / 2)) := by
    intro Ω _ P _ N hN
    have input := ShJar.inputs hN g
    refine ⟨ShJar.flat_solution hr hN, ?_⟩
    intro H hH
    have eq (t : Time) : (fun ω => (H ω t 0 : ℝ)) =ᵐ[P]
        fun ω => (lineHeight (N ω) (fun _ => g) t 0 : ℝ) := by
      filter_upwards [ShJar.flat_unique hr hN hH] with ω hω
      rw [hω]
      rfl
    constructor
    · intro t
      exact (memLp_congr_ae (eq t)).mpr
        (finiteSecondMoment.{u} (Measure.dirac g) Ω P N (fun _ _ => g) input t)
    · refine ShJar.estimate ha ((logPower (Measure.dirac g) : ℝ) / 2) ?_
      intro t ht
      have h := lower (Measure.dirac g) Ω P N (fun _ _ => g) input t.toNNReal
      rw [hm, Real.sqrt_one, mul_one, Real.coe_toNNReal _ ht] at h
      exact h.trans_eq (variance_congr (eq t.toNNReal)).symm
  obtain ⟨sm, sq, bm, bq⟩ := shJarParameters
  refine ⟨a / 2, half_pos ha, ?_, ?_⟩
  · simpa only [sq, Nat.cast_one, Real.sqrt_eq_rpow] using
      piece squareMark squareRule ShJar.square_raise sm
  · simpa only [bq, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] using
      piece barMark barRule ShJar.bar_raise bm

end TetrominoDeposition.TwoPieces
