/-
Le Chen. A square moment at each observation and arbitrarily many arrivals. Book, Chapters 4
and 17.
-/
module

public import TetrominoDeposition.Ring.CountLaw
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The bound n² ≤ 4ⁿ gives an absolutely summable majorant even at rate zero. -/
lemma poisson_memLp {X : Ω → ℕ} {r : Time} (hm : Measurable X)
    (hx : HasLaw X (poissonMeasure r) P) : MemLp (fun ω => (X ω : ℝ)) 2 P := by
  refine (memLp_two_iff_integrable_sq
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hm).aestronglyMeasurable).mpr ?_
  have mf := (measurable_of_countable (fun n : ℕ => (n : ℝ) ^ 2)).aestronglyMeasurable
    (μ := P.map X)
  refine (integrable_map_measure mf hm.aemeasurable).mp ?_
  rw [hx.map_eq, integrable_poissonMeasure_iff]
  have hs := (Real.summable_pow_div_factorial ((2 : ℝ)^2 * r)).mul_left (Real.exp (-(r : ℝ)))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
  have hn : (n : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (show n ≤ 2 ^ n from Nat.lt_two_pow_self.le)
  have he : ((2 : ℝ)^n)^2 = ((2 : ℝ)^2)^n := by
    rw [← pow_mul, ← pow_mul, mul_comm n 2]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2)
    (by positivity)).trans_eq ?_
  rw [he, mul_pow]
  ring

/-- For each integer start, the probability of no further arrivals is at most
the probability of an empty interval of any integer length. Intersect over
the starts before choosing the next observation on the realized path. -/
lemma total_unbounded (L : ℕ) [NeZero L] [IsProbabilityMeasure P] {N : Ω → Counts}
    (h : Clocks P N) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ t : ℕ, j < total (sites L (N ω)) t := by
  let K := fun ω => total (sites L (N ω))
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hall : ∀ᵐ ω ∂P, ∀ s : ℕ, ∃ t : ℕ, K ω s < K ω t := by
    refine ae_all_iff.mpr fun s => ?_
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    apply ge_of_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp))
    refine Eventually.of_forall fun m => ?_
    have hs : (s : Time) ≤ ((s + m : ℕ) : Time) := by exact_mod_cast Nat.le_add_right s m
    have hz := (total_increment_law L h hs).measureReal_eq (p := fun k => k = 0)
      (measurableSet_singleton (0 : ℕ))
    change P.real {ω | K ω (s + m : ℕ) - K ω s = 0} =
      (poissonMeasure (L * (((s + m : ℕ) : Time) - s))).real {0} at hz
    simp only [Nat.cast_add, add_tsub_cancel_left, poissonMeasure_real_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, NNReal.coe_mul, NNReal.coe_natCast] at hz
    refine le_trans (measureReal_mono ?_) hz.le
    intro ω hω
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun e => hω ⟨s+m,by simpa only [Nat.cast_add] using e⟩)
  filter_upwards [hall] with ω hw j
  induction j with
  | zero =>
    obtain ⟨t,ht⟩ := hw 0
    exact ⟨t,lt_of_le_of_lt (Nat.zero_le _) ht⟩
  | succ j ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := hw s
    exact ⟨t,lt_of_le_of_lt (Nat.succ_le_of_lt hs) ht⟩

end TetrominoDeposition.Ring
