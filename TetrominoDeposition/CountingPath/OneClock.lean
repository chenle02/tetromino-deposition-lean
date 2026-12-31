/-
The chance of a multiple jump before T is bounded by T²/n for every n > 0.
Take a countable intersection over integer horizons, and combine the path
properties with the laws of the same process.
-/
module

public import TetrominoDeposition.CountingPath.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal

namespace TetrominoDeposition.CountingPath

lemma two_bound (r : ℝ≥0) : (poissonMeasure r).real {n | 2 ≤ n} ≤ (r : ℝ)^2 := by
  have he : {n : ℕ | 2 ≤ n} = ({0} ∪ {1} : Set ℕ)ᶜ := by
    ext n
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_singleton_iff]
    omega
  have hd : Disjoint ({0} : Set ℕ) {1} := by simp
  rw [he, probReal_compl_eq_one_sub (to_countable _).measurableSet,
    measureReal_union hd (measurableSet_singleton _),
    poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp only [pow_zero, pow_one, mul_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(r : ℝ))) r.coe_nonneg,
    Real.add_one_le_exp (-(r : ℝ))]

/-- We only use outer probability for this set. No uncountable intersection
of measurable events is assumed measurable. -/
def bad (T : ℝ≥0) : Set Record :=
  {x | ∃ t, 0 < t ∧ t ≤ T ∧ leftLim (path x) t + 1 < path x t}

lemma bad_step (s r : ℝ≥0) :
    raw.real (bad (s + r)) ≤ raw.real (bad s) + (r : ℝ)^2 := by
  let E := {x | 2 ≤ path x (s + r) - path x s}
  have hsub : bad (s + r) ⊆ bad s ∪ E := by
    rintro x ⟨t, ht, hu, hj⟩
    rcases le_or_gt t s with h | h
    · exact .inl ⟨t, ht, h, hj⟩
    · right
      have h₁ := (path_mono x).le_leftLim h
      have h₂ := path_mono x hu
      change 2 ≤ path x (s + r) - path x s
      omega
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ?_))
  unfold E
  rw [(path_increment (show s ≤ s + r from le_self_add)).measureReal_eq
    (p := fun n => 2 ≤ n) (to_countable _).measurableSet, add_tsub_cancel_left]
  exact two_bound _

lemma bad_grid (r : ℝ≥0) (n : ℕ) : raw.real (bad (n * r)) ≤ n * (r : ℝ)^2 := by
  induction n with
  | zero =>
    have he : bad 0 = ∅ := by
      ext x
      simp [bad]
    simp [he]
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact (bad_step _ _).trans (add_le_add ih le_rfl)

lemma bad_null (T : ℝ≥0) : raw (bad T) = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_not_gt fun hp => ?_) measureReal_nonneg
  obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ)^2 / raw.real (bad T))
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn₀ : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp hn'.ne')
  have h := bad_grid (T / n) n
  rw [mul_div_cancel₀ _ hn₀, NNReal.coe_div, NNReal.coe_natCast] at h
  apply (not_lt_of_ge h)
  calc
    (n : ℝ) * ((T : ℝ) / n)^2 = (T : ℝ)^2 / n := by field_simp
    _ < raw.real (bad T) := (div_lt_iff₀ hn').mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hp).mp hn)

theorem unit_jumps : ∀ᵐ x ∂raw, ∀ t, 0 < t → leftLim (path x) t < path x t →
    path x t = leftLim (path x) t + 1 := by
  have h : ∀ᵐ x ∂raw, ∀ n : ℕ, x ∉ bad n :=
    ae_all_iff.mpr fun n => by simpa only [ae_iff, not_not, ofPred_mem_eq] using bad_null n
  filter_upwards [h] with x hx
  intro t ht hj
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact le_antisymm (le_of_not_gt fun hgt => hx n ⟨t, ht, hn, hgt⟩) hj

/-- Existence of a simple rate-one counting process at one site. -/
theorem oneClock : OneClock := by
  refine ⟨Record, inferInstance, raw, inferInstance, path, path_measurable,
    ?_, path_independent, fun _ _ h => path_increment h⟩
  filter_upwards [path_eq 0, raw_zero, unit_jumps] with x h h₀ hu
  exact ⟨h.trans h₀, path_mono x, path_cadlag x, finite_jumps (path_mono x), hu⟩

end TetrominoDeposition.CountingPath
