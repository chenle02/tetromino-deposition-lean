/-
Le Chen. L:mix-rate: a gain over one physical duration, not an integer number
of units, bounds the rate at half that gain. Repeat it N times and wait up to one more unit; for
large N the lost drift is less than the other half of the gain.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Gains

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.FastPathRate

open Graphical Cell
open Cell.Rate (score_cat costOf)
open Ages (Diagram)
open Ages.SpeedInputProof (d_pos')

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma rate_le_cost (b : ℝ) {m : ℕ} (hm : 1 ≤ m) : stickyRate X b ≤ gainCost X b m := by
  rw [rate_eq]
  have h := ((gains X).limit b).1.1 ⟨m, hm, rfl⟩
  simpa only [gainCost, costOf, neg_div] using h

/-- The score of the flat start at the origin after the physical time T is at least c. -/
def Above (c : ℝ) (T : Time) : Set S :=
  {ω | c ≤ scoreFromZero X.N (marks ∘ X.B) .output 0 0 T ω}

lemma above_nonneg (T : Time) : X.law (Above X 0 T) = 1 := by
  have h : ∀ᵐ ω ∂X.law, ω ∈ Above X 0 T := by
    filter_upwards [search_event X.clocks.1] with ω hω
    exact (Nat.cast_nonneg _).trans (anchor_score hω.1 hω.2 (marks (X.B ω)) .output 0 T 0)
  refine le_antisymm prob_le_one ?_
  rw [← measure_univ (μ := X.law)]
  exact measure_mono_ae (h.mono fun ω hω _ => hω)

lemma above_repeat (c : ℝ) (T : Time) (N : ℕ) :
    X.law (Above X c T) ^ (N + 1) ≤ X.law (Above X ((N + 1 : ℕ) * c) ((N + 1 : ℕ) * T)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := score_cat (cell_inputs X.clocks) 0 ((N + 1 : ℕ) * T) T ((N + 1 : ℕ) * c) c
    have e1 : ((N + 1 : ℕ) : ℝ) * c + c = ((N + 1 + 1 : ℕ) : ℝ) * c := by push_cast; ring
    have e2 : ((N + 1 : ℕ) : Time) * T + T = ((N + 1 + 1 : ℕ) : Time) * T := by push_cast; ring
    rw [e1, e2] at h
    rw [pow_succ]
    exact (mul_le_mul_left ih _).trans h

/-- **The rate from one physical duration.** -/
theorem rate_of_real {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {T : Time} (hT : 0 < (T : ℝ))
    (h : p ≤ X.law.real (Above X ((flatSpeed X + X.d * b) * T) T)) :
    stickyRate X (b / 2) ≤ -Real.log p / ((X.α : ℝ) * T) := by
  have ha : (0 : ℝ) < X.α := X.pos
  have hd : 0 < X.d := d_pos' X
  have hp1 : p ≤ 1 := h.trans measureReal_le_one
  have hl : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp.le hp1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|flatSpeed X| + X.d * b) / X.α / (X.d * (b / 2) * T))
  let n := N + 1
  have hn0 : (0 : ℝ) < n := by positivity
  let m := ⌈(X.α : ℝ) * (n * T)⌉₊
  have hm1 : (X.α : ℝ) * (n * T) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < X.α * (n * T) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have hU : (X.physical m : ℝ) = m / X.α := time_eq X m
  have hle : (n : Time) * T ≤ X.physical m := by
    rw [← NNReal.coe_le_coe, hU, le_div_iff₀ ha]
    push_cast
    linarith
  let r := X.physical m - n * T
  have hr : (n : Time) * T + r = X.physical m := add_tsub_cancel_of_le hle
  have hrR : (n : ℝ) * T + r = m / X.α := by
    rw [← hU, ← hr]
    push_cast
    rfl
  have hr1 : (r : ℝ) ≤ 1 / X.α := by
    have : (m : ℝ) / X.α ≤ n * T + 1 / X.α := by
      rw [div_le_iff₀ ha, add_mul, one_div_mul_cancel ha.ne']
      linarith
    linarith
  have chance : p ^ n ≤ gainChance X (b / 2) m := by
    have h1 : ENNReal.ofReal p ≤ X.law (Above X ((flatSpeed X + X.d * b) * T) T) :=
      ENNReal.ofReal_le_of_le_toReal h
    have h2 := (pow_le_pow_left h1 (N + 1)).trans (above_repeat X _ T N)
    have h3 := score_cat (cell_inputs X.clocks) 0 (n * T) r
      (n * ((flatSpeed X + X.d * b) * T)) 0
    have h4 : X.law {ω | (0 : ℝ) ≤ scoreFromZero X.N (marks ∘ X.B) .output 0 0 r ω} = 1 :=
      above_nonneg X r
    rw [h4, mul_one, add_zero, hr] at h3
    rw [gain_eq, measureReal_def]
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_
    rw [ENNReal.ofReal_pow hp.le]
    refine (h2.trans h3).trans (measure_mono fun ω hω => ?_)
    refine le_trans ?_ (show (n : ℝ) * ((flatSpeed X + X.d * b) * T) ≤ _ from hω)
    rw [hU, ← hrR]
    have hN' : (|flatSpeed X| + X.d * b) / X.α ≤ n * (X.d * (b / 2) * T) := by
      have := (div_lt_iff₀ (by positivity)).mp hN
      refine this.le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      simp only [n]; push_cast; linarith
    have h5 : (flatSpeed X + X.d * (b / 2)) * r ≤ (|flatSpeed X| + X.d * b) / X.α := by
      rw [one_div] at hr1
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_right ?_ r.2).trans
        (mul_le_mul_of_nonneg_left hr1 (by positivity))
      have := le_abs_self (flatSpeed X)
      nlinarith [mul_pos hd hb]
    nlinarith
  refine (rate_le_cost X _ hm).trans ?_
  have hlog := Real.log_le_log (pow_pos hp n) chance
  rw [Real.log_pow] at hlog
  calc gainCost X (b / 2) m ≤ n * -Real.log p / m := by
        unfold gainCost
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    _ ≤ n * -Real.log p / (X.α * (n * T)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm1
    _ = _ := by field_simp

end TetrominoDeposition.Mix.FastPathRate
