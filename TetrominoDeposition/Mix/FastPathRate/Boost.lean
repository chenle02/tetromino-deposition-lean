/-
Le Chen. L:mix-rate: the boost. When the best path is in the thin region with
probability at least 1/2, extra launches in the best of the coded regions raise the score, and the
change of rate gives a lower bound on the chance of the raised score.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Thin
public import TetrominoDeposition.Mix.FastPathRate.RealGain
public import TetrominoDeposition.Cell.PowerRatePigeon

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.FastPathRate

open Graphical Cell Cell.Extra
open Ages (Diagram)
open Ages.SpeedInputProof (score_eq d_pos')
open Bridge (clock)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma clock_physical (s : Time) : clock X s = X.physical s := by
  apply NNReal.coe_injective
  rw [Bridge.clock_coe]
  exact (Real.coe_toNNReal _ (div_nonneg s.2 X.pos.le)).symm

/-- The score of the flat start is the height. -/
lemma flat_score {ω : S} (hn : good (X.N ω)) (T : Time) :
    scoreFromZero X.N (marks ∘ X.B) .output 0 0 T ω =
      flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) T 0 := by
  have h1 := flat_height X hn (frac X * T) 0
  rw [score_eq X, ← clock_physical, clock_frac, zero_div] at h1
  exact mul_left_cancel₀ (d_pos' X).ne' (sub_left_inj.mp h1)

/-- **The boost.** -/
theorem boost (d : ℤ) (L : ℕ) {K m w₀ : ℕ} (hK : 0 < K) (hm : 0 < m) (hw : 1 ≤ w₀) {c₀ : ℝ}
    (hconf : 1 / 2 ≤ X.law.real
      {ω | fieldOf (X.N ω) (X.B ω) ∈ confSet d L K m w₀ (initialLine 0) 0 c₀})
    (lam : Time) (hlam : 8 ≤ (lam : ℝ) * (m * K : ℕ)) {E : ℝ}
    (hE : (lam : ℝ) ^ 2 * (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * K)) ≤ E) :
    Real.exp (-(3 + 5 * m + E)) ≤
      X.law.real (Above X (c₀ + lam * (m * K : ℕ) / 2) ((m * K : ℕ) : Time)) := by
  have hT : ((horizon K m : Time) : ℝ) = (m * K : ℕ) := by simp [horizon]
  have tb := tube_boost d L X.clocks X.clocks lam hK hm hw (initialLine 0) 0 c₀
  have sf := score_le_flow d L X.clocks (horizon K m) (initialLine 0) 0
    (c₀ + lam * horizon K m / 2)
  have ab : X.law {ω | c₀ + lam * horizon K m / 2 ≤
      flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) (horizon K m) 0} ≤
      X.law (Above X (c₀ + lam * (m * K : ℕ) / 2) ((m * K : ℕ) : Time)) := by
    refine measure_mono_ae ?_
    filter_upwards [search_event X.clocks.1] with ω hω h
    have h' : c₀ + lam * horizon K m / 2 ≤
      flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) (horizon K m) 0 := h
    rw [hT] at h'
    change _ ≤ scoreFromZero X.N (marks ∘ X.B) .output 0 0 _ ω
    rw [flat_score X hω.1]
    exact h'
  let q := X.law (Above X (c₀ + lam * (m * K : ℕ) / 2) ((m * K : ℕ) : Time))
  have key := tb.trans (mul_le_mul_right (mul_le_mul_left (sf.trans ab) _) _)
  have fin : (9 ^ m : ℝ≥0∞) ^ 2 * (q * ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 *
      (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * K))))) ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top (measure_ne_top _ _)
      ENNReal.ofReal_ne_top)
  have kr := ENNReal.toReal_mono fin key
  let e := Real.exp (-((lam : ℝ) * horizon K m / 8))
  have he : e ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc e ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hT]; linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have sb : (1 - ENNReal.ofReal e).toReal = 1 - e := by
    rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (by linarith)) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, sb, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    show (9 : ℝ≥0∞).toReal = 9 by norm_num] at kr
  let a := X.law.real {ω | fieldOf (X.N ω) (X.B ω) ∈ confSet d L K m w₀ (initialLine 0) 0 c₀}
  have ha : 1 / 2 ≤ a := hconf
  have kr' : (a * (1 - e)) ^ 2 ≤ (9 ^ m) ^ 2 * (q.toReal * Real.exp ((lam : ℝ) ^ 2 *
      (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * K)))) := kr
  have h4 : 1 / 4 ≤ a * (1 - e) := by nlinarith
  have h16 : 1 / 16 ≤ (a * (1 - e)) ^ 2 := by nlinarith
  have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h9 : ((9 : ℝ) ^ m) ^ 2 ≤ Real.exp (5 * m) := by
    have n9 : (9 : ℝ) ^ 2 ≤ Real.exp 5 := by
      calc (9 : ℝ) ^ 2 ≤ 2.7 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) e1 5
        _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
    calc ((9 : ℝ) ^ m) ^ 2 = (9 ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ Real.exp 5 ^ m := pow_le_pow_left₀ (by norm_num) n9 m
      _ = Real.exp (5 * m) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : Real.exp (-3) ≤ 1 / 16 := by
    have : (16 : ℝ) ≤ Real.exp 3 := by
      calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e1 3
        _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) this
  have q0 : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  have fin2 : Real.exp (-3) ≤ q.toReal * Real.exp (5 * m + E) := by
    calc Real.exp (-3) ≤ _ := h3.trans (h16.trans kr')
      _ ≤ Real.exp (5 * m) * (q.toReal * Real.exp E) := by
          refine mul_le_mul h9 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) q0)
            (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring
  change _ ≤ q.toReal
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (5 * m + E))
  rw [← Real.exp_add]
  refine le_trans (le_of_eq ?_) fin2
  congr 1
  ring

end TetrominoDeposition.Mix.FastPathRate
