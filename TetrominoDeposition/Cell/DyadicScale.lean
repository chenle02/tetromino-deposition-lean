/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.DoublingBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

lemma log_double (t : Time) :
    2 * Real.log (2+((t+t:Time):ℝ)) ≤ 3 * Real.log (2+(t:ℝ)) := by
  have h : (2+((t+t:Time):ℝ))^2 ≤ (2+(t:ℝ))^3 := by
    rw [NNReal.coe_add]
    nlinarith [t.coe_nonneg,show 0 ≤ (t:ℝ)^3 by positivity]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at he
  exact_mod_cast he

lemma biasScale_double (t : Time) : 4*biasScale (t+t) ≤ 7*biasScale t := by
  have he : biasScale (t+t)^2 ≤ 3 * biasScale t^2 := by
    rw [biasScale_square,biasScale_square]
    have hp := Real.log_pos (by linarith [(t+t).coe_nonneg] : 1 < 2+((t+t:Time):ℝ))
    have hd := mul_le_mul_of_nonneg_left (log_double t)
      (show 0 ≤ 1+(t:ℝ) by positivity)
    rw [NNReal.coe_add] at hp hd ⊢
    linarith
  nlinarith [biasScale_pos t]

lemma allow_bias {m : Time → ℝ} {C : ℝ} (hc : 0 < C)
    (hb : ∀ t, m (t+t) - 2*m t ≤ C*biasScale t) (t : Time) (n : ℕ) :
    let s := 2^n*t
    m s + 4*C*biasScale s ≤ 2^n * (m t + 4*C*biasScale t) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,two_mul,pow_succ']
    linarith only [ih,hb (2^n*t),mul_le_mul_of_nonneg_left (biasScale_double (2^n*t)) hc.le]

end TetrominoDeposition.Cell
