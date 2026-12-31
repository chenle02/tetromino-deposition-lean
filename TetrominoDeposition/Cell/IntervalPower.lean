/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.ZeroInterval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

variable [IsProbabilityMeasure μ]

lemma interval_power (h : Inputs μ P N B) (hθ : 0 < θ) (hb : 0 < b)
    (hw : Integrable (blockWeight N B side u θ b T) P) (a : ℝ)
    (he : (∫ ω, blockWeight N B side u θ b T ω ∂P) ≤ Real.exp a) (m : ℕ) :
    intervalMean P N B side u θ b T (m*T) ≤ Real.exp (a*m) := by
  induction m with
  | zero => simp [interval_zero_time h side u θ hb T]
  | succ m ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,mul_add,mul_one,Real.exp_add]
    refine (interval_step h hθ hb hw _).trans ?_
    exact (mul_le_mul he ih (intervalMean_nonneg _ _ _ _ _ _ _ _ _) (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)

omit [IsProbabilityMeasure μ] in
lemma upper_exp_event (h : Inputs μ P N B) (hθ : 0 < θ) (hb : 0 < b) (ht : 0 < T)
    (side : EndFixed) (u : ℝ) (m : ℕ) (a : ℝ) :
    Real.exp (θ*a*m) * P.real {ω | (m : ℝ)*(a*T) <
      scoreFromZero N B side u 0 (m*T) ω} ≤ intervalMean P N B side u θ b T (m*T) := by
  have hi := interval_integrable h side u θ hb T (m*T)
  have h' := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi (Real.exp (θ*a*m))
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le) h'
  intro ω hw
  have hh := col_le_zero (sampleScores N B ω) side u (m*T) (⟨0,hb⟩ : Fin b)
  simp only [Nat.cast_zero] at hh
  have hm : (m : ℝ)*(a*T) ≤ intervalMax side u b (m*T) 0 (sampleScores N B ω) :=
    le_trans (le_of_lt hw) hh
  change Real.exp (θ*a*m) ≤ Real.exp (θ * intervalMax side u b (m*T) 0 (sampleScores N B ω) / T)
  rw [Real.exp_le_exp]
  rw [le_div_iff₀ (show (0:ℝ) < T by positivity)]
  linarith [mul_le_mul_of_nonneg_left hm hθ.le]

end TetrominoDeposition.Cell
