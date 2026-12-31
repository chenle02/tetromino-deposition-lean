/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget
public import TetrominoDeposition.Cell.BiasScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {v : ℝ → ℝ} {a w x y s r δ τ q C K D R : ℝ} {t : Time}

def longScale (δ s : ℝ) := s^((1:ℝ)/2+δ)

lemma long_one (hd : 0 < δ) (hs : 1 ≤ s) : 1 ≤ longScale δ s :=
  Real.one_le_rpow hs (by positivity)

lemma long_square (hs : 1 ≤ s) (δ : ℝ) :
    longScale δ s ^ 2 = s*s^(2*δ) := by
  have hp := zero_lt_one.trans_le hs
  unfold longScale
  rw [← Real.rpow_mul_natCast hp.le,show ((1:ℝ)/2+δ)*(↑(2:ℕ)) = 1+2*δ by push_cast;ring,
    Real.rpow_add hp,Real.rpow_one]

lemma long_time (hd : 0 < δ) (hs : 1 ≤ s) : s ≤ longScale δ s ^ 2 := by
  rw [long_square hs]
  exact le_mul_of_one_le_right (zero_le_one.trans hs) (Real.one_le_rpow hs (by positivity))

def logFactor (δ : ℝ) := Real.sqrt ((3:ℝ)^(2*δ)/δ)

lemma logFactor_pos (hd : 0 < δ) : 0 < logFactor δ := by
  unfold logFactor
  positivity

lemma log_allowance (hd : 0 < δ) (hs : 1 ≤ s) :
    Real.log (2+s) ≤ (3:ℝ)^(2*δ)*s^(2*δ)/(2*δ) := by
  have hp := zero_lt_one.trans_le hs
  have hδ : 0 < 2*δ := by positivity
  rw [← Real.mul_rpow (by norm_num) hp.le]
  exact (Real.log_le_rpow_div (by positivity) hδ).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by linarith) hδ.le) hδ.le)

lemma bias_long (hd : 0 < δ) (hs : 1 ≤ (t:ℝ)) :
    biasScale t ≤ logFactor δ * longScale δ t := by
  have hp := zero_lt_one.trans_le (long_one hd hs)
  have hz := logFactor_pos hd
  apply (sq_le_sq₀ (biasScale_pos t).le (by positivity)).mp
  rw [biasScale_square,mul_pow,long_square hs,logFactor,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 2*(t:ℝ) * ((3:ℝ)^(2*δ)*(t:ℝ)^(2*δ)/(2*δ)) :=
      mul_le_mul (by linarith) (log_allowance hd hs)
        (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by ring

end Chord

end TetrominoDeposition.Cell
