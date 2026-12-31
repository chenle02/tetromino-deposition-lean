/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitSlack
public import TetrominoDeposition.Cell.RegularizedTime

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace JoinDeficit

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {g : ℝ → ℝ} {h : TailParameters} {T d s L : Time}
  {a u ν e θ C J A B D S X η q : ℝ}

lemma large_height {δ : ℝ} (hd : 0 < δ) (hb : 0 < B) (ht : 1 ≤ (T:ℝ))
    (hx : 40*B*logFactor (δ/2) ≤ (T:ℝ)^(δ/2))
    (hs : (T:ℝ)^((1:ℝ)/2+δ) < S) :
    2*(B*biasScale T) ≤ S/20 := by
  have hp := zero_lt_one.trans_le ht
  have hl := mul_le_mul_of_nonneg_right hx
    (zero_le_one.trans (long_one (half_pos hd) ht))
  unfold longScale at hl
  rw [← Real.rpow_add hp,show δ/2+(1/2+δ/2) = 1/2+δ by ring] at hl
  have hu := mul_le_mul_of_nonneg_left (bias_long (half_pos hd) ht) hb.le
  unfold longScale at hu
  linarith only [hl,hu,hs]

lemma drift (hx : 4 ≤ X) (hv : 200*u ≤ X) (hs : 1 ≤ S) :
    X^(-3:ℝ) ≤ 1/4 ∧ X^(-3:ℝ)*(X*u) ≤ S/200 := by
  have hp : 0 < X := by linarith
  rw [Real.rpow_neg hp.le,show X^(3:ℝ) = X^3 by norm_cast]
  have h₂ := le_self_pow₀ (by linarith : 1 ≤ X) (by decide : (2:ℕ) ≠ 0)
  have h₃ := le_self_pow₀ (by linarith : 1 ≤ X) (by decide : (3:ℕ) ≠ 0)
  constructor
  · rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
    linarith
  field_simp
  linarith only [hv,h₂,mul_le_mul_of_nonneg_right hs (sq_nonneg X)]

lemma divide (hη : 0 < η) (hh : η ≤ 1/2) (hx : 1/η ≤ (T:ℝ))
    (hl : (L:ℝ) = (2-η)*T) :
    ∃ d s : Time, d+s = T ∧ d+T = L ∧ d ≤ T ∧ (s:ℝ) = η*T ∧ 1 ≤ (s:ℝ) := by
  have he := mul_le_mul_of_nonneg_right hh T.coe_nonneg
  have hi := (div_le_iff₀ hη).mp hx
  refine ⟨⟨(T:ℝ)-η*T,by linarith [T.coe_nonneg]⟩,⟨η*T,by positivity⟩,?_,?_,?_,rfl,?_⟩
  · apply NNReal.eq; exact sub_add_cancel _ _
  · apply NNReal.eq
    change (T:ℝ)-η*T+T = (L:ℝ)
    rw [hl]; ring
  · exact show (T:ℝ)-η*T ≤ T from sub_le_self _ (by positivity)
  · exact hi.trans_eq (mul_comm _ _)

end JoinDeficit

end TetrominoDeposition.Cell
