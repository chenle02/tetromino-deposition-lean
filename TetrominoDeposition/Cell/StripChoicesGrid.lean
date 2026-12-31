/-
Le Chen. An integral grid on the physical horizon. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesTarget
public import TetrominoDeposition.Cell.StripDivisionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

def count (H d : ℕ) := (2^H:ℕ)^(200+2000*d)
def arity (H : ℕ) := (2^H:ℕ)^2000
def length (H : ℕ) (T : Time) (d : ℕ) := T / (count H d : Time)
def period (H : ℕ) := (2^H:ℕ)^(2000*(100*H+2))

lemma grid (H d : ℕ) : count H (d+1) = count H d * arity H := by
  unfold count arity
  rw [← pow_add]
  exact congrArg (fun i : ℕ => (2^H:ℕ)^i)
    (by omega : 200 + 2000*(d+1) = 200 + 2000*d + 2000)

lemma count_pos (H d : ℕ) : 0 < count H d := by unfold count; positivity
lemma arity_pos (H : ℕ) : 0 < arity H := by unfold arity; positivity
lemma count_cast (H d : ℕ) : (count H d:ℝ) = (base H)^(200+2000*d) := by
  simp only [count,base,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
lemma arity_cast (H : ℕ) : (arity H:ℝ) = (base H)^2000 := by
  simp only [arity,base,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
lemma period_cast (H : ℕ) : (period H:ℝ) = periodRatio H := by
  have he : (2000:ℝ)*(divisions H+2) = ((2000*(100*H+2):ℕ):ℝ) := by
    unfold divisions
    push_cast
    rfl
  simp only [period,periodRatio,he,Real.rpow_natCast,base,Nat.cast_pow,Nat.cast_ofNat]

lemma grid_bounds {H d : ℕ} (hd : d ≤ 100*H) :
    (base H)^200 ≤ (count H d:ℝ) ∧ (count H d:ℝ) ≤ periodRatio H := by
  have h : 1 ≤ base H := (StripDivision.scale (Nat.cast_nonneg H)).1
  rw [count_cast,← period_cast]
  have he : (period H:ℝ) = (base H)^(2000*(100*H+2)) := by
    simp only [period,base,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_natCast]
  rw [he]
  constructor <;> apply pow_le_pow_right₀ h <;> omega

lemma horizon (H d : ℕ) (T : Time) : (count H d:Time) * length H T d = T :=
  mul_div_cancel₀ _ (by exact_mod_cast (count_pos H d).ne')

lemma refine_length (H d : ℕ) (T : Time) :
    (arity H:Time) * length H T (d+1) = length H T d := by
  apply mul_left_cancel₀ (show (count H d:Time) ≠ 0 by exact_mod_cast (count_pos H d).ne')
  rw [← mul_assoc,← Nat.cast_mul,← grid,horizon,horizon]

lemma length_range {H d : ℕ} (hd : d ≤ 100*H) (T : Time) :
    (T:ℝ)/periodRatio H ≤ (length H T d:ℝ) ∧ length H T d ≤ T := by
  have hj := count_pos H d
  constructor
  · rw [length,NNReal.coe_div,NNReal.coe_natCast]
    exact div_le_div_of_nonneg_left T.coe_nonneg (by positivity) (grid_bounds hd).2
  · exact div_le_self (by exact zero_le) (by exact_mod_cast hj)

end StripChoices

end TetrominoDeposition.Cell
