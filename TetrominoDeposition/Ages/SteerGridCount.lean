/-
Le Chen. Rounding the two counts before exposing a steering level. Book, Chapter 14.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

def steerCount (J i : ℕ) : ℕ := J*(i+1)^2

lemma steerCount_cast (J i : ℕ) : (steerCount J i : ℝ) = J*((i:ℝ)+1)^2 := by
  simp only [steerCount, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

lemma steerCount_mono (J : ℕ) : Monotone (steerCount J) := by
  intro i j h
  unfold steerCount
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

variable {c C a b x w w' : ℝ}

lemma steer_grid_next (hc : 0 < c) (hw : 0 < w) (hw' : w/2 ≤ w') (J i : ℕ) :
    c*steerCount J i*w/4 ≤ c*steerCount J (i+1)*w'/2 := by
  have hn : (steerCount J i : ℝ) ≤ steerCount J (i+1) :=
    Nat.cast_le.mpr (steerCount_mono J (Nat.le_succ i))
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hn hc.le) hw'
    (half_pos hw).le (mul_nonneg hc.le (Nat.cast_nonneg _))
  linarith only [h]

/-- Starting at the upper end of the grid, replace a whole number of
copies of b by copies of a. The rounding error is at most one step. -/
lemma steer_grid_real (hc : 0 < c) (hw : 0 < w) (hlo : c*w ≤ b-a) (hhi : b-a ≤ C*w)
    (n : ℕ) (hx : |x - n*((a+b)/2)| ≤ c*n*w/2) :
    ∃ m : ℕ, m ≤ n ∧ |x - (m*a + ((n:ℝ)-m)*b)| ≤ C*w := by
  have hg := (mul_pos hc hw).trans_le hlo
  have hn := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) n)
  have ha : n*a ≤ x := by linarith only [hn, (abs_le.mp hx).1]
  have hb : x ≤ n*b := by linarith only [hn, (abs_le.mp hx).2]
  let t := (n*b-x)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb) hg.le
  have ht' : t ≤ (n:ℝ) := (div_le_iff₀ hg).mpr (by linarith only [ha])
  have hl : (⌊t⌋₊ : ℝ)*(b-a) ≤ n*b-x := (le_div_iff₀ hg).mp (Nat.floor_le ht)
  have hu : n*b-x < ((⌊t⌋₊ : ℝ)+1)*(b-a) := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one t)
  refine ⟨⌊t⌋₊, Nat.floor_le_of_le ht', abs_le.mpr ?_⟩
  constructor <;> linarith only [hl,hu,hhi,hg]

lemma steer_grid (hc : 0 < c) (hw : 0 < w) (hlo : c*w ≤ b-a) (hhi : b-a ≤ C*w)
    (n : ℕ) (hx : |x - n*((a+b)/2)| ≤ c*n*w/2) :
    ∃ m : ℕ, m ≤ n ∧ |x - (m*a + ((n-m:ℕ):ℝ)*b)| ≤ C*w := by
  obtain ⟨m,hm,he⟩ := steer_grid_real hc hw hlo hhi n hx
  exact ⟨m,hm,by rwa [Nat.cast_sub hm]⟩

end TetrominoDeposition.Ages.Diagram
