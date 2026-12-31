/-
Le Chen. Uniform bounds at either integer anchor. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
public import TetrominoDeposition.Shells.Interior.ExitScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales Shape)

open Interior (allowance)

variable {S : Scales} {v : ℝ → ℝ} {s d u : ℝ} {i j y : ℤ}

lemma bridge_displacement {z x : ℤ} (hx : x ∈ bin S s z i) :
    |(x:ℝ) - anchor S s z i| ≤ S.W s := by
  have ha : anchor S s z i ≤ x := hx.1
  have hb : x < anchor S s z i + ⌈S.W s⌉ := by
    simpa only [anchor,add_mul,one_mul,add_assoc] using hx.2
  have hlt := Int.lt_ceil.mp (show x - anchor S s z i < ⌈S.W s⌉ by omega)
  rw [Int.cast_sub] at hlt
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr ha))]
  exact hlt.le

def bridgeLog (u : ℝ) := u + Real.log 5 + Real.log 2

lemma bridge_log_pos (hu : 1 ≤ u) : 0 < bridgeLog u :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hu)
    (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by norm_num))

lemma bridge_allowance (S : Scales) (hu : 1 ≤ u) (hs : 1 ≤ s) (hd : s ≤ d)
    (hy : i = y ∨ j = y) :
    0 ≤ allowance S (3*s) y u d i j ∧ allowance S (3*s) y u d i j ≤ bridgeLog u := by
  have he : min |(i:ℝ)-y| |(j:ℝ)-y| = 0 := by
    rcases hy with rfl|rfl
    · rw [sub_self,abs_zero,min_eq_left (abs_nonneg _)]
    · rw [sub_self,abs_zero,min_eq_right (abs_nonneg _)]
  have hs' := zero_lt_one.trans_le hs
  have hd' := hs'.trans_le hd
  have hp : 0 ≤ 3*s/d := by positivity
  have hq : 3*s/d ≤ 3 := (div_le_iff₀ hd').mpr (by linarith)
  unfold allowance bridgeLog
  rw [he,zero_div,add_zero,max_eq_right (hs.trans hd)]
  exact ⟨add_nonneg (add_nonneg (zero_le_one.trans hu) (Real.log_nonneg (by linarith)))
    (Real.log_nonneg (by norm_num)),add_le_add_left
      (add_le_add_right (Real.log_le_log (by linarith) (by linarith : 2 + 3*s/d ≤ 5)) u) _⟩

lemma bridge_ratio (h : S.Physical v) (hs : S.t₀ ≤ s) (hd : s ≤ d) (hd' : d ≤ 3*s) :
    S.errB d ≤ 2*S.B s := by
  have hs₀ := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  rw [Scales.errB,max_eq_right (hs.trans hd)]
  refine (div_le_iff₀ (h.pos s hs₀)).mp ((h.ratios s d hs hd).2.2.trans ?_)
  rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ hs₀]
  linarith

end TetrominoDeposition.Shells.Free
