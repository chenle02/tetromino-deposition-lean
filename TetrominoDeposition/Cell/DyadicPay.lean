/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LeafPay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma half_tolerance (hL : 0 < L) (hs : 0 < (s:ℝ)) (he : 0 < e) :
    pieceTolerance L e ((s/2:Time):ℝ) ≤ 7/8*pieceTolerance L e s := by
  have h₀ : (1/2:ℝ)^((1:ℝ)/4) ≤ 7/8 := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num)
      (by norm_num : (0:ℝ) < 4)).mp
    rw [← Real.rpow_mul (by norm_num),show (1:ℝ)/4*4 = 1 by norm_num,Real.rpow_one,
      show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  unfold pieceTolerance
  rw [NNReal.coe_div,NNReal.coe_ofNat,show (s:ℝ)/2 = 1/2*s by ring,
    mul_div_assoc,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (div_pos hs hL).le,mul_left_comm]
  exact mul_le_mul_of_nonneg_right h₀ (by positivity)

def allDistances (n : Counts) (m : Marks) (v : ℝ → ℝ) (d : Time)
    (ν J w e : ℝ) (t s : Time) :=
  ∀ Z : ℝ, 0 ≤ Z → SlicePay n m v d ν Z w (e*(1+Z/J)) t (t+s)

lemma half_pay (hn : good n) (hd : exactDepth n) (hJ : 0 < J)
    (hL : 0 < L) (hs : 0 < (s:ℝ)) (he : 0 < e)
    (ht : spatialTest n m v d ν J w (pieceTolerance L e s) t s)
    (hl : allDistances n m v d ν J w (pieceTolerance L e ((s/2:Time):ℝ)) t (s/2))
    (hr : allDistances n m v d ν J w (pieceTolerance L e ((s/2:Time):ℝ)) (t+s/2) (s/2)) :
    allDistances n m v d ν J w (pieceTolerance L e s) t s := by
  intro Z hz
  have h₀ : 0 ≤ 1+Z/J := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (half_tolerance hL hs he) h₀
  rw [mul_assoc (7/8:ℝ)] at h₁
  have h₂ := hr Z hz
  rw [add_assoc,add_halves] at h₂
  refine merge_slice le_self_add (add_le_add_right ?_ t)
    (mul_nonneg (tolerance_pos he hs hL).le h₀) h₁ (test_whole hn hd hz ht) (hl Z hz) h₂
  exact NNReal.half_le_self _

end Chord

end TetrominoDeposition.Cell
